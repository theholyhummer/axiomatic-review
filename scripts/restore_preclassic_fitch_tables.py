#!/usr/bin/env python3
from pathlib import Path
from io import BytesIO
from subprocess import check_output
from zipfile import ZipFile
from lxml import etree as E
from collections import defaultdict
from copy import deepcopy,copy
import argparse,hashlib,json
from repair_chapter25_governing import removed_index
from apply_intro_qabli_review import LEDGER, tokens
from proof_explanation_appendix import strip_published_appendix
from reviewed_qabli_fitch import LEDGER as QABLI_LEDGER, locate_profile as locate_reviewed_qabli_profile
from reviewed_qabli_fitch import published_b64_t2_carriers, published_linear_qabli_carriers
from reviewed_qabli_m0_layout import published_section_three_linears

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
DOC="word/document.xml"

PROTECTED_DIVISION_CAPTIONS={
    "QabliExhaustiveDivision","QabliDivisionConnector","QabliDivisionBranchProof",
    "PropositionExhaustiveDivision","PropositionDivisionConnector","PropositionDivisionBranchProof",
    "ContinuationExhaustiveDivision","ContinuationDivisionConnector","ContinuationDivisionBranchProof",
}

def caption(t):
    x=t.find(W+"tblPr/"+W+"tblCaption")
    return x.get(W+"val","") if x is not None else ""

def has_protected_division_geometry(t):
    return any(caption(x) in PROTECTED_DIVISION_CAPTIONS for x in t.iter(W+"tbl"))

def published_reviewed_qabli_carriers(root):
    """Keep both completed B59 carriers rather than reopening the inline hypothesis."""
    body = root.find(W+"body")
    wanted = {"4951E66D", "52126CBD"}
    rows = {}
    for p in body.iter(W+"p"):
        key = p.get(W14+"paraId")
        if key in wanted:
            assert key not in rows, key
            rows[key] = next(p.iterancestors(W+"tr"), None)
    if set(rows) != wanted or any(row is None for row in rows.values()):
        return set()
    opening = rows["4951E66D"].findall(W+"tc")
    inline = rows["52126CBD"].findall(W+"tc")
    corner = opening[1].find(W+"tcPr/"+W+"tcBorders/"+W+"bottom") if len(opening) == 3 else None
    opened = corner is not None and corner.get(W+"val") not in ("nil", "none")
    closed = len(inline) == 2
    if not (opened or closed):
        return set()  # exact legacy inputs continue through the original restoration
    profile = locate_reviewed_qabli_profile(root, QABLI_LEDGER)
    assert profile and {pid for pid, *_ in profile} == wanted, "unknown reviewed Qabli carriers"
    assert not any(pending for *_, pending in profile), "mixed legacy/reviewed Qabli carriers"
    tables = {next(row.iterancestors(W+"tbl")) for _, _, row, _, _ in profile}
    assert len(tables) == 2 and all(t.getparent() is body for t in tables), "invalid reviewed Qabli carriers"
    return tables

# Only the individually reviewed objection groups. Do not exempt
# arbitrary EarlyFitchContinuous tables from the historical restoration.
AT_REVIEWED_GROUPS={"6E4BDD07", "485417F9", "2D3B4090", "013C0899"}

def reviewed_at_fitch_geometry(root):
    manifest=Path(__file__).resolve().parents[1]/"review/early-fitch-repair.json"
    groups=[g for g in json.loads(manifest.read_text(encoding="utf-8"))["groups"]
            if g["first"] in AT_REVIEWED_GROUPS]
    allowed={}
    for g in groups:
        run=[]
        for k,n in g["steps"]:
            active=[(lo,hi) for lo,hi in g["intervals"] if lo<=n<hi]
            if active:
                run.append((k,len(active),any(lo==n for lo,_ in active)))
            elif run:
                allowed[tuple(x[0] for x in run)]=run
                run=[]
        if run:
            allowed[tuple(x[0] for x in run)]=run
    recognized=set()
    body=root.find(W+"body")
    for t in body.findall(W+"tbl"):
        if caption(t)!="EarlyFitchContinuous" or pid_sig(t) not in allowed:
            continue
        shape=allowed[pid_sig(t)]
        rows=t.findall(W+"tr")
        if len(rows)!=len(shape) or len(list(t.iter(W+"tbl")))!=1:
            continue
        def row_matches(tr,s):
            k,depth,opening=s
            cs=tr.findall(W+"tc")
            if len(cs)!=depth+1 or pid_sig(cs[-1])!=(k,):
                return False
            # A rail cell is structural only; the proof payload lives in its
            # identified paragraph in the final cell.
            if any((x.text or "").strip() for c in cs[:-1] for x in c.iter(W+"t")):
                return False
            if any((x.text or "").strip() for p in cs[-1].iter(W+"p")
                   if not p.get(W14+"paraId") for x in p.iter(W+"t")):
                return False
            for j,c in enumerate(cs):
                borders=c.find(W+"tcPr/"+W+"tcBorders")
                actual={E.QName(x).localname for x in borders
                        if x.get(W+"val") not in ("none","nil")} if borders is not None else set()
                expected=({"right"} if j<depth else set())|({"bottom"} if opening and j>=depth-1 else set())
                if actual!=expected:
                    return False
            return True
        if all(row_matches(tr,shape_row) for tr,shape_row in zip(rows,shape)):
            recognized.add(t)
    return recognized


def sig(t):
    return tuple("".join(x.text or "" for x in tc.iter(W+"t")).strip() for tc in t.iter(W+"tc"))

def pid_sig(t):
    return tuple(p.get(W14+"paraId") for p in t.iter(W+"p") if p.get(W14+"paraId"))

def pid_text_map(t):
    """Visible authored text keyed by stable paragraph identity."""
    out={}
    for p in t.iter(W+"p"):
        k=p.get(W14+"paraId")
        if not k:
            continue
        txt="".join(x.text or "" for x in p.iter(W+"t")).strip()
        assert k not in out or out[k]==txt,(k,out.get(k),txt)
        out[k]=txt
    return out

def replace_paragraph_content(template_p,current_p):
    """Keep baseline paragraph geometry/properties and current semantic content."""
    base_ppr=template_p.find(W+"pPr")
    for child in list(template_p):
        if child is not base_ppr:
            template_p.remove(child)
    current_ppr=current_p.find(W+"pPr")
    for child in current_p:
        if child is current_ppr:
            continue
        template_p.append(deepcopy(child))

def restore_flattened_baseline_table(root,base_t):
    """Restore baseline table geometry from an exact consecutive body run."""
    ps=pid_sig(base_t)
    if not ps:
        return False
    body=root.find(W+"body")
    kids=list(body)
    direct={x.get(W14+"paraId"):(i,x) for i,x in enumerate(kids)
            if x.tag==W+"p" and x.get(W14+"paraId")}
    if any(k not in direct for k in ps):
        return False
    positions=[direct[k][0] for k in ps]
    start=positions[0]
    if positions!=list(range(start,start+len(ps))):
        return False
    current=[direct[k][1] for k in ps]
    bmap=pid_text_map(base_t)
    if len(bmap)!=len(ps):
        return False
    current_map={k:"".join(x.text or "" for x in p.iter(W+"t")).strip()
                 for k,p in zip(ps,current)}
    if len(current_map)!=len(ps):
        return False
    restored=deepcopy(base_t)
    by_pid={p.get(W14+"paraId"):p for p in restored.iter(W+"p") if p.get(W14+"paraId")}
    if set(by_pid)!=set(ps):
        return False
    # Geometry comes from the baseline while semantic content belongs to the
    # current Word.  Stable paraId identity and consecutive body order are the
    # preservation criterion; prose may have been intentionally revised.
    for k,p in zip(ps,current):
        replace_paragraph_content(by_pid[k],p)
    if pid_text_map(restored)!=current_map:
        return False
    for p in reversed(current):
        body.remove(p)
    body.insert(start,restored)
    return True

def merge_current_content_into_baseline(base_t,current_t):
    """Restore baseline table geometry while preserving current paragraph content."""
    merged=deepcopy(base_t)
    current_by_pid={p.get(W14+"paraId"):p for p in current_t.iter(W+"p") if p.get(W14+"paraId")}
    base_with_pid=[p for p in merged.iter(W+"p") if p.get(W14+"paraId")]
    assert base_with_pid and len(base_with_pid)==len(current_by_pid),(len(base_with_pid),len(current_by_pid))
    assert {p.get(W14+"paraId") for p in base_with_pid}==set(current_by_pid)
    for p in base_with_pid:
        replace_paragraph_content(p,current_by_pid[p.get(W14+"paraId")])
    # Paragraphs without paraId are normally empty structural cell paragraphs.
    # If any carry content, require positional equality so no current text is lost.
    bp=[p for p in merged.iter(W+"p") if not p.get(W14+"paraId")]
    cp=[p for p in current_t.iter(W+"p") if not p.get(W14+"paraId")]
    # Empty no-ID paragraphs are structural Word geometry and may multiply
    # during later OpenXML/layout passes. Preserve visible current content,
    # restore baseline geometry, and reject any visible-text mismatch below.
    bp_text=[p for p in bp if "".join(x.text or "" for x in p.iter(W+"t")).strip()]
    cp_text=[p for p in cp if "".join(x.text or "" for x in p.iter(W+"t")).strip()]
    assert len(bp_text)==len(cp_text),(len(bp),len(cp),len(bp_text),len(cp_text))
    for b,c in zip(bp_text,cp_text):
        replace_paragraph_content(b,c)
    assert sig(merged)==sig(current_t),(sig(merged)[:3],sig(current_t)[:3])
    return merged

def restore_editorial_overlays(root, ledger):
    """Undo only exact published late wording before the original replay guards.

    The canonical final review reapplies these manifests after all upstream
    checks. In particular nominal openings supersede older intro-ledger text,
    and explanatory parentheticals may supersede nominal openings.
    """
    from apply_intro_qabli_review import apply_front_independence_notice
    nominal=json.loads(LEDGER.with_name("intro-nominal-openings-review.json").read_text(encoding="utf-8"))
    parenth=json.loads(LEDGER.with_name("parenthetical-editorial-review.json").read_text(encoding="utf-8"))
    nm=nominal["changed"]; pm=parenth["changed"]
    assert len(nm)==130 and len(pm)==57
    want=set(nm)|set(pm)|{parenth["front_notice"]["para_id"]}
    by={}
    for p in root.iter(W+"p"):
        k=p.get(W14+"paraId")
        if k in want:
            assert k not in by, ("duplicate editorial anchor",k)
            by[k]=p
    def reverse(k,row,other,*,nominal=False):
        p=by[k]; old,new=row["old"],row["new"]; a,b,part=row["span"]
        assert old[:a]+part+old[b:]==new and old!=new
        assert (sorted(tokens(old))==sorted(tokens(new)) if nominal else tokens(old)==tokens(new)), ("editorial overlay changed formal atoms",k)
        current="".join(t.text or "" for t in p.iter(W+"t"))
        if current==old or current in other:
            return False
        if current!=new:
            raise ValueError(f"Unknown editorial replay text at {k}")
        pos=0; found=False; endspan=a+len(part)
        for t in p.iter(W+"t"):
            v=t.text or ""; end=pos+len(v)
            if pos<=a<endspan<=end:
                assert not found
                t.text=v[:a-pos]+old[a:b]+v[endspan-pos:]
                found=True
            pos=end
        assert found and "".join(t.text or "" for t in p.iter(W+"t"))==old, k
        return True
    def historical(k):
        row=ledger.get(k,{})
        return {row[x] for x in ("before","previous_after","after") if x in row}
    prose=[]
    for k,row in pm.items():
        if row["scope"]=="proof-explanation":
            continue  # these packets are stripped and regenerated from their source
        other=historical(k)
        if k in nm:
            other.add(nm[k]["old"])
        if reverse(k,row,other):
            prose.append(k)
    openings=[k for k,row in nm.items() if reverse(k,row,historical(k),nominal=True)]
    note=parenth["front_notice"]; key=note["para_id"]
    removed=False
    if key in by:
        assert apply_front_independence_notice(root,note)==0
        by[key].getparent().remove(by[key])
        removed=True
    return {"parentheticals":prose,"nominal_openings":openings,"front_notice":removed}


def restore_review_baselines(root, ledger):
    """Strip the exact late review overlay before replaying upstream source checks.

    The late review step reapplies the same ledger on each build. This does not
    change the published text or let a third wording pass an upstream guard.
    """
    seen=set(); restored=[]
    for para in root.iter(W+"p"):
        key=para.get(W14+"paraId")
        if key not in ledger:
            continue
        if key=="77A20008" or key in seen:
            raise ValueError(f"Protected or duplicate paragraph {key}")
        seen.add(key)
        row=ledger[key]; before=row["before"]; after=row["after"]
        previous=row.get("previous_after")
        accepted=(after,) if previous is None else (after,previous)
        if any(tokens(t)!=tokens(before) for t in accepted):
            raise ValueError(f"Number, formula or quotation changed in {key}")
        nodes=[t for t in para.iter(W+"t") if t.text]
        current="".join(t.text for t in nodes)
        if current==before:
            continue
        if current not in accepted:
            raise ValueError(f"Unknown replay text at {key}")
        if len(nodes)==1:
            nodes[0].text=before
        elif len(nodes)==2 and (nodes[0].text.strip().isdecimal() or key=="7F86FEE8") and before.startswith(nodes[0].text):
            nodes[1].text=before[len(nodes[0].text):]
        elif key=="3CDC7503" and len(nodes)==3 and nodes[-1].text==".":
            nodes[0].text, nodes[1].text="حول التعريفات: ","خصوصاً في الباب الأول والثاني"
        else:
            raise ValueError(f"Run layout changed at {key} during replay")
        if "".join(t.text for t in nodes)!=before:
            raise ValueError(f"Restored text differs at {key}")
        restored.append(key)
    if seen!=set(ledger):
        raise ValueError(f"Missing replay paragraphs {sorted(set(ledger)-seen)}")
    return restored


def restore_qabli_four_opening_baselines(root):
    """Expose the exact authored inputs to the upstream transition guard.

    The final review passes reapply these openings. Proof rows, headings
    and any later transition paragraphs are outside this replay.
    """
    from apply_transition_word import render

    native_ids = ("76E30005", "76E30006", "76E30007", "76E30008",
                  "76E3000C", "76E3000D", "76E3000E", "76E3000F")
    early_id = "76E30003"
    targets = (early_id, *native_ids)
    found = defaultdict(list)
    for p in root.iter(W+"p"):
        key = p.get(W14+"paraId")
        if key == "76E30000" or key in targets:
            found[key].append(p)
    if not found:
        return []
    if any(len(found[key]) != 1 for key in ("76E30000", *targets)):
        raise ValueError("Missing or duplicate Qabli IV opening replay anchor")
    _, authored, _ = render()
    review = LEDGER.parent
    early = json.loads((review/"preliminaries-prose-rewrite.json").read_text(encoding="utf-8"))["replacements"]
    native = json.loads((review/"qabli-one-ordered-native-review.json").read_text(encoding="utf-8"))["paragraphs"]
    restored = []
    for key in targets:
        before = authored[key]
        if key == early_id:
            after = early[key]
        else:
            record = native[key]
            if record["before"] != [before] or len(record["after"]) != 1:
                raise ValueError(f"Qabli IV opening review lost its authored baseline: {key}")
            after = record["after"][0]
        p = found[key][0]
        nodes = list(p.iter(W+"t"))
        style = p.find(W+"pPr/"+W+"pStyle")
        if (p.getparent() is not root.find(W+"body") or len(nodes) != 1
                or style is None or style.get(W+"val") != "Normal"
                or not isinstance(after, str) or not after or after == before):
            raise ValueError(f"Qabli IV opening replay changed slot or style: {key}")
        if nodes[0].text == before:
            continue
        if nodes[0].text != after:
            raise ValueError(f"Unknown Qabli IV opening replay text at {key}")
        nodes[0].text = before
        restored.append(key)
    return restored


def restore_qabli_four_m2_baselines(root):
    targets = {f"{i:08X}" for i in range(0x76E3001C, 0x76E30029)} | {
        "76E30029", "76E3002A"
    }
    return restore_qabli_four_proof_baselines(
        root, "M2", targets, {"76E30029", "76E3002A"}, {"76E30026"})


def restore_qabli_four_m34_baselines(root):
    targets = ({f"{i:08X}" for i in range(0x76E3002D, 0x76E30032)}
               | {f"{i:08X}" for i in range(0x76E30034, 0x76E3003B)})
    return restore_qabli_four_proof_baselines(
        root, "M3–M4", targets, set(), {"76E3002F", "76E30037", "76E3003A"})


def restore_qabli_four_m5_baselines(root):
    targets = {f"{i:08X}" for i in range(0x76E3003E, 0x76E3004C)}
    return restore_qabli_four_proof_baselines(
        root, "M5", targets, set(), {"76E30041", "76E30045"}, {"76E30049"})


def restore_qabli_four_m6_baselines(root):
    targets = {f"{i:08X}" for i in range(0x76E3004F, 0x76E30058)}
    return restore_qabli_four_proof_baselines(
        root, "M6", targets, set(), {"76E30055"})


def restore_qabli_four_m78_baselines(root):
    targets = ({f"{i:08X}" for i in range(0x76E3005B, 0x76E30061)}
               | {f"{i:08X}" for i in range(0x76E30064, 0x76E30069)})
    return restore_qabli_four_proof_baselines(
        root, "M7–M8", targets, set(), {"76E3005D", "76E30068"})


def restore_qabli_four_closing_body_baselines(root):
    # The ordinary signal's first paragraph is owned by the late intro ledger.
    # These exact body-owned successors also precede transition migration.
    targets = {f"{i:08X}" for i in range(0x76E3006C, 0x76E30074)} - {"76E3006D"}
    return restore_qabli_four_proof_baselines(
        root, "closing prose A–F", targets, targets, set())


QABLI_FOUR_Z_FIRST_SLOT = frozenset({"76E30079", "76E3007B"})
QABLI_FOUR_Z_LEGACY = "af452035e07253efb71e424b37d0d1ff735da36e36348c95f98172ec39d9f60c"
QABLI_FOUR_Z_LINEAR = "432031225c5e6ebe78a2db5cb9ec56e315edfcc0c843f5e550b3b295c8d90956"


def restore_qabli_four_z_baselines(root):
    targets = {f"{i:08X}" for i in range(0x76E30076, 0x76E3007C)} | {"76E3007D"}
    return restore_qabli_four_proof_baselines(
        root, "closing objection Z", targets, {"76E3007D"}, set(),
        first_payload_ids=QABLI_FOUR_Z_FIRST_SLOT)


def restore_qabli_four_proof_baselines(
        root, group, targets, cautions, previous_ids, inline_old_number_ids=frozenset(),
        first_payload_ids=frozenset()):
    """Rewind only the exact reviewed text slots of each Qabli IV proof group."""
    from apply_transition_word import render

    native = json.loads((LEDGER.parent/"qabli-one-ordered-native-review.json")
                        .read_text(encoding="utf-8"))["paragraphs"]
    if not targets.intersection(native):
        return []
    if not targets.issubset(native):
        raise ValueError(f"Partial Qabli IV {group} replay ledger")
    found = defaultdict(list)
    for p in root.iter(W+"p"):
        key = p.get(W14+"paraId")
        if key in targets:
            found[key].append(p)
    if not found:
        return []
    if any(len(found[k]) != 1 for k in targets):
        raise ValueError(f"Missing or duplicate Qabli IV {group} replay anchor")

    _, authored, _ = render()
    body = root.find(W+"body")
    restored = []
    for key in sorted(targets):
        p = found[key][0]
        nodes = list(p.iter(W+"t"))
        record = native[key]
        before, after = record["before"], record["after"]
        if key in cautions:
            expected = [authored[key]]
            if p.getparent() is not body:
                raise ValueError(f"Qabli IV {group} paragraph is not body-owned: {key}")
        else:
            number, _, suffix = authored[key].partition(" ")
            row = next(p.iterancestors(W+"tr"), None)
            cell = None if row is None else row.find(W+"tc")
            actual_number = "" if cell is None else "".join(
                t.text or "" for t in cell.iter(W+"t")).strip()
            if actual_number != number:
                raise ValueError(f"Qabli IV {group} printed number changed: {key}")
            if key in first_payload_ids:
                expected = [suffix, "", ""]
            else:
                expected = [authored[key]] if key in inline_old_number_ids else ["", "", suffix]
        slot = 0 if key in first_payload_ids else len(expected)-1
        accepted = [after]
        if key in previous_ids:
            accepted.append(record["previous_published"])
        if (before != expected or len(nodes) != len(expected)
                or any(len(v) != len(before) or v[:slot] != before[:slot]
                       or v[slot+1:] != before[slot+1:]
                       or not isinstance(v[slot], str) or not v[slot] or v == before
                       for v in accepted)):
            raise ValueError(f"Qabli IV {group} replay lost its baseline or slots: {key}")
        current = [t.text or "" for t in nodes]
        if current == before:
            continue
        if current not in accepted:
            raise ValueError(f"Unknown Qabli IV {group} replay text at {key}")
        nodes[slot].text = before[slot]
        restored.append(key)
    return restored


def published_qabli_four_m5_carrier(root, replayed):
    """Keep the verified corrected M5 carrier when reopening published Word."""
    return published_qabli_four_carrier(
        root, replayed, "M5", 0x76E3003E, 0x76E3004C,
        "5e88e1fc5e1436e2fef9dcbd461dee1dd92950ef8dd1406fd7390b5e005cc709",
        "df4de3b053efa8d52c854fa4c4f02420862ac299c34c95783d4109d6c25207fa")


def published_qabli_four_m6_carrier(root, replayed):
    """Keep the verified M6 sibling-constructor scope on a new build."""
    return published_qabli_four_carrier(
        root, replayed, "M6", 0x76E3004F, 0x76E30058,
        "be54f865bd9a1bab1ead23888bfc62ded598d2fdd7b60f620b22dec3dec66d4f",
        "271722ffae77115c64cb66ab7a205d7147d5d9c7f9d7bdc6262adcfae63b1cd6")


def published_qabli_four_carrier(root, replayed, group, start, end, legacy_hash, reviewed_hash,
                                first_payload_ids=frozenset()):
    if not replayed:
        return None
    keys = {f"{i:08X}" for i in range(start, end)}
    first = [p for p in root.iter(W+"p") if p.get(W14+"paraId") == f"{start:08X}"]
    if len(first) != 1:
        raise ValueError(f"Missing or duplicate reopened Qabli IV {group} carrier")
    table = next(first[0].iterancestors(W+"tbl"))
    sample = deepcopy(table)
    seen = set()
    for p in sample.iter(W+"p"):
        key = p.get(W14+"paraId")
        if key not in keys:
            continue
        if key in seen:
            raise ValueError(f"Duplicate Qabli IV {group} payload at {key}")
        seen.add(key)
        list(p.iter(W+"t"))[0 if key in first_payload_ids else -1].text = "__PAYLOAD__"
    if seen != keys:
        raise ValueError(f"Incomplete reopened Qabli IV {group} carrier")
    digest = hashlib.sha256(E.tostring(sample, method="c14n", exclusive=True)).hexdigest()
    if digest == reviewed_hash:
        return table
    if digest != legacy_hash:
        raise ValueError(f"Unexpected reopened Qabli IV {group} carrier geometry")
    return None


def canonical_replay_input(path):
    """Undo one byte-identified noncanonical intro overlay before strict replay."""
    intermediate = "5a80c024a29ce1c54e766ca9ccd9dedaa2bb79ba0a34ce57c76617a3aea3156e"
    source = "cb028f97b61b06f1eb6ddbe1c223b5679ef8fb50"
    clean_digest = "a1e3df31935730fc0cce2c0eda5735540c260d481d3ff63a0a3d9ffa8d7a4105"
    if path.stat().st_size != 24057020:
        return path, None
    if hashlib.sha256(path.read_bytes()).hexdigest() != intermediate:
        return path, None
    # 38514eb ran the old allusions/polish overlay on this exact published
    # source. Replay of those two scripts reproduces the intermediate byte
    # for byte. Canonical processing below still runs every existing check.
    repo = Path(__file__).resolve().parent.parent
    clean = check_output(["git", "-C", str(repo), "show",
                          f"{source}:edits/r2-reviewed.docx"])
    if hashlib.sha256(clean).hexdigest() != clean_digest:
        raise ValueError("Unexpected canonical Word source for exact intro-overlay recovery")
    return BytesIO(clean), {"intermediate_sha256": intermediate,
                            "source_commit": source, "source_sha256": clean_digest}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("current",type=Path);ap.add_argument("baseline",type=Path);ap.add_argument("output",type=Path)
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()
    replay_input, intro_overlay_recovery=canonical_replay_input(a.current)
    from review_intro_project_scale import convert as convert_scope
    scope_replay_intro=convert_scope(replay_input,reverse=True)
    if scope_replay_intro is not None:replay_input=scope_replay_intro
    from review_proof_lexical_style import convert as convert_proof_prose
    proof_replay=convert_proof_prose(replay_input,reverse=True)
    if proof_replay is not None:replay_input=proof_replay
    from review_connected_philosophical_prose import convert as convert_prose
    prose_replay=convert_prose(replay_input,reverse=True)
    if prose_replay is not None:replay_input=prose_replay
    from review_comparative_philosophy_notes import convert as convert_comparative
    comparative_replay=convert_comparative(replay_input,reverse=True)
    if comparative_replay is not None:replay_input=comparative_replay
    from review_kant_photo import convert as convert_kant_photo
    photo_replay=convert_kant_photo(replay_input,reverse=True)
    if photo_replay is not None:replay_input=photo_replay
    with ZipFile(a.baseline) as zb,ZipFile(replay_input) as zc:
        br=E.fromstring(zb.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        cr=E.fromstring(zc.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        from review_frontmatter_notice import apply as apply_frontmatter_notice
        from review_detailed_index_columns import apply as apply_detailed_index_columns
        from review_system_terminology import apply as apply_system_terminology, deployed as system_terminology_deployed
        if system_terminology_deployed(cr):apply_system_terminology(cr,reverse=True)
        apply_frontmatter_notice(cr,reverse=True)
        apply_detailed_index_columns(cr,reverse=True)
        from apply_qabli_circular_displays import restore_source_tables_for_replay
        circular_assets = Path(__file__).resolve().parent.parent / "assets/qabli-circular-displays.zip"
        detached_parts, dropped_parts = restore_source_tables_for_replay(cr, zc, circular_assets)
        from review_authorial_scope_recovery import apply as apply_authorial_scope
        scope_replay=apply_authorial_scope(cr,reverse=True,strict=True)
        from review_q34_intro_author_voice import apply as apply_q34_intro_voice
        q34_intro_voice_replay=apply_q34_intro_voice(cr,reverse=True,strict=True)
        from review_author_style_safe17 import apply as apply_author_style
        author_style_replay=apply_author_style(cr,reverse=True,strict=True)
        from review_intro_drop_cap import apply as apply_intro_drop_cap
        intro_drop_cap_replay=apply_intro_drop_cap(cr,reverse=True)
        from review_newton_method import apply as apply_newton_method
        newton_method_replay=apply_newton_method(cr,reverse=True)
        from review_intro_jabri_critique import apply as apply_jabri_critique
        jabri_critique_replay=apply_jabri_critique(cr,reverse=True)
        from review_title_list import apply as apply_title_list
        title_list_replay=apply_title_list(cr,reverse=True)
        from review_kant_portrait import apply as apply_kant_portrait
        kant_portrait_replay=apply_kant_portrait(cr,reverse=True)
        from review_prior_logic_syllogism_objection import apply_prior_logic_syllogism
        syllogism_objection_replay=apply_prior_logic_syllogism(cr,reverse=True)
        from review_round12_overlay import apply_round12
        round12_body_replay=apply_round12(cr,"body",reverse=True)
        from review_q28_geometry import apply_geometry as apply_q28_geometry
        from review_q29_geometry import apply_geometry as apply_q29_geometry
        q28_geometry_replay=apply_q28_geometry(cr,reverse=True)
        q29_geometry_replay=apply_q29_geometry(cr,reverse=True)
        from review_round11_overlay import apply_round11
        round11_body_replay=apply_round11(cr,"body",reverse=True)
        from review_round10_overlay import apply_round10
        from review_q24_q25_geometry import apply_geometry as apply_q24_q25_geometry
        q24_q25_geometry_replay=apply_q24_q25_geometry(cr,reverse=True)
        round10_body_replay=apply_round10(cr,"body",reverse=True)
        from review_round9_overlay import apply_round9
        round9_body_replay=apply_round9(cr,"body",reverse=True)
        from review_q20_page_flow import apply_q20_page_flow
        q20_page_flow_replay=apply_q20_page_flow(cr,reverse=True)
        from review_round8_overlay import apply_round8
        round8_body_replay=apply_round8(cr,"body",reverse=True)
        from review_first_section_prelude import apply_prelude
        prelude_replay=apply_prelude(cr,reverse=True)
        from review_ibn_taymiyya_genus_signal import apply_signal as apply_genus_signal
        genus_signal_replay=apply_genus_signal(cr,reverse=True)
        from review_philosopher_differentiation import apply_comparison
        differentiation_comparison_replay=apply_comparison(cr,reverse=True)
        from review_differentiation_intro import apply_intro as apply_differentiation_intro, apply_reciprocal as apply_differentiation_return
        differentiation_intro_replay=apply_differentiation_intro(cr,reverse=True)
        differentiation_return_replay=apply_differentiation_return(cr,reverse=True)
        from review_round7_overlay import apply_round7
        round7_body_replay=apply_round7(cr,"body",reverse=True)
        from review_round6_overlay import apply_round6
        round6_replay=apply_round6(cr,reverse=True)
        from reviewed_qabli6_row12 import restore_for_replay as restore_qabli6_row12_geometry
        round5_row12_geometry_replay=restore_qabli6_row12_geometry(cr)
        from reviewed_qabli6_page_rows import restore_for_replay as restore_qabli6_page_geometry
        round4_geometry_replay=restore_qabli6_page_geometry(cr)
        from review_round4_overlay import apply_round4
        round4_replay=apply_round4(cr,reverse=True)
        from review_round3_overlay import apply_round3
        round3_replay=apply_round3(cr,reverse=True)
        from review_round2_overlay import apply_round2
        round2_replay=apply_round2(cr,"body",reverse=True)
        from review_round1_overlay import apply_round1
        round1_replay=apply_round1(cr,"body",reverse=True)
        editorial_overlays=restore_editorial_overlays(cr,json.loads(LEDGER.read_text(encoding="utf-8")))
        # For this exact new proof-explanation batch, reject an unreviewed
        # third text before the historical appendix stripper discards it.
        from proof_explanation_appendix import local_wrappers
        from review_round5_overlay import apply_round5
        round5_proof_replay=[]
        round7_proof_replay=[]
        round8_proof_replay=[]
        round12_proof_replay=[]
        round11_proof_replay=[]
        round10_proof_replay=[]
        round9_proof_replay=[]
        if local_wrappers(cr.find(W+"body")):
            round12_proof_replay=apply_round12(cr,"proof-explanation",reverse=True)
            round11_proof_replay=apply_round11(cr,"proof-explanation",reverse=True)
            round10_proof_replay=apply_round10(cr,"proof-explanation",reverse=True)
            round9_proof_replay=apply_round9(cr,"proof-explanation",reverse=True)
            round8_proof_replay=apply_round8(cr,"proof-explanation",reverse=True)
            round7_proof_replay=apply_round7(cr,"proof-explanation",reverse=True)
            round5_proof_replay=apply_round5(cr,"proof-explanation",reverse=True)
        strip_published_appendix(cr)
        from reviewed_nun_direct import replay_published, check_replay
        nun_replayed=replay_published(cr)
        # Verify published run fingerprints before stripping intro-owned late prose.
        reviewed_b64_t2=published_b64_t2_carriers(cr, QABLI_LEDGER)
        reviewed_linear=published_linear_qabli_carriers(cr, QABLI_LEDGER)
        reviewed_qabli_tables=published_reviewed_qabli_carriers(cr) | reviewed_b64_t2 | reviewed_linear | published_section_three_linears(cr)
        review_baselines=restore_review_baselines(cr,json.loads(LEDGER.read_text(encoding="utf-8")))
        transition_opening_baselines=restore_qabli_four_opening_baselines(cr)
        transition_m2_baselines=restore_qabli_four_m2_baselines(cr)
        transition_m34_baselines=restore_qabli_four_m34_baselines(cr)
        transition_m5_baselines=restore_qabli_four_m5_baselines(cr)
        transition_m6_baselines=restore_qabli_four_m6_baselines(cr)
        transition_m78_baselines=restore_qabli_four_m78_baselines(cr)
        closing_body_baselines=restore_qabli_four_closing_body_baselines(cr)
        closing_z_baselines=restore_qabli_four_z_baselines(cr)
        published_z=published_qabli_four_carrier(
            cr, closing_z_baselines, "closing objection Z", 0x76E30076, 0x76E3007C,
            QABLI_FOUR_Z_LEGACY, QABLI_FOUR_Z_LINEAR, QABLI_FOUR_Z_FIRST_SLOT)
        if published_z is not None:
            reviewed_qabli_tables.add(published_z)
        published_m5=published_qabli_four_m5_carrier(cr, transition_m5_baselines)
        if published_m5 is not None:
            reviewed_qabli_tables.add(published_m5)
        published_m6=published_qabli_four_m6_carrier(cr, transition_m6_baselines)
        if published_m6 is not None:
            reviewed_qabli_tables.add(published_m6)
        for group, start, end, legacy, reviewed in (
                ("M7", 0x76E3005B, 0x76E30061,
                 "3087d9fa4627570c8de21823661344f143a30e3869deff9fb415c28a3d5879e9",
                 "6a5a7287f09091d354a4d3087521af983c4878017b07190b3da0b57e049660c5"),
                ("M8", 0x76E30064, 0x76E30069,
                 "51b804b2eb3fdd3d6562df84d86c94dcd2821ffceb23802b5411258a1d910707",
                 "be5cf720b809d5507b92b0d7e0f716d2ec3a21c83509908062aab86f1e46a585")):
            carrier = published_qabli_four_carrier(
                cr, transition_m78_baselines, group, start, end, legacy, reviewed)
            if carrier is not None:
                reviewed_qabli_tables.add(carrier)
        baseline_tables=list(br.iter(W+"tbl"))
        assert len(baseline_tables)==878,len(baseline_tables)
        source_rows=[json.loads(line) for line in (Path(__file__).resolve().parents[1]/"data/paragraphs.jsonl").read_text(encoding="utf-8").splitlines() if line]
        removed_para_ids={row["para_id"] for row in source_rows if row.get("para_id") and removed_index(row.get("index",0))}
        assert len(removed_para_ids)==617,len(removed_para_ids)
        text_pool=defaultdict(list)
        pid_pool=defaultdict(list)
        pidset_pool=defaultdict(list)
        for t in baseline_tables:
            text_pool[sig(t)].append(t)
            ps=pid_sig(t)
            if ps:
                pid_pool[ps].append(t)
                pidset_pool[frozenset(ps)].append(t)
        used=set();restored=0;exact=0;identity=0;protected_geometry=0;unmatched_current=[]
        current_tables=list(cr.iter(W+"tbl"))
        reviewed_at_tables=reviewed_at_fitch_geometry(cr)
        def protected(t):
            return t in reviewed_qabli_tables or t in reviewed_at_tables or has_protected_division_geometry(t)
        protected_current_tables=[t for t in current_tables if protected(t)]
        protected_current_maps=[(t,set(pid_sig(t)),pid_text_map(t)) for t in protected_current_tables]
        # Capture the current logical paragraph order before any restoration.
        # A q24 proof may legitimately split one historical linear Fitch table
        # across direct body paragraphs and several protected division tables.
        body=cr.find(W+"body")
        current_pid_locations={}
        current_pid_duplicates=set()
        current_order=0
        for p in body.iter(W+"p"):
            k=p.get(W14+"paraId")
            if not k:
                continue
            top=p
            while top.getparent() is not body:
                top=top.getparent()
            rec={
                "order":current_order,
                "top":top,
                "direct":top.tag==W+"p",
                "protected":top.tag==W+"tbl" and protected(top),
                "text":"".join(x.text or "" for x in p.iter(W+"t")).strip(),
            }
            if k in current_pid_locations:
                current_pid_duplicates.add(k)
            else:
                current_pid_locations[k]=rec
            current_order+=1
        assert not current_pid_duplicates,sorted(current_pid_duplicates)
        for t in current_tables:
            if protected(t):
                ps=pid_sig(t)
                candidates=[x for x in pid_pool.get(ps,[]) if id(x) not in used] if ps else []
                if not candidates and ps:
                    candidates=[x for x in pidset_pool.get(frozenset(ps),[]) if id(x) not in used]
                if len(candidates)==1:
                    used.add(id(candidates[0]))
                    protected_geometry+=1
                else:
                    unmatched_current.append(t)
                continue
            src=None;mode=None
            s=sig(t)
            while text_pool.get(s):
                candidate=text_pool[s].pop(0)
                if id(candidate) not in used:
                    src=candidate;mode="exact";break
            if src is None:
                ps=pid_sig(t)
                candidates=[x for x in pid_pool.get(ps,[]) if id(x) not in used] if ps else []
                if len(candidates)==1:
                    src=candidates[0];mode="identity"
            if src is None:
                unmatched_current.append(t)
                continue
            used.add(id(src))
            par=t.getparent();idx=par.index(t)
            replacement=deepcopy(src) if mode=="exact" else merge_current_content_into_baseline(src,t)
            par.remove(t);par.insert(idx,replacement)
            restored+=1
            if mode=="exact":exact+=1
            else:identity+=1
        flattened_restores=0
        for bt in baseline_tables:
            if id(bt) in used:
                continue
            if restore_flattened_baseline_table(cr,bt):
                used.add(id(bt))
                restored+=1
                flattened_restores+=1
        nun_review_baselines=check_replay(cr) if nun_replayed else None
        unused=[t for t in baseline_tables if id(t) not in used]
        excluded=[]
        superseded_by_protected_geometry=[]
        superseded_by_extended_table=[]
        superseded_changed_text_pids=[]
        illegal_unused=[]
        for t in unused:
            ordered_ps=pid_sig(t)
            ps=set(ordered_ps)
            missing_from_cleanup=ps and ps.issubset(removed_para_ids)
            if missing_from_cleanup:
                excluded.append(t)
                continue
            # A later exhaustive-division renderer may replace one authored
            # linear Fitch table with protected logical geometry.  Two exact
            # forms are accepted:
            # 1 one protected carrier contains the complete stable identity set
            # 2 q24 splits that same ordered identity sequence across direct
            #   body paragraphs and multiple protected division carriers
            # In both forms every paraId must survive uniquely and in original
            # document order.  Current prose is authoritative and may differ
            # from the historical baseline at those same stable identities.
            bmap=pid_text_map(t)
            witnesses=[]
            if ps and len(bmap)==len(ps):
                for ct,cps,cmap in protected_current_maps:
                    if ps.issubset(cps) and all(k in cmap for k in ps):
                        witnesses.append(ct)
            if not witnesses and ordered_ps and len(bmap)==len(ordered_ps):
                recs=[current_pid_locations.get(k) for k in ordered_ps]
                if all(recs):
                    orders=[x["order"] for x in recs]
                    legal_owners=all(x["direct"] or x["protected"] for x in recs)
                    protected_parts=[]
                    seen_parts=set()
                    for x in recs:
                        if x["protected"] and id(x["top"]) not in seen_parts:
                            protected_parts.append(x["top"])
                            seen_parts.add(id(x["top"]))
                    if orders==sorted(orders) and len(set(orders))==len(orders) and legal_owners and protected_parts:
                        witnesses=protected_parts
            if witnesses:
                superseded_by_protected_geometry.append((t,witnesses))
                for k in ordered_ps:
                    rec=current_pid_locations.get(k)
                    if rec is not None and rec["text"]!=bmap.get(k):
                        superseded_changed_text_pids.append(k)
                continue
            # The reference-book hierarchy is an authored table that may gain
            # new terminology rows while preserving every historical paragraph
            # identity.  Treat one unique current table containing the baseline
            # paraId sequence in order as the authoritative expanded geometry.
            extended=[]
            if ordered_ps and len(bmap)==len(ordered_ps):
                for ct in current_tables:
                    cps=pid_sig(ct)
                    if len(cps)<=len(ordered_ps) or caption(ct)!=caption(t):
                        continue
                    if not set(ordered_ps).issubset(set(cps)):
                        continue
                    positions=[cps.index(k) for k in ordered_ps]
                    if positions==sorted(positions) and len(set(positions))==len(positions):
                        extended.append(ct)
            if len(extended)==1:
                superseded_by_extended_table.append((t,extended[0]))
                for k in ordered_ps:
                    rec=current_pid_locations.get(k)
                    if rec is not None and rec["text"]!=bmap.get(k):
                        superseded_changed_text_pids.append(k)
            else:
                illegal_unused.append(t)
        expected_accounted=len(baseline_tables)-len(excluded)
        diag={
          "restored":restored,"expected_accounted":expected_accounted,
          "exact":exact,"identity":identity,"flattened_restores":flattened_restores,
          "baseline_tables":len(baseline_tables),"current_tables":len(current_tables),
          "excluded_baseline_tables":len(excluded),
          "excluded_pids":[pid_sig(t) for t in excluded],
          "superseded_baseline_tables":len(superseded_by_protected_geometry),
          "superseded_by_extended_table":len(superseded_by_extended_table),
          "superseded_pids":[pid_sig(t) for t,_ in superseded_by_protected_geometry],
          "supersession_witness_counts":[len(ws) for _,ws in superseded_by_protected_geometry],
          "superseded_changed_text_pids":sorted(set(superseded_changed_text_pids)),
          "illegal_unused_baseline":[{"pids":pid_sig(t),"sig":sig(t)[:8]} for t in illegal_unused],
          "unmatched_current_tables":len(unmatched_current),
        }
        diag["protected_logical_geometry_preserved"]=protected_geometry
        assert not illegal_unused,diag
        assert len(excluded)==1,diag
        assert restored+protected_geometry+len(superseded_by_protected_geometry)+len(superseded_by_extended_table)==expected_accounted,diag
        assert len(used)+len(superseded_by_protected_geometry)+len(superseded_by_extended_table)==expected_accounted,diag
        bs=list(br.iter(W+"sectPr"));cs=list(cr.iter(W+"sectPr"));assert len(bs)==len(cs)
        for i,(b,c) in enumerate(zip(bs,cs)):
            if i==0:continue
            for tag in ("pgSz","pgMar","cols","docGrid"):
                src=b.find(W+tag)
                if src is None:continue
                old=c.find(W+tag)
                if old is not None:c.remove(old)
                pos=0;kids=list(c)
                while pos<len(kids) and kids[pos].tag in {W+"headerReference",W+"footerReference",W+"pgNumType"}:pos+=1
                c.insert(pos,deepcopy(src))
        xml=E.tostring(cr,encoding="UTF-8",xml_declaration=True,standalone=True)
        a.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(a.output,"w") as out:
            out.comment=zc.comment
            for info in zc.infolist():
                name = info.filename
                if name in dropped_parts:
                    continue
                payload = xml if name == DOC else detached_parts[name] if name in detached_parts else zc.read(name)
                out.writestr(copy(info), payload)
    report={"status":"restored","authored_tables_restored":restored+protected_geometry+len(superseded_by_protected_geometry),"exact_text_matches":exact,
            "identity_geometry_restores":identity,"flattened_body_runs_restored":flattened_restores,
            "current_text_preserved_in_identity_restores":True,
            "protected_logical_geometry_preserved":protected_geometry,
            "baseline_tables_superseded_by_protected_geometry":len(superseded_by_protected_geometry),
            "baseline_tables_superseded_by_extended_table":len(superseded_by_extended_table),
            "superseded_table_para_ids":[list(pid_sig(t)) for t,_ in superseded_by_protected_geometry],
            "extended_table_para_ids":[list(pid_sig(t)) for t,_ in superseded_by_extended_table],
            "superseded_changed_text_para_ids":sorted(set(superseded_changed_text_pids)),
            "baseline_tables":878,"baseline_tables_excluded_by_governing_chapter_cleanup":len(excluded),
            "excluded_table_para_ids":[list(pid_sig(t)) for t in excluded],
            "unmatched_current_tables_preserved":len(unmatched_current),
            "body_geometry":"preclassic","sha256":hashlib.sha256(a.output.read_bytes()).hexdigest()}
    report["reviewed_silence_fitch_carriers_preserved"]=[list(pid_sig(t)) for t in current_tables if t in reviewed_at_tables]
    report["reviewed_linear_qabli_carriers_preserved"]=[list(pid_sig(t)) for t in current_tables if t in reviewed_linear]
    report["reviewed_b64_t2_carriers_preserved"]=[list(pid_sig(t)) for t in current_tables if t in reviewed_b64_t2]
    report["intro_qabli_review_baselines"]=review_baselines
    report["editorial_overlays"]=editorial_overlays
    report["first_section_prelude_baselines"]=prelude_replay
    report["differentiation_comparison_baseline"]=differentiation_comparison_replay
    report["differentiation_intro_baseline"]=differentiation_intro_replay
    report["differentiation_return_baseline"]=differentiation_return_replay
    report["q20_page_flow_baselines"]=q20_page_flow_replay
    report["authorial_scope_replay"]=scope_replay
    report["author_style_replay"]=author_style_replay
    report["q34_intro_voice_replay"]=q34_intro_voice_replay
    report["intro_drop_cap_replay"]=intro_drop_cap_replay
    report["newton_method_replay"]=newton_method_replay
    report["jabri_critique_replay"]=jabri_critique_replay
    report["kant_portrait_replay"]=kant_portrait_replay
    report["kant_photo_replay"]=int(photo_replay is not None)
    report["title_list_replay"]=title_list_replay
    report["syllogism_objection_replay"]=syllogism_objection_replay
    report["ordinary_q8_genus_signal_replay"]=genus_signal_replay
    report["round12_body_review_baselines"]=round12_body_replay
    report["q28_q29_geometry_replay"]=[q28_geometry_replay,q29_geometry_replay]
    report["round12_proof_review_baselines"]=round12_proof_replay
    report["round11_body_review_baselines"]=round11_body_replay
    report["round11_proof_review_baselines"]=round11_proof_replay
    report["round10_body_review_baselines"]=round10_body_replay
    report["round10_proof_review_baselines"]=round10_proof_replay
    report["q24_q25_geometry_replay"]=q24_q25_geometry_replay
    report["round9_body_review_baselines"]=round9_body_replay
    report["round9_proof_review_baselines"]=round9_proof_replay
    report["round8_body_review_baselines"]=round8_body_replay
    report["round8_proof_review_baselines"]=round8_proof_replay
    report["round7_body_review_baselines"]=round7_body_replay
    report["round7_proof_review_baselines"]=round7_proof_replay
    report["round6_review_baselines"]=round6_replay
    report["round5_row12_geometry_baseline"]=round5_row12_geometry_replay
    report["round4_page_geometry_baseline"]=round4_geometry_replay
    report["round5_proof_review_baselines"]=round5_proof_replay
    report["round4_review_baselines"]=round4_replay
    report["round3_review_baselines"]=round3_replay
    report["round2_review_baselines"]=round2_replay
    report["round1_review_baselines"]=round1_replay
    if intro_overlay_recovery:
        report["intro_overlay_recovery"]=intro_overlay_recovery
    report["qabli_four_opening_review_baselines"]=transition_opening_baselines
    if transition_m2_baselines:
        report["qabli_four_m2_review_baselines"]=transition_m2_baselines
    if transition_m34_baselines:
        report["qabli_four_m34_review_baselines"]=transition_m34_baselines
    if transition_m5_baselines:
        report["qabli_four_m5_review_baselines"]=transition_m5_baselines
    if transition_m6_baselines:
        report["qabli_four_m6_review_baselines"]=transition_m6_baselines
    if transition_m78_baselines:
        report["qabli_four_m78_review_baselines"]=transition_m78_baselines
    if closing_z_baselines:
        report["qabli_four_closing_z_review_baselines"]=closing_z_baselines
    if nun_review_baselines:
        report["qabli_five_nun_review_baselines"]=nun_review_baselines
    if closing_body_baselines:
        report["qabli_four_closing_body_review_baselines"]=closing_body_baselines
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))

if __name__=="__main__":main()
