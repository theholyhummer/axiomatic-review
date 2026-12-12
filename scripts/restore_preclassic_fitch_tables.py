#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
from collections import defaultdict
from copy import deepcopy,copy
import argparse,hashlib,json
from repair_chapter25_governing import removed_index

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
    if any("".join(x.text or "" for x in p.iter(W+"t")).strip()!=bmap[k]
           for k,p in zip(ps,current)):
        return False
    restored=deepcopy(base_t)
    by_pid={p.get(W14+"paraId"):p for p in restored.iter(W+"p") if p.get(W14+"paraId")}
    if set(by_pid)!=set(ps):
        return False
    for k,p in zip(ps,current):
        replace_paragraph_content(by_pid[k],p)
    if pid_text_map(restored)!=bmap:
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

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("current",type=Path);ap.add_argument("baseline",type=Path);ap.add_argument("output",type=Path)
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()
    with ZipFile(a.baseline) as zb,ZipFile(a.current) as zc:
        br=E.fromstring(zb.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        cr=E.fromstring(zc.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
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
        protected_current_tables=[t for t in current_tables if has_protected_division_geometry(t)]
        protected_current_maps=[(t,set(pid_sig(t)),pid_text_map(t)) for t in protected_current_tables]
        for t in current_tables:
            if has_protected_division_geometry(t):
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
        unused=[t for t in baseline_tables if id(t) not in used]
        excluded=[]
        superseded_by_protected_geometry=[]
        illegal_unused=[]
        for t in unused:
            ps=set(pid_sig(t))
            missing_from_cleanup=ps and ps.issubset(removed_para_ids)
            if missing_from_cleanup:
                excluded.append(t)
                continue
            # A later exhaustive-division renderer may replace one authored
            # linear Fitch table with a larger protected logical carrier.  We
            # accept that replacement only when one protected current carrier
            # contains every stable paraId of the baseline table and preserves
            # the visible text at every one of those identities.  This is a
            # precise supersession test, not a blanket allowance for unused
            # baseline tables.
            bmap=pid_text_map(t)
            witnesses=[]
            if ps and len(bmap)==len(ps):
                for ct,cps,cmap in protected_current_maps:
                    if ps.issubset(cps) and all(cmap.get(k)==v for k,v in bmap.items()):
                        witnesses.append(ct)
            if witnesses:
                superseded_by_protected_geometry.append((t,witnesses))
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
          "superseded_pids":[pid_sig(t) for t,_ in superseded_by_protected_geometry],
          "supersession_witness_counts":[len(ws) for _,ws in superseded_by_protected_geometry],
          "illegal_unused_baseline":[{"pids":pid_sig(t),"sig":sig(t)[:8]} for t in illegal_unused],
          "unmatched_current_tables":len(unmatched_current),
        }
        diag["protected_logical_geometry_preserved"]=protected_geometry
        assert not illegal_unused,diag
        assert len(excluded)==1,diag
        assert restored+protected_geometry+len(superseded_by_protected_geometry)==expected_accounted,diag
        assert len(used)+len(superseded_by_protected_geometry)==expected_accounted,diag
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
            for info in zc.infolist():out.writestr(copy(info),xml if info.filename==DOC else zc.read(info.filename))
    report={"status":"restored","authored_tables_restored":restored+protected_geometry+len(superseded_by_protected_geometry),"exact_text_matches":exact,
            "identity_geometry_restores":identity,"flattened_body_runs_restored":flattened_restores,
            "current_text_preserved_in_identity_restores":True,
            "protected_logical_geometry_preserved":protected_geometry,
            "baseline_tables_superseded_by_protected_geometry":len(superseded_by_protected_geometry),
            "superseded_table_para_ids":[list(pid_sig(t)) for t,_ in superseded_by_protected_geometry],
            "baseline_tables":878,"baseline_tables_excluded_by_governing_chapter_cleanup":len(excluded),
            "excluded_table_para_ids":[list(pid_sig(t)) for t in excluded],
            "unmatched_current_tables_preserved":len(unmatched_current),
            "body_geometry":"preclassic","sha256":hashlib.sha256(a.output.read_bytes()).hexdigest()}
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8");print(json.dumps(report,ensure_ascii=False))

if __name__=="__main__":main()
