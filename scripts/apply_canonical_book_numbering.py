#!/usr/bin/env python3
"""Apply the canonical zero-based integer numbering layer to the reviewed book.

The pass is source-anchor preserving.  It changes visible labels and references
only.  Local numbered proof steps, mathematical XML, paragraph IDs, bookmarks,
fields, drawings, table/Fitch geometry and package structure are preserved.

Major named series are renumbered by actual order of appearance.  Proposition
23 sections remain one proposition.  The inserted preliminary at 77A20001 and
the transition preliminary at 76E30000 participate in the actual preliminary
order.  The historical chapter-one global definition 3.5 is absorbed into an
integer sequence, and the negative local theorem series in the old preliminary
zero is likewise converted to an integer sequence.

Reference edits use full named-unit syntax when that syntax is unambiguous and
the dependency graph for shorthand q/theorem/definition references.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from copy import copy
import hashlib
import json
from pathlib import Path
import re
import shutil
import unicodedata
from zipfile import ZipFile
from lxml import etree as E

from apply_preliminaries_proof_signals import MANIFEST as PROOF_SIGNALS_MANIFEST, signal_ids

ROOT=Path(__file__).resolve().parents[1]
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
XML="{http://www.w3.org/XML/1998/namespace}"
DOC="word/document.xml"
DIGIT_TRANS=str.maketrans("0123456789","٠١٢٣٤٥٦٧٨٩")
FOLD_DIGITS=str.maketrans("٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹","01234567890123456789")
ORDINALS={
    "صفر":"0","الاول":"1","الاولي":"1","الاولى":"1","الاوليه":"1",
    "الثاني":"2","الثانيه":"2","الثانية":"2",
    "الثالث":"3","الثالثه":"3","الثالثة":"3",
    "الرابع":"4","الرابعه":"4","الرابعة":"4",
    "الخامس":"5","الخامسه":"5","الخامسة":"5",
    "السادس":"6","السادسه":"6","السادسة":"6",
}
# Stable non-integer aliases from the pre-canonical book.  These keys cannot
# collide with a clean canonical integer label, so they remain safe to resolve
# even after the major headings themselves are already canonical.
CANONICAL_REFERENCE_ALIASES={
    "preliminary":{"-2":0,"-1":1},
    "proposition":{
        "-2":0,"-1":1,"0.5":3,"2.5":6,
        "7.4":12,"7.5":13,"7.6":14,
        "8.5":16,"8.6":17,"8.7":18,"8.8":19,
    },
    "connection":{
        "-2":0,"-1":1,"6.5":9,"8.5":12,
        "12.4":17,"12.5":18,"14.5":21,"14.7":22,
        "21.5":30,"27.5":37,"31.5":42,
    },
}
LEAF_LITERAL={W+"tab":"\t",W+"br":"\n",W+"cr":"\n",W+"noBreakHyphen":"‑",W+"softHyphen":"\u00ad"}
NUM_RE=re.compile(r"(?:ناقص\s*[0-9٠-٩۰-۹]+|[-−]\s*[0-9٠-٩۰-۹]+|[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)")
ORD_RE=re.compile(r"(?:صفر|ال[اأ]?ول[ىي]?|الثاني(?:ة|ه)?|الثالث(?:ة|ه)?|الرابع(?:ة|ه)?|الخامس(?:ة|ه)?|السادس(?:ة|ه)?)")
DIAC=r"[\u064b-\u065f\u0670]*"
ANY_LABEL_RE=re.compile(
    rf"(?:ناقص\s*[0-9٠-٩۰-۹]+|[-−ـ]\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?|"
    rf"[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?|"
    rf"(?:صفر|ال[اأ]?ول[ىي]?|الثاني(?:ة|ه)?|الثالث(?:ة|ه)?|الرابع(?:ة|ه)?|الخامس(?:ة|ه)?|السادس(?:ة|ه)?){DIAC})"
)

# Audited by target identity in Proposition 0.  These printed references
# survived global renumbering; a blanket numerical shift would redirect them.
# Apply after legacy graph resolution, including on already-numbered inputs.
Q0_CITATIONS = {
    "6CE94BEE": (("التعريف 13،", "التعريف ١٤،"),),
    "669E52E7": (("التعريف 8،", "التعريف ٩،"),),
    "34F0A001": (("التعريف 8 الخطوة", "التعريف ٩، الخطوة"),),
    "52AE93AB": (("التعريف 8،", "التعريف ٩،"),),
    "0E63E0F7": (("التعريف 9، 4 و7", "التعريف ١٠، 4 و7"), ("التعريف 8،", "التعريف ٩،")),
    "7192C939": (("التعريف 8،", "التعريف ٩،"),),
    "273E8FE9": (("التعريف 9، 4 و7", "التعريف ١٠، 4 و7"), ("التعريف 8،", "التعريف ٩،")),
    "210FA2AD": (("التعريف 8 هنا", "التعريف ٩ هنا"),),
    "43350089": (("التعريف 5)", "التعريف ٦)"),),
    "09C59DA3": (("التعريف 5 يثبت", "التعريف ٦ يثبت"),),
    "636271A4": (("التعريف 9،", "التعريف ١٠،"),),
    "4728ED6E": (("التعريف 9،", "التعريف ١٠،"),),
    "290F3236": (("التعريف 9،", "التعريف ١٠،"),),
    "4B30C489": (("التعريف 9،", "التعريف ١٠،"),),
    "2ACFE80D": (("التعريف 7.", "التعريف ٨."),),
    "62DF5E4E": (("وقد ثبت في التعريف 12 وت3* التابع له", "التعريف ١٣* في التقدم الرتبي، ت٣* من التمهيد، والخطوتان ٦ و٨"),),
    "28BA0F0A": (("التعريف 12 ت0 وت3*، والخطوات 2 إلى 8 من برهانه", "التعريف ١٣* في التقدم الرتبي، ت٠* وت٣* من التمهيد، والخطوات ٢ إلى ٨ من البرهان"),),
    "312CDDAD": (("الخطوة 18، التعريف 12، الخطوة 8", "الخطوة ١٨ هنا؛ والتعريف ١٣* في التقدم الرتبي، الخطوة ٨"),),
    "0E4FA8E9": (("التعريف 12، 6 و8؛ و18 هنا", "التعريف ١٣* في التقدم الرتبي، الخطوتان ٦ و٨؛ والخطوة ١٨ هنا"),),
    "233ADB20": (("القضية ناقص 1، الخطوات 7 إلى 9", "القضية ١، الخطوات ٧ إلى ٩"),),
    "76E00072": (("المبرهن في القضية ناقص ٢.", "المبرهن في القضية ٠."),),
}
Q0_DESTINATIONS = {
    "2BAF6E24": "القضية ٠", "04212317": "الظهور سابق رتبة على الحكم",
    "463A885C": "القضية ١", "77FCF7F8": "تعريف ٦",
    "063675FD": "تعريف ٨: الكلي", "5D602B1F": "تعريف ٩:",
    "6049CE81": "تعريف ١٠:", "09A21523": "تعريف ١٣* التقدم الرتبي",
    "5FD2B7A4": "تعريف ١٤ ",
}


def correct_q0_citations(xml):
    from remove_ai_prose_patterns import all_paragraphs, multi_span_changes, text_of

    paragraphs = all_paragraphs(xml)
    for pid, prefix in Q0_DESTINATIONS.items():
        assert text_of(xml, paragraphs[pid]).startswith(prefix), (pid, prefix)
    start, end = (paragraphs[k].ordinal for k in ("2BAF6E24", "463A885C"))
    changes, report = [], []
    for pid, pairs in Q0_CITATIONS.items():
        para = paragraphs[pid]
        assert start < para.ordinal < end, pid
        current = text_of(xml, para)
        spans = []
        for old, new in pairs:
            hits = current.count(old)
            if hits == 0 and current.count(new) == 1:
                continue
            assert hits == 1 and new not in current, (pid, old, current)
            i = current.index(old)
            spans.append((i, i + len(old), new))
            report.append({"para_id": pid, "old": old, "new": new})
        changes.extend(multi_span_changes(xml, para, spans))
    for a, b, replacement in sorted(changes, reverse=True):
        xml = xml[:a] + replacement + xml[b:]
    return xml, report


def copy_with_q0_citations(srcpath, dstpath):
    with ZipFile(srcpath) as src:
        xml, report = correct_q0_citations(src.read(DOC))
        if report:
            with ZipFile(dstpath, "w") as dst:
                dst.comment = src.comment
                for member in src.infolist():
                    dst.writestr(copy(member), xml if member.filename == DOC else src.read(member.filename))
        else:
            shutil.copyfile(srcpath, dstpath)
    return report


def load_jsonl(path):
    with Path(path).open(encoding="utf-8") as f:
        return [json.loads(x) for x in f if x.strip()]

def ar(value):
    return str(value).translate(DIGIT_TRANS)

def fold_word(s):
    out=[]
    repl={"أ":"ا","إ":"ا","آ":"ا","ٱ":"ا","ة":"ه","ى":"ي","−":"-","–":"-","—":"-","٫":".","،":".",",":"."}
    for ch in s:
        if unicodedata.combining(ch) or unicodedata.category(ch)=="Cf" or ch=="ـ":
            continue
        ch=ch.translate(FOLD_DIGITS)
        out.append(repl.get(ch,ch))
    return "".join(out)

def norm_label(token):
    s=fold_word(token).strip()
    m=re.fullmatch(r"ناقص\s*([0-9]+)",s)
    if m:return "-"+m.group(1)
    if s=="الانتقال":return "transition"
    s=s.replace(" ","")
    if s in ORDINALS:return ORDINALS[s]
    return s

def json_dump(path,obj):
    Path(path).write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")

def visible_text(p):
    out=[]
    for n in p.iter():
        if n is p or not isinstance(n.tag,str):continue
        if next(n.iterancestors(W+"p"),None) is not p:continue
        if n.tag in {W+"t",M+"t"}:out.append(n.text or "")
        elif n.tag in LEAF_LITERAL:out.append(LEAF_LITERAL[n.tag])
    return "".join(out)

def visible_segments(p):
    pos=0;segs=[]
    for n in p.iter():
        if n is p or not isinstance(n.tag,str):continue
        if next(n.iterancestors(W+"p"),None) is not p:continue
        if n.tag in {W+"t",M+"t"}:
            s=n.text or "";segs.append((pos,pos+len(s),n,n.tag,s));pos+=len(s)
        elif n.tag in LEAF_LITERAL:
            s=LEAF_LITERAL[n.tag];segs.append((pos,pos+len(s),n,n.tag,s));pos+=len(s)
    return segs

def replace_span(p,start,end,replacement):
    assert 0<=start<end<=len(visible_text(p)),(start,end,len(visible_text(p)))
    segs=visible_segments(p)
    touched=[s for s in segs if s[0]<end and s[1]>start]
    assert touched,(start,end)
    assert all(s[3]==W+"t" for s in touched),("replacement intersects non Word text",start,end,[s[3] for s in touched])
    first=touched[0];last=touched[-1]
    pre=first[4][:max(0,start-first[0])]
    post=last[4][max(0,end-last[0]):]
    for _,_,node,_,_ in touched:node.text=""
    first[2].text=pre+replacement+(post if first[2] is last[2] else "")
    if first[2] is not last[2]:last[2].text=post
    for _,_,node,_,_ in touched:
        if node.text and (node.text[:1].isspace() or node.text[-1:].isspace()):
            node.set(XML+"space","preserve")

def prefix_span(text,kind):
    num=r"(?:ناقص\s*[0-9٠-٩۰-۹]+|الانتقال|[-−]?[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)"
    if kind=="preliminary":
        pat=rf"^\s*قبلي\s*{num}"
    elif kind=="proposition":
        pat=rf"^\s*(?:القضي[ةه]|قضي[ةه])\s*{num}"
    elif kind=="connection":
        pat=rf"^\s*(?:الوصل|وصل)\s*(?:/\s*(?:المُبرهنة|المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*)?{num}"
    elif kind=="paradox":
        pat=rf"^\s*(?:التناقض|تناقض)\s+(?:{num}|\S+)"
    elif kind=="dialectical_obligation":
        pat=rf"^\s*(?:إلزام|الزام|الإلزام|الالزام)\s*{num}"
    else:raise KeyError(kind)
    m=re.search(pat,text)
    assert m,(kind,text[:180])
    return m.span()

def canonical_prefix(kind,new):
    return {
      "preliminary":f"قبلي {ar(new)}",
      "proposition":f"القضية {ar(new)}",
      "connection":f"الوصل {ar(new)}",
      "paradox":f"التناقض {ar(new)}",
      "dialectical_obligation":f"إلزام {ar(new)}",
    }[kind]

def replace_label_in_raw(raw,old,new):
    old=str(old)
    candidates=[]
    for m in NUM_RE.finditer(raw):
        if norm_label(m.group())==old:candidates.append(m)
    for m in ORD_RE.finditer(raw):
        if norm_label(m.group())==old:candidates.append(m)
    if old=="transition":
        candidates.extend(re.finditer(r"الانتقال",raw))
    # de-duplicate overlaps and choose the last label token in named phrases.
    uniq=[]
    for m in sorted(candidates,key=lambda x:(x.start(),x.end())):
        if not uniq or (m.start(),m.end())!=(uniq[-1].start(),uniq[-1].end()):uniq.append(m)
    assert uniq,(raw,old,new)
    m=uniq[-1]
    token=m.group()
    leading=token[:len(token)-len(token.lstrip())]
    return raw[:m.start()]+leading+ar(new)+raw[m.end():]

def replace_any_label_in_raw(raw,new):
    found=list(ANY_LABEL_RE.finditer(raw))
    assert found,(raw,new)
    m=found[-1]
    return raw[:m.start()]+ar(new)+raw[m.end():],m.span()

def old_para_ids():
    rows=load_jsonl(ROOT/"data/paragraphs.jsonl")
    return {r["id"]:r.get("para_id") for r in rows if r.get("part")=="word/document.xml"}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path);ap.add_argument("output",type=Path)
    ap.add_argument("--corpus",type=Path,required=True)
    ap.add_argument("--dependencies",type=Path,required=True)
    ap.add_argument("--report",type=Path,required=True)
    ap.add_argument("--map",dest="map_path",type=Path,required=True)
    args=ap.parse_args()

    paragraphs=load_jsonl(args.corpus/"paragraphs.jsonl")
    sections=load_jsonl(args.corpus/"sections.jsonl")
    toc=load_jsonl(args.corpus/"toc.jsonl")
    nodes=load_jsonl(args.dependencies/"nodes.jsonl")
    refs=load_jsonl(args.dependencies/"references.jsonl")
    para={r["id"]:r for r in paragraphs}
    current_by_pid={r.get("para_id"):r for r in paragraphs if r.get("para_id")}
    # The signal generator writes references in canonical numbering before this
    # pass, even when the surrounding book still has historical labels. Match
    # both the approved text and its anchor so older Word copies stay eligible
    # for migration and the first pass cannot shift current references twice.
    proof_signals=json.loads(PROOF_SIGNALS_MANIFEST.read_text(encoding="utf-8"))
    canonical_signal_text={
        pid: text
        for i,section in enumerate(proof_signals["sections"])
        for pid,text in zip(signal_ids(i,len(section["paras"])), [proof_signals["title"],*section["paras"]])
    }
    canonical_signal_locators={
        row["id"] for pid,text in canonical_signal_text.items()
        if (row:=current_by_pid.get(pid)) and row["part"]==DOC and row["text"].strip()==text
    }
    historic=old_para_ids()
    node_by_id={n["id"]:n for n in nodes}
    # Ambiguous historical labels are rewritten only while the incoming corpus
    # still exposes the legacy numbering layer. This makes the canonical pass
    # byte-idempotent after the first successful application.
    legacy_chapter_mode=any(str(s.get("physical_chapter"))=="2.5" for s in sections)

    # New labels by actual order. Repeated proposition sections share one label.
    series_maps={}
    section_new={}
    for kind in ("preliminary","proposition","connection","paradox","dialectical_obligation"):
        seq=[s for s in sections if s["kind"]==kind]
        seen={};nextn=0
        for s in seq:
            raw_old=str(s.get("label"))
            old=norm_label(raw_old) if kind=="paradox" else raw_old
            if kind=="proposition" and old in seen:
                new=seen[old]
            else:
                if kind=="connection" and old in seen:
                    raise AssertionError(
                        ("duplicate global connection label",
                         old, seen[old], s.get("start"), s.get("heading"))
                    )
                new=nextn;nextn+=1;seen[old]=new
            section_new[s["start"]]=new
        series_maps[kind]=seen
    # Historical project alias: inserted transition preliminary has been called قبلي 4.
    if "transition" in series_maps["preliminary"]:
        series_maps["preliminary"]["4"]=series_maps["preliminary"]["transition"]

    # References and declarations use different namespaces after the first
    # canonical pass.  Integer labels now denote the current canonical series;
    # only non-integer historical aliases remain eligible for legacy cleanup.
    reference_maps={kind:dict(mapping) for kind,mapping in series_maps.items()}
    if not legacy_chapter_mode:
        for kind,aliases in CANONICAL_REFERENCE_ALIASES.items():
            reference_maps[kind].update(aliases)

    legacy_scan_patterns=[
      re.compile(r"قبلي\s*(?:ناقص\s*[٠-٩0-9]+|[-−]\s*[٠-٩0-9]+)"),
      re.compile(r"(?:القضي[ةه]|قضي[ةه])\s*[-−]?[٠-٩0-9]+[.,،٫][٠-٩0-9]+"),
      re.compile(r"(?:الوصل|وصل)\s*(?:/\s*(?:المبرهنة|مبرهنة)\s*)?[-−]?[٠-٩0-9]+[.,،٫][٠-٩0-9]+"),
      re.compile(r"(?:الوصول|الوصلين|الوصلان)\s+[^\n.;:]{0,120}[٠-٩0-9]+[.,،٫][٠-٩0-9]+"),
      re.compile(r"(?:القضايا|قضايا|القضيتين|القضيتان)\s+[^\n.;:]{0,120}[٠-٩0-9]+[.,،٫][٠-٩0-9]+"),
    ]
    legacy_reference_mode=any(
        pat.search(row["text"])
        for row in paragraphs
        for pat in legacy_scan_patterns
    )

    connection_sections=[s for s in sections if s["kind"]=="connection"]
    connection_count=len(set(section_new[s["start"]] for s in connection_sections))
    assert connection_count==56,(
        "canonical connection series must contain exactly connections 0 through 55",
        connection_count,
        [(s.get("start"),s.get("label"),s.get("heading")) for s in connection_sections],
    )
    integer_connection_labels=[str(s.get("label")) for s in connection_sections]
    if integer_connection_labels and all(re.fullmatch(r"\d+",x) for x in integer_connection_labels):
        assert integer_connection_labels==list(map(str,range(56))),(
            "already-integer connection declarations are not the canonical 0 through 55 series",
            integer_connection_labels,
        )
    expected_counts={"preliminary":7,"proposition":36,"connection":56,"paradox":6,"dialectical_obligation":14 if "7E130000" in current_by_pid else 13}
    canonical_sequences={}
    for k,n in expected_counts.items():
        actual=len(set(section_new[s["start"]] for s in sections if s["kind"]==k))
        assert actual==n,(k,actual,n,series_maps[k])
        vals=[]
        for s in sections:
            if s["kind"]!=k:continue
            value=str(s.get("label"))
            if not vals or value!=vals[-1]:
                vals.append(value)
        canonical_sequences[k]=vals

    # Once the visible book already exposes the complete canonical zero-based
    # series and the historical 2.5 chapter marker is gone, the transform is a
    # byte-preserving identity. Re-resolving the already-renumbered text can
    # discover references that were historically ambiguous and would create a
    # spurious second-pass edit. Canonicalization is therefore a one-way
    # normalization with an explicit fixed point.
    canonical_input=(
        not legacy_chapter_mode
        and not legacy_reference_mode
        and all(canonical_sequences[k]==list(map(str,range(n))) for k,n in expected_counts.items())
    )
    if canonical_input:
        old_theorem_labels=["-6","-5","-4","-3","-2","-1"]+[str(i) for i in range(1,21)]
        theorem_map={"0":0,**{old:i+1 for i,old in enumerate(old_theorem_labels)}}
        mapping={
          "policy":"zero based integer labels in actual reading order; local proof-step numbers are preserved",
          "series":series_maps,
          "chapters":{"2.5":"3","3":"4"},
          "global_definitions":{"3.5":"4","4":"5","5":"6","6":"7","7":"8","8":"9","9":"10","10":"11","11":"12","12":"13","13":"14"},
          "preliminary_internal_theorems":theorem_map,
          "stable_anchor_notes":{"77A20001":"inserted preliminary becomes 0","76E30000":"transition preliminary becomes 4"},
        }
        args.output.parent.mkdir(parents=True,exist_ok=True)
        q0_edits = copy_with_q0_citations(args.input, args.output)
        report={
          "status":"applied" if q0_edits else "already_canonical",
          "q0_citation_edits":q0_edits,
          "input_sha256":hashlib.sha256(args.input.read_bytes()).hexdigest(),
          "output_sha256":hashlib.sha256(args.output.read_bytes()).hexdigest(),
          "paragraph_edits":len({r["para_id"] for r in q0_edits}),
          "replacement_operations":len(q0_edits),
          "major_series_counts":expected_counts,
          "local_numbered_proof_steps_changed":0,
          "mapping":mapping,
        }
        args.report.parent.mkdir(parents=True,exist_ok=True)
        json_dump(args.report,report)
        json_dump(args.map_path,mapping)
        print(json.dumps({k:v for k,v in report.items() if k!="mapping"},ensure_ascii=False))
        return

    target_new={}
    target_kind={}
    for s in sections:
        if s["start"] not in section_new:continue
        new=section_new[s["start"]]
        for n in nodes:
            if n.get("paragraph")==s["start"] and n.get("kind") in {
                "preliminary","proposition","connection","paradox","dialectical_argument"
            }:
                target_new[n["id"]]=new;target_kind[n["id"]]=s["kind"]

    # Stable special sequences from the original source anchors.
    # Only actual declaration paragraphs participate here. In particular
    # document:03249 is explanatory prose referring to definition 12 and must
    # never be renumbered as a second declaration.
    global_defs=[
      ("document:02987",0),("document:03013",1),("document:03022",2),("document:03046",3),
      ("document:03049",4),("document:03062",5),("document:03099",6),("document:03126",7),
      ("document:03136",8),("document:03139",9),("document:03150",10),("document:03167",11),
      ("document:03171",12),("document:03210",13),("document:03250",14),
    ]
    def_pid_new={historic[k]:v for k,v in global_defs if historic.get(k)}
    theorem_old_ids=[
      "document:01183","document:01194","document:01203","document:01214","document:01223","document:01233",
      "document:01249","document:01263","document:01275","document:01288","document:01303","document:01317",
      "document:01328","document:01339","document:01351","document:01361","document:01372","document:01387",
      "document:01398","document:01408","document:01422","document:01436","document:01448","document:01462",
      "document:01472","document:01484"
    ]
    theorem_zero_pid="1F41607B"
    theorem_pid_new={theorem_zero_pid:0}
    theorem_pid_new.update({historic[k]:i+1 for i,k in enumerate(theorem_old_ids) if historic.get(k)})
    first_theorem_row=current_by_pid.get(historic.get(theorem_old_ids[0]))
    legacy_theorem_mode=bool(first_theorem_row and re.match(
        r"\s*(?:المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*[-−]\s*[0-9٠-٩۰-۹]+",
        first_theorem_row["text"]
    ))
    for n in nodes:
        pid=n.get("word_para_id")
        if pid in def_pid_new and n.get("kind") in {"definition","short_definition"}:
            target_new[n["id"]]=def_pid_new[pid];target_kind[n["id"]]="global_definition"
        if pid in theorem_pid_new and n.get("kind")=="theorem":
            target_new[n["id"]]=theorem_pid_new[pid];target_kind[n["id"]]="preliminary_theorem"
        if pid in {"66453E4D","6B23A47B"} and n.get("kind")=="corollary":
            target_new[n["id"]]={"66453E4D":0,"6B23A47B":1}[pid]
            target_kind[n["id"]]="connection7_corollary"

    edits=defaultdict(list)
    change_log=[]
    def add(locator,start,end,repl,reason):
        if locator in canonical_signal_locators:return
        key=(para[locator]["part"],locator)
        original=para[locator]["text"][start:end]
        if original==repl:return
        edits[key].append((start,end,repl,reason,original))
        change_log.append({"part":key[0],"paragraph":locator,"para_id":para[locator].get("para_id"),"start":start,"end":end,"old":original,"new":repl,"reason":reason})

    # Canonical declarations of all major units.
    canonical_title_by_target={}
    declaration_spans={}
    for s in sections:
        if s["start"] not in section_new:continue
        loc=s["start"];new=section_new[loc];t=para[loc]["text"];a,b=prefix_span(t,s["kind"])
        repl=canonical_prefix(s["kind"],new)
        declaration_spans[loc]=(a,b)
        add(loc,a,b,repl,"major-heading")
        canonical_title_by_target[loc]=t[:a]+repl+t[b:]

    # Chapters: old 2.5 -> 3, old 3 -> 4. Apply to every explicit chapter mention.
    chapter_patterns=[
      (re.compile(rf"(?:الباب|باب){DIAC}\s+(?:الثاني{DIAC}\s+ونصف|[٢2]\s*ونصف|[٢2]\s*(?:[.,٫])\s*[٥5])"),lambda m:("الباب " if fold_word(m.group()).startswith("الباب") else "باب ")+"الثالث"),
      (re.compile(rf"(?:الباب|باب){DIAC}\s+(?:الثالث{DIAC}|٣|3)(?![0-9٠-٩])"),lambda m:("الباب " if fold_word(m.group()).startswith("الباب") else "باب ")+"الرابع"),
    ]

    # Unambiguous full-name references across all document and note parts.
    full_patterns=[
      ("preliminary",re.compile(rf"قبلي{DIAC}\s*(?P<label>ناقص\s*[0-9٠-٩۰-۹]+|الانتقال|[-−ـ]?\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)")),
      ("proposition",re.compile(rf"(?:القضي[ةه]|قضي[ةه]){DIAC}\s*(?P<label>[-−ـ]?\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)")),
      ("connection",re.compile(rf"(?:الوصل|وصل){DIAC}\s*(?:/\s*(?:المُبرهنة|المبرهنة|المبرهنه|مبرهنة|مبرهنه){DIAC}\s*)?(?P<label>[-−ـ]?\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)")),
      ("dialectical_obligation",re.compile(rf"(?:إلزام|الزام|الإلزام|الالزام){DIAC}\s*(?P<label>[0-9٠-٩۰-۹]+)")),
      ("paradox",re.compile(rf"(?:التناقض|تناقض){DIAC}\s+(?P<label>(?:صفر|ال[اأ]?ول[ىي]?|الثاني(?:ة|ه)?|الثالث(?:ة|ه)?|الرابع(?:ة|ه)?|الخامس(?:ة|ه)?|السادس(?:ة|ه)?){DIAC}|[0-9٠-٩۰-۹]+)")),
    ]
    # Direct plural citations are not represented as named-unit nodes in the
    # dependency graph. Rewrite only compact numeric lists/ranges immediately
    # governed by the plural unit noun.
    pn=r"(?:ناقص\s*[0-9٠-٩۰-۹]+|[-−]?[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?)"
    sep=r"(?:\s*(?:و|أو|او|إلى|الى|حتى|[-–—]|،|,)\s*)"
    plural_patterns=[
      ("connection",re.compile(rf"(?:الوصول|الوصلين|الوصلان)\s+(?:من\s+)?(?P<body>{pn}(?:{sep}{pn})+)")),
      ("proposition",re.compile(rf"(?:القضايا|قضايا|القضيتين|القضيتان)\s+(?:من\s+)?(?P<body>{pn}(?:{sep}{pn})+)")),
    ]
    projected_toc_rows={item["toc"] for item in toc if item.get("target") in canonical_title_by_target}
    plural_num_re=re.compile(
        r"ناقص\s*[0-9٠-٩۰-۹]+|(?<![0-9٠-٩۰-۹])[-−]\s*[0-9٠-٩۰-۹]+|[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?"
    )
    for r in paragraphs:
        text=r["text"]
        if legacy_chapter_mode:
            for cp,fn in chapter_patterns:
                for m in cp.finditer(text):add(r["id"],m.start(),m.end(),fn(m),"chapter-reference")
        if r["id"] not in projected_toc_rows:
            for kind,pat in full_patterns:
                mapping=reference_maps[kind]
                for m in pat.finditer(text):
                    decl=declaration_spans.get(r["id"])
                    if decl is not None and m.start()<decl[1] and m.end()>decl[0]:
                        continue
                    old=norm_label(m.group("label"))
                    if old not in mapping:continue
                    new=mapping[old]
                    # Replace the label token only. This preserves attached
                    # Arabic prepositions and grammatical/diacritic material.
                    a,b=m.span("label")
                    add(r["id"],a,b,ar(new),f"{kind}-full-reference")
            for kind,pat in plural_patterns:
                mapping=reference_maps[kind]
                for pm in pat.finditer(text):
                    body_start=pm.start("body")
                    body=pm.group("body")
                    for nm in plural_num_re.finditer(body):
                        old=norm_label(nm.group())
                        if old not in mapping:continue
                        a=body_start+nm.start();b=body_start+nm.end()
                        add(r["id"],a,b,ar(mapping[old]),f"{kind}-plural-reference")
            # Three stale decimal-like labels were never named units. Resolve
            # them by the project review evidence instead of inventing units.
            for sm in re.finditer(r"(?:القضي[ةه]|قضي[ةه])\s*8[.,،٫]1",text):
                repl=canonical_prefix("proposition",CANONICAL_REFERENCE_ALIASES["proposition"]["8.5"])
                add(r["id"],sm.start(),sm.end(),repl,"stale-8.1-to-reviewed-8.5")
            old7=ar(10)
            for sm,repl in [
                (re.search(r"لازمة\s+(?:الوصل|وصل)\s*7[.,،٫]1",text),f"اللازمة {ar(0)} من الوصل {old7}"),
                (re.search(r"لازمة\s+(?:الوصل|وصل)\s*7[.,،٫]2",text),f"اللازمة {ar(1)} من الوصل {old7}"),
            ]:
                if sm:add(r["id"],sm.start(),sm.end(),repl,"resolve-stale-connection-sublemma")
            # One prose summary cites earlier connections by bare numbers under
            # the governing plural noun; preserve its two semantic targets.
            if "الوصول السابقة" in text:
                for old,new in (("8.5",12),("9",13)):
                    if new is None:continue
                    for nm in re.finditer(rf"(?<![0-9٠-٩]){re.escape(old)}(?![0-9٠-٩])",text):
                        add(r["id"],nm.start(),nm.end(),ar(new),"plural-prose-connection-reference")

    # Global definition declarations, including the formal T12 declaration.
    for oldid,new in global_defs:
        pid=historic.get(oldid)
        row=current_by_pid.get(pid)
        if not row:continue
        loc=row["id"];t=row["text"]
        if oldid=="document:03210":
            # Historical T12 is normalized to definition 13 on the first pass.
            # Once canonical, leave the declaration byte-untouched.
            canonical=re.match(r"\s*(?:التعريف|تعريف)\s*(?P<label>[0-9٠-٩۰-۹]+)\*?",t)
            if canonical and norm_label(canonical.group("label"))==str(new):
                continue
            mr=re.match(r"\s*ت\s*[١٢٣٤٥٦٧٨٩٠0-9]+\*?",t);assert mr,(oldid,t[:80])
            star="*" if "*" in mr.group() else ""
            add(loc,mr.start(),mr.end(),f"تعريف {ar(new)}{star}","global-definition-heading")
            continue
        mr=re.match(r"\s*(?:التعريف|تعريف)\s*[0-9٠-٩۰-۹]+(?:[.,،٫][0-9٠-٩۰-۹]+)?\*?",t)
        assert mr,(oldid,t[:100])
        star="*" if "*" in mr.group() else ""
        add(loc,mr.start(),mr.end(),f"تعريف {ar(new)}{star}","global-definition-heading")

    # Canonical local theorem sequence by actual declaration order:
    # existing theorem zero first, then historical -6..-1, then 1..20.
    zero_row=current_by_pid.get(theorem_zero_pid)
    assert zero_row,(theorem_zero_pid,"missing theorem zero")
    zm=re.match(r"\s*(?:المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*(?P<label>صفر|[٠0])",zero_row["text"])
    assert zm,(theorem_zero_pid,zero_row["text"][:100])
    za,zb=zm.span("label")
    add(zero_row["id"],za,zb,"٠","preliminary-theorem-heading-zero")
    for oldid,new in zip(theorem_old_ids,range(1,len(theorem_old_ids)+1)):
        row=current_by_pid.get(historic.get(oldid))
        assert row,(oldid,historic.get(oldid))
        mr=re.match(r"\s*(?:المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*(?P<label>[-−]?[0-9٠-٩۰-۹]+)",row["text"])
        assert mr,(oldid,row["text"][:100])
        a,b=mr.span("label")
        add(row["id"],a,b,ar(new),"preliminary-theorem-heading")

    # Target-aware references preserve target paragraph identity even when
    # canonical syntax changes kind, such as old "مبرهنة 1" naming a connection.
    local_theorem_first=current_by_pid[theorem_zero_pid]["index"]
    local_theorem_last=current_by_pid[historic[theorem_old_ids[-1]]]["index"]
    global_def_pids=set(def_pid_new)
    # Major named-unit references are fully handled by full_patterns above
    # with label-only replacement including attached Arabic clitics. Keep the
    # graph pass for forms whose target identity changes interpretation.
    graph_kinds={"short_proposition","theorem","definition","short_definition","corollary"}
    for ref in refs:
        kind=ref.get("kind")
        if kind not in graph_kinds:continue
        loc=ref["source_paragraph"]
        prow=para.get(loc,{})
        if kind=="theorem" and legacy_theorem_mode and prow.get("part")==DOC and local_theorem_first<=prow.get("index",0)<=local_theorem_last:
            # The dedicated local-theorem pass below owns this historical
            # sequence and its intra-sequence references.
            continue
        ids=list(ref.get("targets") or [])
        candidates=list(ref.get("candidates") or [])
        chosen=None
        if len(ids)==1:chosen=ids[0]
        elif not ids and len(candidates)==1:chosen=candidates[0]
        elif not ids and candidates:
            mapped=[x for x in candidates if x in target_new]
            if mapped and len({target_new[x] for x in mapped})==1 and len(mapped)==len(candidates):
                chosen=mapped[0]
            elif kind=="definition" and mapped:
                globals_=[x for x in mapped if node_by_id[x].get("word_para_id") in global_def_pids]
                if len(globals_)==1:chosen=globals_[0]
            elif kind=="short_definition":
                if mapped and len({target_new[x] for x in mapped})==1:chosen=mapped[0]
        if not chosen or chosen not in target_new:continue
        new=target_new[chosen];tk=target_kind.get(chosen)
        raw=ref["raw"];a0,b0=ref["span"]
        if kind=="short_proposition" and tk=="proposition":
            old=str(ref.get("label"))
            if old.startswith("-"):
                # A negative shorthand would collide with the new positive
                # local shorthand namespace after renumbering, so spell out
                # the major proposition explicitly.
                add(loc,a0,b0,f"القضية {ar(new)}","graph-reference:negative-short-proposition-to-major")
            else:
                try:newraw=replace_label_in_raw(raw,old,new)
                except AssertionError:continue
                add(loc,a0,b0,newraw,"graph-reference:short-proposition-label")
            continue
        if kind=="theorem" and tk=="connection":
            folded=fold_word(raw).lstrip()
            if folded.startswith("بالمبرهنه") or folded.startswith("بمبرهنه"):
                repl=f"بالوصل {ar(new)}"
            elif folded.startswith("للمبرهنه") or folded.startswith("لمبرهنه"):
                repl=f"للوصل {ar(new)}"
            else:
                repl=f"الوصل {ar(new)}"
            add(loc,a0,b0,repl,"graph-reference:theorem-to-connection")
            continue
        if kind=="corollary" and tk=="connection7_corollary":
            # The corollary label is already local to its explicit connection
            # qualifier.  Rewriting the qualifier is owned by the ordinary
            # connection-reference pass; expanding the local label here would
            # duplicate the qualifier and redirect the citation.
            continue
        # Major named units retain section qualifiers and surrounding
        # syntax. Match the original unit label itself rather than the last
        # numeric/ordinal token in the phrase, because proposition references
        # can contain a later section number.
        old=str(ref.get("label"))
        try:
            newraw=replace_label_in_raw(raw,old,new)
        except AssertionError:
            continue
        if newraw==raw:continue
        # Emit only the smallest differing span when possible so generic and
        # graph-based passes converge on one edit.
        left=0
        while left<min(len(raw),len(newraw)) and raw[left]==newraw[left]:left+=1
        rr=len(raw);nn=len(newraw)
        while rr>left and nn>left and raw[rr-1]==newraw[nn-1]:rr-=1;nn-=1
        add(loc,a0+left,a0+rr,newraw[left:nn],f"graph-reference:{kind}")

    # Full theorem references inside the historical preliminary-zero range are local
    # to the renumbered theorem sequence even when the legacy graph marked them unresolved.
    first=current_by_pid[theorem_zero_pid]["index"]
    last=current_by_pid[historic[theorem_old_ids[-1]]]["index"]
    old_theorem_labels=["-6","-5","-4","-3","-2","-1"]+[str(i) for i in range(1,21)]
    theorem_map={"0":0,**{old:i+1 for i,old in enumerate(old_theorem_labels)}}
    if legacy_theorem_mode:
        for r in paragraphs:
            if r.get("part")!=DOC or not(first<=r.get("index",0)<=last):continue
            for m in re.finditer(r"(?<!\w)[وفبلك]?(?:المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*(?P<label>صفر|[-−]?[0-9٠-٩۰-۹]+)",r["text"]):
                old=norm_label(m.group("label"))
                if old in theorem_map:
                    a,b=m.span("label")
                    add(r["id"],a,b,ar(theorem_map[old]),"preliminary-theorem-reference")

    # Residual legacy named-unit forms.  The ordinary full-reference
    # patterns intentionally require a clean word boundary and the dependency
    # graph handles most clitic forms.  This final legacy-only pass changes
    # only the numeric token of negative/fractional labels that cannot occur
    # in the canonical layer, so attached Arabic clitics remain untouched.
    def overlaps_existing(locator,a,b):
        key=(para[locator]["part"],locator)
        return any(xa<b and xb>a for xa,xb,*_ in edits.get(key,[]))

    if legacy_chapter_mode or legacy_reference_mode:
        residual_specs=[
          ("preliminary",re.compile(r"قبلي\s*(?P<label>ناقص\s*[0-9٠-٩۰-۹]+|[-−]\s*[0-9٠-٩۰-۹]+)")),
          ("proposition",re.compile(r"(?:القضي[ةه]|قضي[ةه])\s*(?P<label>[-−]\s*[0-9٠-٩۰-۹]+|[0-9٠-٩۰-۹]+[.,،٫][0-9٠-٩۰-۹]+)")),
          ("connection",re.compile(r"(?:الوصل|وصل)\s*(?:/\s*(?:المُبرهنة|المبرهنة|المبرهنه|مبرهنة|مبرهنه)\s*)?(?P<label>[-−]\s*[0-9٠-٩۰-۹]+|[0-9٠-٩۰-۹]+[.,،٫][0-9٠-٩۰-۹]+)")),
        ]
        for row in paragraphs:
            text=row["text"]
            if row.get("role")=="toc":
                continue
            for kind,pat in residual_specs:
                mapping=reference_maps[kind]
                for m in pat.finditer(text):
                    old=norm_label(m.group("label"))
                    if old not in mapping:
                        continue
                    a,b=m.span("label")
                    if overlaps_existing(row["id"],a,b):
                        continue
                    add(row["id"],a,b,ar(mapping[old]),f"{kind}-residual-legacy-reference")

            # Historical typo: 8.1 here names the proposition whose actual
            # declaration is old 8.5, the chapter-one result on common
            # predication.  Normalize by the target proposition identity.
            for m in re.finditer(r"(?:القضي[ةه]|قضي[ةه])\s*(?P<label>[٨8][.,،٫][١1])",text):
                a,b=m.span("label")
                if not overlaps_existing(row["id"],a,b):
                    add(row["id"],a,b,ar(series_maps["proposition"]["8.5"]),"proposition-legacy-alias-8.1-to-8.5")

            # Historical 7.1/7.2 are not separate connections.  They denote
            # the first and second corollaries inside old connection 7.
            aliases=[
              (re.compile(r"لازم[ةه]\s+(?:الوصل|وصل)\s*[٧7][.,،٫][١1]"),f"اللازمة {ar(0)} من الوصل {ar(series_maps['connection']['7'])}","connection7-corollary-0-reference"),
              (re.compile(r"لازم[ةه]\s+(?:الوصل|وصل)\s*[٧7][.,،٫][٢2]"),f"اللازمة {ar(1)} من الوصل {ar(series_maps['connection']['7'])}","connection7-corollary-1-reference"),
            ]
            for pat,repl,reason in aliases:
                for m in pat.finditer(text):
                    if not overlaps_existing(row["id"],m.start(),m.end()):
                        add(row["id"],m.start(),m.end(),repl,reason)

            # Direct global-definition 3.5 references are a stable historical
            # alias of the declaration absorbed as canonical definition 4.
            for m in re.finditer(r"(?:(?:التعريف)|(?:تعريف))\s*(?P<label>[٣3][.,،٫][٥5])",text):
                a,b=m.span("label")
                if not overlaps_existing(row["id"],a,b):
                    add(row["id"],a,b,ar(4),"global-definition-residual-3.5")

            # Numeric chapter 2.5 occurs in prose as well as the chapter title.
            for m in re.finditer(r"(?:(?:الباب)|(?:باب))\s+(?P<label>[٢2]\s*[.,٫]\s*[٥5])",text):
                a,b=m.span()
                if not overlaps_existing(row["id"],a,b):
                    prefix="الباب" if m.group().startswith("الباب") else "باب"
                    add(row["id"],a,b,f"{prefix} الثالث","chapter-residual-2.5")

        # Canonicalize the two explicitly authored corollary headings in old
        # connection 7 to their own zero-based local sequence.
        conn7=next(s for s in sections if s["kind"]=="connection" and str(s.get("label"))=="7")
        lo=int(conn7["start"].split(":")[1]);hi=int(conn7["end"].split(":")[1])
        for row in paragraphs:
            if row.get("part")!=DOC or not row["id"].startswith("document:"):
                continue
            idx=int(row["id"].split(":")[1])
            if not (lo<=idx<=hi):
                continue
            mt=re.match(r"\s*فَ?صِل\s*/\s*لازم[ةه]\s*(?P<label>[١٢12])",row["text"])
            if not mt:
                continue
            old=norm_label(mt.group("label"))
            new={"1":0,"2":1}[old]
            a,b=mt.span("label")
            if not overlaps_existing(row["id"],a,b):
                add(row["id"],a,b,ar(new),"connection7-local-corollary-heading")

    # TOC cached visible titles are projected from the fully edited body
    # heading so references inside a heading receive the same canonical labels.
    # Page labels and bookmarks stay untouched.
    for item in toc:
        target=item.get("target")
        if target in canonical_title_by_target:
            row=para[item["toc"]];title=item.get("title") or ""
            target_row=para[target]
            projected=target_row["text"]
            target_key=(target_row["part"],target)
            for a,b,repl,reason,old in sorted(edits.get(target_key,[]),key=lambda x:x[0],reverse=True):
                projected=projected[:a]+repl+projected[b:]
            newtitle=projected
            if row["text"].startswith(title):
                add(row["id"],0,len(title),newtitle,"toc-title")
        # chapter headings are handled by the global chapter phrase pass.

    # Merge duplicate edits and reject semantic conflicts/overlaps.
    clean={}
    for key,items in edits.items():
        uniq={}
        for a,b,repl,reason,old in items:
            k=(a,b)
            if k in uniq and uniq[k][0]!=repl:
                prior=uniq[k]
                compact=lambda s:re.sub(r"\s+","",s)
                if compact(prior[0])==compact(repl):
                    # Multiple resolution paths may reach the same target while
                    # inheriting different legacy spacing. Canonicalize only
                    # this orthographic difference; numeric disagreement still
                    # remains a hard failure.
                    candidates=(prior[0],repl)
                    canon=max(candidates,key=lambda s:(bool(re.search(r"\D\s+[٠-٩0-9]",s)),len(s)))
                    uniq[k]=(canon,prior[1]+"+"+reason,old)
                    continue
                raise AssertionError(("conflicting replacements",key,k,uniq[k],(repl,reason,old)))
            uniq[k]=(repl,reason,old)
        ordered=sorted([(a,b,*v) for (a,b),v in uniq.items()],reverse=True)
        prev_start=None
        for a,b,repl,reason,old in ordered:
            if prev_start is not None and b>prev_start:
                raise AssertionError(("overlapping replacements",key,(a,b,repl,reason),prev_start))
            prev_start=a
        clean[key]=ordered

    with ZipFile(args.input) as src:
        roots={}
        for part in {k[0] for k in clean}:
            roots[part]=E.fromstring(src.read(part),E.XMLParser(remove_blank_text=False,huge_tree=True,resolve_entities=False))
        locator_nodes={}
        paraid_nodes={}
        for part,root in roots.items():
            prefix=Path(part).stem
            for i,pnode in enumerate(root.iter(W+"p"),1):
                locator_nodes[(part,f"{prefix}:{i:05d}")]=pnode
                pid=pnode.get(W14+"paraId")
                if pid:
                    paraid_nodes[(part,pid)]=pnode
        for key,items in clean.items():
            row=para[key[1]]
            pid=row.get("para_id")
            # Corpus locators may intentionally skip tagged decorative carriers.
            # Prefer the stable Word paraId so later layout layers cannot shift
            # a semantic heading onto a different physical paragraph.
            p=paraid_nodes.get((key[0],pid)) if pid else None
            if p is None:
                p=locator_nodes[key]
            assert visible_text(p)==row["text"],(key,pid,row["text"][:180],visible_text(p)[:180],"corpus-to-word-anchor")
            # offsets are from the original current corpus; descending order preserves them.
            for a,b,repl,reason,old in items:
                now=visible_text(p)
                assert now[a:b]==old,(key,pid,a,b,old,now[a:b],reason)
                replace_span(p,a,b,repl)
        args.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(args.output,"w") as out:
            out.comment=src.comment
            for info in src.infolist():
                data=E.tostring(roots[info.filename],encoding="UTF-8",xml_declaration=True,standalone=True) if info.filename in roots else src.read(info.filename)
                if info.filename == DOC:
                    data, q0_edits = correct_q0_citations(data)
                out.writestr(copy(info),data)
    with ZipFile(args.output) as z:
        assert z.testzip() is None

    mapping={
      "policy":"zero based integer labels in actual reading order; local proof-step numbers are preserved",
      "series":series_maps,
      "chapters":{"2.5":"3","3":"4"},
      "global_definitions":{"3.5":"4","4":"5","5":"6","6":"7","7":"8","8":"9","9":"10","10":"11","11":"12","12":"13","13":"14"},
      "preliminary_internal_theorems":theorem_map,
      "legacy_reference_aliases":{
        "proposition":{"8.1":"8.5 -> canonical 16"},
        "connection":{"7.1":"corollary 0 of old 7 -> canonical connection 10","7.2":"corollary 1 of old 7 -> canonical connection 10"}
      },
      "stable_anchor_notes":{
        "77A20001":"inserted preliminary becomes 0",
        "76E30000":"transition preliminary becomes 4"
      }
    }
    edit_manifest=[
      {
        "part":part,
        "locator":locator,
        "para_id":para.get(locator,{}).get("para_id"),
        "start":a,
        "end":b,
        "old":old,
        "new":repl,
        "reason":reason,
      }
      for (part,locator),items in sorted(clean.items())
      for a,b,repl,reason,old in sorted(items,key=lambda x:x[0])
    ]
    report={
      "status":"applied",
      "input_sha256":hashlib.sha256(args.input.read_bytes()).hexdigest(),
      "output_sha256":hashlib.sha256(args.output.read_bytes()).hexdigest(),
      "q0_citation_edits":q0_edits,
      "paragraph_edits":len(set(k[1] for k in clean) | {current_by_pid[r["para_id"]]["id"] for r in q0_edits}),
      "replacement_operations":sum(len(v) for v in clean.values())+len(q0_edits),
      "major_series_counts":expected_counts,
      "local_numbered_proof_steps_changed":0,
      "edit_manifest":edit_manifest,
      "mapping":mapping
    }
    args.report.parent.mkdir(parents=True,exist_ok=True)
    json_dump(args.report,report);json_dump(args.map_path,mapping)
    print(json.dumps({k:v for k,v in report.items() if k!="mapping"},ensure_ascii=False))

if __name__=="__main__":
    main()
