#!/usr/bin/env python3
"""Trace uses of the original Q5 claim through connection proof references."""
from pathlib import Path
import csv,json,re
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from collections import defaultdict,deque
ROOT=Path(__file__).resolve().parents[1]
DOCX=ROOT/"edits/r2-reviewed.docx"
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
PAR=ROOT/"data/paragraphs.jsonl"
REF=ROOT/"data/dependencies/references.jsonl"
INV=ROOT/"review/scope-inventory.tsv"
UNITS=ROOT/"data/units.jsonl"
OUT=ROOT/"review/q5-connection-dependency-trace.json"

paras=[json.loads(x) for x in PAR.read_text(encoding="utf-8").splitlines() if x.strip()]
with ZipFile(DOCX) as z:
    root=ET.fromstring(z.read("word/document.xml"))
word={}
for p in root.iter(W+"p"):
    pid=p.get(W14+"paraId")
    if pid:
        word[pid]="".join(t.text or "" for t in p.iter(W+"t"))
def text_of(p):
    return word.get(p["para_id"],p["text"])

byid={x["id"]:x for x in paras}
refs=[json.loads(x) for x in REF.read_text(encoding="utf-8").splitlines() if x.strip()]
units=[json.loads(x) for x in UNITS.read_text(encoding="utf-8").splitlines() if x.strip()]
with INV.open(encoding="utf-8") as f:
    inv=list(csv.DictReader(f,delimiter="\t"))
connections=[x for x in inv if (x["heading"] or "").startswith("الوصل /")]

# Graph edge source paragraph -> referenced target paragraph.
edges=defaultdict(set)
reverse=defaultdict(set)
for r in refs:
    s=r.get("source_paragraph") or r.get("source")
    for t in r.get("targets") or []:
        edges[s].add(t);reverse[t].add(s)

q5root="document:04330"
q5_direct_sources={r.get("source_paragraph") for r in refs if q5root in (r.get("targets") or [])}
q5_direct_sources.discard(None)

# Include explicit phrases that the resolver may leave as a local mention.
q5rx=re.compile(r"(?:القضية|ق)\s*[٥5](?![٠-٩0-9])")
q5_direct_sources={p["id"] for p in paras if q5rx.search(text_of(p))}

def q5_kind(text):
    has_reg="تسلسل" in text
    has_cycle="دور" in text
    if has_reg and re.search(r"(?:لا يستعمل[^.،؛]{0,50}التسلسل|لا يرد[^.،؛]{0,80}مجرد لا نهايت|"
                             r"لا يمنع[^.،؛]{0,80}سلسلة بلا اول|عند ادعائها تمام|"
                             r"تمام ما به القوام المنجز|شهادة|متولد|متولدة|Generated|"
                             r"حسن\s*التاسيس|حسن\s*التأسيس)",text):
        if has_cycle and re.search(r"(?:الدور|توقف متبادل|سبق الشيء لنفسه)",text):
            return "cycle_only_with_regress_disclaimer"
        return "qualified_regress"
    if has_reg and has_cycle:return "unqualified_cycle_and_regress"
    if has_reg:return "unqualified_regress"
    if has_cycle:return "cycle_only"
    return "other_q5_use"

def descendants(seed,scope_ids):
    seen=set();q=deque([seed])
    while q:
        t=q.popleft()
        for s in reverse.get(t,()):
            if s in scope_ids and s not in seen:
                seen.add(s);q.append(s)
    return seen

result=[]
for sc in connections:
    start=int(sc["start"].split(":")[1]);end=int(sc["end"].split(":")[1])
    scope_ids={p["id"] for p in paras if start<=p["index"]<=end}
    direct=sorted(scope_ids & q5_direct_sources,key=lambda x:byid[x]["index"])
    rows=[]
    for d in direct:
        dep=descendants(d,scope_ids)
        ordered=sorted(dep,key=lambda x:byid[x]["index"])
        rows.append({"locator":d,"para_id":byid[d]["para_id"],"text":text_of(byid[d]),
                     "kind":q5_kind(text_of(byid[d])),"downstream_count":len(dep),
                     "downstream":ordered,
                     "downstream_regress":[{"locator":x,"text":text_of(byid[x])} for x in ordered if "تسلسل" in text_of(byid[x])],
                     "downstream_cycle":[{"locator":x,"text":byid[x]["text"]} for x in ordered if "دور" in text_of(byid[x])]})
    # Results and last numbered steps in scope for reachability diagnostics.
    scope_units=[u for u in units if u.get("scope")==sc["scope"]]
    result_locs=[u.get("start") for u in scope_units if u.get("kind")=="result" and u.get("start")]
    numbered=[u for u in scope_units if u.get("kind")=="numbered_step"]
    last_step=numbered[-1].get("start") if numbered else None
    tainted=set()
    for row in rows:
        if row["kind"] in {"unqualified_cycle_and_regress","unqualified_regress"}:
            tainted.update(row["downstream"]);tainted.add(row["locator"])
    result.append({"scope":sc["scope"],"heading":sc["heading"],"direct":rows,
                   "unqualified_q5_sources":[x["locator"] for x in rows if x["kind"] in {"unqualified_cycle_and_regress","unqualified_regress"}],
                   "tainted_result_locators":[x for x in result_locs if x in tainted],
                   "last_step":last_step,"last_step_tainted":last_step in tainted if last_step else False,
                   "tainted_count":len(tainted)})
report={"q5_root":q5root,"connections":result,
        "summary":{
          "connection_scopes":len(result),
          "direct_q5_scopes":sum(bool(x["direct"]) for x in result),
          "scopes_with_unqualified_regress_premise":sum(bool(x["unqualified_q5_sources"]) for x in result),
          "scopes_whose_last_step_is_reference_reachable_from_unqualified_q5":sum(bool(x["last_step_tainted"]) for x in result),
          "scopes_with_result_marker_reachable_from_unqualified_q5":sum(bool(x["tainted_result_locators"]) for x in result)
        }}
OUT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
print(json.dumps(report["summary"],ensure_ascii=False))
