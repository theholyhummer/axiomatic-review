#!/usr/bin/env python3
"""Comprehensive first-book proposition audit gate.

Checks the current reviewed Word text, objection/reply coverage, deprecated
logical formulations, historical finding anchors, and formal/scope coverage.
It separates semantic/textual failures from incomplete scope indexing.
"""
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import csv, json, re, sys

ROOT=Path(__file__).resolve().parents[1]
DOCX=ROOT/"edits/r2-reviewed.docx"
DATA=ROOT/"data/paragraphs.jsonl"
INV=ROOT/"review/scope-inventory.tsv"
PROOF=ROOT/"review/proof-steps.tsv"
FORMAL_SCOPE=ROOT/"formal/scope.tsv"
OUT=ROOT/"review/proposition-comprehensive-audit-verification.json"

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"

def plain(p):
    return "".join(t.text or "" for t in p.iter(W+"t"))

source=[]
for line in DATA.read_text(encoding="utf-8").splitlines():
    if line.strip():
        source.append(json.loads(line))
by_loc={x["id"]:x for x in source}
by_pid={x["para_id"]:x for x in source}

with ZipFile(DOCX) as z:
    root=ET.fromstring(z.read("word/document.xml"))
word={}
for p in root.iter(W+"p"):
    pid=p.get(W14+"paraId")
    if pid:
        word[pid]=plain(p)

scopes=[]
with INV.open(encoding="utf-8") as f:
    rows=list(csv.DictReader(f,delimiter="\t"))
for r in rows:
    start=int(r["start"].split(":")[1])
    end=int(r["end"].split(":")[1])
    heading=r["heading"]
    if 3332 <= start <= 7900 and ("القضية" in heading or "قضية 23" in heading):
        scopes.append({"scope":r["scope"],"heading":heading,"start":start,"end":end})

mapped=set()
with FORMAL_SCOPE.open(encoding="utf-8") as f:
    next(f,None)
    for line in f:
        c=line.rstrip("\n").split("\t")
        if len(c)>1:
            mapped.update(x for x in c[1].split() if x)

proof_steps=[]
with PROOF.open(encoding="utf-8") as f:
    proof_steps=list(csv.DictReader(f,delimiter="\t"))

# Reject obsolete proof bridges, not the restored original proposition claims.
# The claim-restoration gate deliberately preserves phrases such as
# "مرجع خارج برهاني", the unrestricted substance conclusion, and Q23's
# unrestricted conclusion.  Treating those claims themselves as deprecated
# made this audit contradict the claim lock in AGENTS.md.
deprecated=[
    re.compile(r"م[٣3]\s+التسلسل والدور محال\s*\(القضية\s*5\)"),
    re.compile(r"التسلسل محال(?:\s+أيض[اأ])?\s+لعدم وجود بداية"),
    re.compile(r"عدم الوجوب بالذات يثبت بأن الوجود ليس داخلاً في حد"),
    re.compile(r"كل\s+دليل\s+مطلق.?ا.*قفل القضية\s*٢?23"),
]

historical={
 "O11":["document:03950","document:03951"],
 "O12":["document:04392","document:04395"],
 "O13":["document:04502"],
 "O14":["document:04740","document:04940","document:05026"],
 "O15":["document:05501"],
 "O16":["document:06297","document:06298"],
 "O17":["document:06575","document:06674"],
 "O18":["document:06744"],
 "O19":["document:06853","document:06900","document:06903","document:06905","document:07062","document:07098"],
 "O20":["document:06835","document:06871","document:06876","document:07154"],
 "M01":["document:07899"],
 "M39":["document:06894","document:07308","document:07356"],
 "M40":["document:07404","document:07697"],
}

report={"scopes":[],"semantic_failures":[],"historical":{}}
for sc in scopes:
    paras=[x for x in source if sc["start"] <= int(x["id"].split(":")[1]) <= sc["end"]]
    current=[(x,word.get(x["para_id"],x["text"])) for x in paras]
    objections=[]
    missing=[]
    for i,(p,t) in enumerate(current):
        if not t.strip().startswith("اعتراض"):
            continue
        objections.append(p["id"])
        block=[t]
        for j in range(i+1,min(len(current),i+4)):
            u=current[j][1].strip()
            if u.startswith("اعتراض"):
                break
            if u:
                block.append(u)
            if u.startswith("تنبيهات") or u.startswith("ملحوظات"):
                break
        joined=" ".join(block)
        if "الجواب" not in joined and "جواب:" not in joined and "جوابه" not in joined:
            # A reply may be integrated after the colon in the same objection.
            # Require at least one inferential marker after the initial objection.
            rest=joined.split(":",1)[1] if ":" in joined else ""
            proof_marker = re.search(
                r"(لنفرض|لنفترض|فإن|فان|إذا|اذا|فيثبت|يثبت|ثبت|فيلزم|يلزم|"
                r"يستلزم|ينتج|يُفحص|يفحص|يرد|رددناه|حصر|تناقض|"
                r"لا\\s+(?:يساوي|يلزم|يستلزم|يكفي)|بالاستناد|بحسب|"
                r"الخطو(?:ة|ات)|(?:^|[\\s،(])(?:ت|م|ق)[٠-٩0-9]+)",
                rest)
            if not proof_marker:
                missing.append(p["id"])
    stale=[]
    for p,t in current:
        if any(rx.search(t) for rx in deprecated):
            stale.append(p["id"])
    step_rows=[r for r in proof_steps if r["scope"]==sc["scope"]]
    step_locs=sorted({r["original_anchor"] for r in step_rows})
    covered=sum(1 for loc in step_locs if (by_loc.get(loc) and by_loc[loc]["para_id"] in mapped))
    row={
      "scope":sc["scope"],"heading":sc["heading"],"start":sc["start"],"end":sc["end"],
      "objections":len(objections),"missing_reply":missing,"deprecated":stale,
      "proof_step_anchors":len(step_locs),"formal_scope_mapped":covered,
      "formal_scope_pct":round(100*covered/len(step_locs),1) if step_locs else 100.0,
    }
    report["scopes"].append(row)
    if missing or stale:
        report["semantic_failures"].append({"scope":sc["scope"],"missing_reply":missing,"deprecated":stale})

for key,locs in historical.items():
    vals=[]
    for loc in locs:
        p=by_loc.get(loc)
        vals.append({"locator":loc,"para_id":p["para_id"] if p else None,
                     "text":word.get(p["para_id"],p["text"]) if p else None})
    report["historical"][key]=vals

report["summary"]={
  "scopes":len(report["scopes"]),
  "semantic_failures":len(report["semantic_failures"]),
  "proof_step_anchors":sum(x["proof_step_anchors"] for x in report["scopes"]),
  "formal_scope_mapped":sum(x["formal_scope_mapped"] for x in report["scopes"]),
}
OUT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
print(json.dumps(report["summary"],ensure_ascii=False))
if report["semantic_failures"]:
    print(json.dumps(report["semantic_failures"],ensure_ascii=False,indent=2))
    sys.exit(2)
