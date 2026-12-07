#!/usr/bin/env python3
"""Build direct textual dependency inventory for every connection scope."""
from pathlib import Path
import csv,json,re
from zipfile import ZipFile
from xml.etree import ElementTree as ET
ROOT=Path(__file__).resolve().parents[1]
DOCX=ROOT/"edits/r2-reviewed.docx"
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
P=ROOT/"data/paragraphs.jsonl"
I=ROOT/"review/scope-inventory.tsv"
OUT=ROOT/"review/all-connections-dependency-inventory.json"
paras=[json.loads(x) for x in P.read_text(encoding="utf-8").splitlines() if x.strip()]
with ZipFile(DOCX) as z:
    root=ET.fromstring(z.read("word/document.xml"))
word={}
for p in root.iter(W+"p"):
    pid=p.get(W14+"paraId")
    if pid:
        word[pid]="".join(t.text or "" for t in p.iter(W+"t"))
def text_of(p):
    return word.get(p["para_id"],p["text"])

with I.open(encoding="utf-8") as f: inv=list(csv.DictReader(f,delimiter="\t"))
conn=[r for r in inv if (r["heading"] or "").startswith("الوصل /")]
patterns={
 "Q5":re.compile(r"(?:القضية|ق)\s*[٥5](?![٠-٩0-9])"),
 "Q7":re.compile(r"(?:القضية|ق)\s*[٧7](?![\.٫٠-٩0-9])"),
 "Q7.4":re.compile(r"(?:القضية|ق)\s*[٧7][\.٫،,]?\s*[٤4]"),
 "Q7.5":re.compile(r"(?:القضية|ق)\s*[٧7][\.٫،,]?\s*[٥5]"),
 "Q7.6":re.compile(r"(?:القضية|ق)\s*[٧7][\.٫،,]?\s*[٦6]"),
}
# connection references
for n in ["-2","-1","0","1","2","3","4","5","6","6.5","7","8","8.5","9","10","11","12","12.4","12.5","13","14","14.5","14.7","15","16","17","18","19","20","21","21.5","22","23","24","25","26","27","27.5","28","29","30","31","31.5","32","33","34","35"]:
    ar=n.translate(str.maketrans("0123456789.-","٠١٢٣٤٥٦٧٨٩٫-"))
    patterns["W"+n]=re.compile(r"(?:الوصل|المبرهنة)\s*(?:"+re.escape(n)+r"|"+re.escape(ar)+r")(?![\.٫٠-٩0-9])")
rows=[]
for s in conn:
    start=int(s["start"].split(":")[1]);end=int(s["end"].split(":")[1])
    block=[p for p in paras if start<=p["index"]<=end]
    deps={}
    for key,rx in patterns.items():
        hits=[{"locator":p["id"],"para_id":p["para_id"],"text":text_of(p)} for p in block if rx.search(text_of(p))]
        if hits:deps[key]=hits
    # first substantive paragraphs after heading
    title=[text_of(p) for p in block[:8] if text_of(p).strip()]
    rows.append({"scope":s["scope"],"heading":s["heading"],"start":s["start"],"end":s["end"],
                 "opening":title,"dependencies":deps})
report={"scopes":rows,
 "q5_direct":[{"heading":r["heading"],"hits":r["dependencies"]["Q5"]} for r in rows if "Q5" in r["dependencies"]],
 "q74_direct":[{"heading":r["heading"],"hits":r["dependencies"]["Q7.4"]} for r in rows if "Q7.4" in r["dependencies"]],
 "q75_direct":[{"heading":r["heading"],"hits":r["dependencies"]["Q7.5"]} for r in rows if "Q7.5" in r["dependencies"]],
 "q76_direct":[{"heading":r["heading"],"hits":r["dependencies"]["Q7.6"]} for r in rows if "Q7.6" in r["dependencies"]]}
OUT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
print(json.dumps({"scopes":len(rows),"q5":len(report["q5_direct"]),"q74":len(report["q74_direct"]),
                  "q75":len(report["q75_direct"]),"q76":len(report["q76_direct"])},ensure_ascii=False))
