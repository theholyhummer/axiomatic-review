#!/usr/bin/env python3
"""Apply the author-requested page-201 Arabic/Latin parenthesis repair."""
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from copy import copy, deepcopy
from xml.sax.saxutils import unescape
import hashlib, json, os, re

from apply_verified_edits import apply_edits, source_paragraphs
from normalize_arabic_parentheses import patch as patch_parentheses, inspect, balance

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx"
REVIEWED=ROOT/"edits/r2-reviewed.docx"
LEDGER=ROOT/"edits/approved.json"
CANDIDATES=ROOT/"review/page201-parentheses-repair.json"
REPORT=ROOT/"review/page201-parentheses-verification.json"
DIGEST="326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
DOC="word/document.xml"
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"

assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
ledger=json.loads(LEDGER.read_text(encoding="utf-8"))
changes=json.loads(CANDIDATES.read_text(encoding="utf-8"))
assert len(changes)==3 and len({x["para_id"] for x in changes})==3
ids={x["para_id"] for x in changes}

with ZipFile(SOURCE) as z: raw=z.read(DOC)
with ZipFile(REVIEWED) as z: old=z.read(DOC)
anchors=source_paragraphs(raw,ids)
assert anchors.keys()==ids
rawroot=ET.fromstring(raw)
oldroot=ET.fromstring(old)
rawparas={p.attrib[W14+"paraId"]:p for p in rawroot.iter(W+"p") if W14+"paraId" in p.attrib}
oldparas={p.attrib[W14+"paraId"]:p for p in oldroot.iter(W+"p") if W14+"paraId" in p.attrib}
by_id={x["para_id"]:deepcopy(x) for x in ledger}

def xmltext(p): return "".join(t.text or "" for t in p.iter(W+"t"))
def decode(b): return ET.fromstring(b"<t>"+b+b"</t>").text or ""
def norm(s): return re.sub(r"\s+","",s)

replacements={}
before={}
for c in changes:
    pid=c["para_id"]
    a=anchors[pid]
    assert a.ordinal==c["index"] and c["locator"]==f"document:{a.ordinal:05d}"
    assert not list(rawparas[pid].iter(M+"oMath")) and not list(rawparas[pid].iter(W+"fldChar"))
    current=xmltext(oldparas[pid])
    assert norm(current) in {norm(c["old_text"]),norm(c["new_text"])},(pid,current)
    values=[decode(raw[s:e]) for s,e in a.runs]
    assert norm("".join(values))==norm(c["source_text"]),(pid,values)
    existing=deepcopy(by_id.get(pid,{}))
    assert not existing.get("remove_paragraph_sha256") and not existing.get("insert_after"),pid
    nonempty=[i for i,x in enumerate(values) if x]
    first=nonempty[0]
    new=c["new_text"]
    existing.update({
      "locator":c["locator"],"para_id":pid,"status":"approved","kind":"editorial",
      "runs":[{"run":i+1,"old":x,"new":new if i==first else ""} for i,x in enumerate(values)
              if x and x!=(new if i==first else "")],
      "evidence":list(dict.fromkeys([*(existing.get("evidence") or []),c["locator"],
                                     "review/page201-parentheses-repair.md"])),
      "inference_effect":"إصلاح ترتيب الأقواس واتجاهها دون تغيير مادة الدعوى",
      "dependent_review":"review/page201-parentheses-repair.md",
      "formatting_policy":"regular-proof-prose-v1"
    })
    replacements[pid]=existing
    before[pid]=current

newledger=[replacements.pop(x["para_id"],x) for x in ledger]+list(replacements.values())
generated=apply_edits(raw,newledger)
genroot=ET.fromstring(generated)
genparas={p.attrib[W14+"paraId"]:p for p in genroot.iter(W+"p") if W14+"paraId" in p.attrib}
for c in changes:
    assert xmltext(genparas[c["para_id"]])==c["new_text"],c["para_id"]

current_anchors=source_paragraphs(old,ids)
generated_anchors=source_paragraphs(generated,ids)
parts=[];end=0
for pid,a in sorted(current_anchors.items(),key=lambda kv:kv[1].start):
    g=generated_anchors[pid]
    parts.extend((old[end:a.start],generated[g.start:g.stop]))
    end=a.stop
newraw=b"".join([*parts,old[end:]])

temp=REVIEWED.with_suffix(".page201.tmp")
with ZipFile(REVIEWED) as src,ZipFile(temp,"w") as out:
    out.comment=src.comment
    for member in src.infolist():
        out.writestr(copy(member),newraw if member.filename==DOC else src.read(member))
with ZipFile(REVIEWED) as src,ZipFile(temp) as out:
    assert out.testzip() is None and src.namelist()==out.namelist()
    assert all(src.read(n)==out.read(n) for n in src.namelist() if n!=DOC)

rtl_report=ROOT/"review/page201-parentheses-rtl-audit.json"
patch_parentheses(temp,rtl_report)

with ZipFile(temp) as z:
    final=z.read(DOC)
finalroot=ET.fromstring(final)
finalparas={p.attrib[W14+"paraId"]:p for p in finalroot.iter(W+"p") if W14+"paraId" in p.attrib}
verified=[]
for c in changes:
    pid=c["para_id"]
    txt=xmltext(finalparas[pid])
    assert txt==c["new_text"],(pid,txt)
    assert balance(txt),(pid,txt)
    inspected=[p for p in inspect(final) if p["id"]==pid]
    assert len(inspected)==1 and balance(inspected[0]["text"])
    verified.append({"locator":c["locator"],"para_id":pid,"before":before[pid],"after":txt,
                     "balanced":True})

LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
os.replace(temp,REVIEWED)
REPORT.write_text(json.dumps({"count":len(verified),"items":verified},ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
print("Page 201 parentheses repaired:",len(verified))
for x in verified: print(x["locator"],x["before"],"=>",x["after"])
