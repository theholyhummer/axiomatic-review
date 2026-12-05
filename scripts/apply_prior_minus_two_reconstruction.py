#!/usr/bin/env python3
"""Update the inserted preliminaries without rewriting unrelated Word XML."""
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from copy import copy, deepcopy
import hashlib, json, os
from apply_verified_edits import apply_edits, source_paragraphs
root=Path(__file__).resolve().parents[1]
source=root/"source/r2.docx"
word=root/"edits/r2-reviewed.docx"
ledgerpath=root/"edits/approved.json"
digest="326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
assert hashlib.sha256(source.read_bytes()).hexdigest()==digest
change=json.loads((root/"review/prior-minus-two-reconstruction-candidates.json").read_text())
oldledger=json.loads(ledgerpath.read_text())
ledger=deepcopy(oldledger)
entry=next(x for x in ledger if x["para_id"]==change["anchor"])
assert entry["insert_after"]==change["before"]
entry["insert_after"]=change["after"]
entry["evidence"]=list(dict.fromkeys(entry["evidence"]+["review/prior-minus-two-reconstruction.md"]))
entry["dependent_review"]="review/prior-minus-two-reconstruction.md"
entry["inference_effect"]="استقلال اشتقاق الامتناع عن المواد الموضوعية وبيان التكافؤ والحدسي واتجاه التبعية وضبط عنوان الوحدة"
doc="word/document.xml"
w="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
w14="{http://schemas.microsoft.com/office/word/2010/wordml}"
m="{http://schemas.openxmlformats.org/officeDocument/2006/math}"
def paragraphs(xml):
    return {p.attrib[w14+"paraId"]:p for p in ET.fromstring(xml).iter(w+"p") if w14+"paraId" in p.attrib}
def text(p):
    return "".join(t.text or "" for t in p.iter(w+"t"))
with ZipFile(source) as z:
    raw=z.read(doc)
with ZipFile(word) as z:
    old=z.read(doc)
    styles=ET.fromstring(z.read("word/styles.xml"))
    assert any(s.get(w+"styleId")=="Heading3" for s in styles.iter(w+"style"))
oldids=[x["para_id"] for x in change["before"]]
newids=[x["para_id"] for x in change["after"]]
prior=paragraphs(old)
for x in change["before"]:
    assert text(prior[x["para_id"]])==x["text"], x["para_id"]
gen=apply_edits(raw,ledger)
fresh=paragraphs(gen)
for x in change["after"]:
    assert text(fresh[x["para_id"]])==x["text"], x["para_id"]
assert change["before"][1]==change["after"][1], "Original thesis changed"
a=source_paragraphs(old,set(oldids))
n=source_paragraphs(gen,set(newids))
assert list(a)==oldids and list(n)==newids
for left,right in zip(oldids,oldids[1:]):
    assert not old[a[left].stop:a[right].start].strip()
for left,right in zip(newids,newids[1:]):
    assert not gen[n[left].stop:n[right].start].strip()
new=old[:a[oldids[0]].start]+gen[n[newids[0]].start:n[newids[-1]].stop]+old[a[oldids[-1]].stop:]
p=paragraphs(new)
expected=list(prior)
i=expected.index(oldids[0])
assert expected[i:i+len(oldids)]==oldids
expected[i:i+len(oldids)]=newids
assert list(p)==expected
assert p["77A20001"].find(w+"pPr/"+w+"pStyle").get(w+"val")=="Heading3"
for x in change["after"]:
    assert text(p[x["para_id"]])==x["text"]
for pid in prior:
    if pid not in oldids:
        assert ET.tostring(p[pid])==ET.tostring(prior[pid]),pid
assert [ET.tostring(x) for x in ET.fromstring(old).iter(m+"oMath")]==[ET.tostring(x) for x in ET.fromstring(new).iter(m+"oMath")]
tmp=word.with_suffix(".minus-two.tmp")
with ZipFile(word) as a,ZipFile(tmp,"w") as b:
    b.comment=a.comment
    for member in a.infolist():
        b.writestr(copy(member),new if member.filename==doc else a.read(member))
with ZipFile(word) as a,ZipFile(tmp) as b:
    assert b.testzip() is None and a.namelist()==b.namelist()
    assert all(a.read(n)==b.read(n) for n in a.namelist() if n!=doc)
ledgerpath.write_text(json.dumps(ledger,ensure_ascii=False,indent=2)+"\n")
os.replace(tmp,word)
assert hashlib.sha256(source.read_bytes()).hexdigest()==digest
print("Preserved original claim, changed inserted paragraphs:",len(oldids),"added:",len(newids)-len(oldids))
print("Heading3 verified; original source, other XML bytes and package parts preserved.")
