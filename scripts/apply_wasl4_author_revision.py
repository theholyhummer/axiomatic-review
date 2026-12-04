#!/usr/bin/env python3
"""Apply the single author-authorized change of thesis, preserving source and anchors."""
from pathlib import Path
from copy import deepcopy, copy
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import hashlib, json, os, re
from apply_verified_edits import source_paragraphs, apply_edits

ROOT = Path(__file__).resolve().parents[1]
source = ROOT / "source/r2.docx"
reviewed = ROOT / "edits/r2-reviewed.docx"
ledger_path = ROOT / "edits/approved.json"
digest = "326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
assert hashlib.sha256(source.read_bytes()).hexdigest() == digest
ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
changes = {int(k):v for k,v in json.loads((ROOT/"review/wasl4-author-revision-text.json").read_text()).items()}
rows = {j["index"]:j for s in (ROOT/"data/paragraphs.jsonl").read_text(encoding="utf-8").splitlines() if s for j in [json.loads(s)] if j.get("part")=="word/document.xml"}
w = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
w14 = "{http://schemas.microsoft.com/office/word/2010/wordml}"
m = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"
document = "word/document.xml"
with ZipFile(source) as z:
    raw=z.read(document)
with ZipFile(reviewed) as z:
    old=z.read(document)
assert apply_edits(raw,ledger)==old, "Existing review differs from ledger"
rawroot=ET.fromstring(raw)
oldroot=ET.fromstring(old)
def paras(root):
    return {p.attrib[w14+"paraId"]:p for p in root.iter(w+"p") if w14+"paraId" in p.attrib}
rawparas,oldparas=paras(rawroot),paras(oldroot)
def xmltext(p):
    return "".join(t.text or "" for t in p.iter(w+"t"))
def decode(data):
    return ET.fromstring(b"<t>"+data+b"</t>").text or ""
ids={rows[i]["para_id"] for i in changes}|{"169C4009"}
assert len(ids)==len(changes)+1
anchors=source_paragraphs(raw,ids)
assert anchors.keys()==ids
entries={x["para_id"]:deepcopy(x) for x in ledger}
assert len(entries)==len(ledger)
expected={}
for i,new in [*changes.items(),(24099,changes[9292])]:
    pid=rows[i]["para_id"]
    a=anchors[pid]
    assert a.ordinal==i
    assert not list(rawparas[pid].iter(m+"oMath")),pid
    values=[decode(raw[s:e]) for s,e in a.runs]
    nonempty=[j for j,x in enumerate(values) if x]
    assert nonempty
    desired=values.copy()
    if i==24099:
        # Keep the existing PAGEREF field and page display, changing only
        # the cached heading text in the internal table of contents.
        last=nonempty[-1]
        assert values[last].strip()=="381",values[last]
        assert list(rawparas[pid].iter(w+"fldChar"))
        for j in nonempty[:-1]: desired[j]=""
        desired[nonempty[0]]=new
    else:
        assert not list(rawparas[pid].iter(w+"fldChar")),pid
        for j in nonempty: desired[j]=""
        desired[nonempty[0]]=new
    runs=[{"run":j+1,"old":v,"new":desired[j]} for j,v in enumerate(values) if v and v!=desired[j]]
    assert runs,pid
    e=entries.get(pid,{})
    assert not e.get("remove_paragraph_sha256") and not e.get("insert_after"),pid
    e.update({"locator":f"document:{i:05d}","para_id":pid,"status":"approved","kind":"proof_revision","runs":runs,
      "evidence":[f"document:{i:05d}","review/wasl4-author-revision.md"],
      "inference_effect":"استثناء المؤلف الصريح في الوصل ٤ وحده وتحرير تكراره في الوصل ١٠",
      "dependent_review":"review/wasl4-author-revision.md"})
    entries[pid]=e
    expected[pid]="".join(desired)
newledger=list(entries.values())
newraw=apply_edits(raw,newledger)
newroot=ET.fromstring(newraw)
newparas=paras(newroot)
assert list(oldparas)==list(newparas),"Paragraph order/identities changed"
assert [ET.tostring(p) for p in oldroot.iter(m+"oMath")]==[ET.tostring(p) for p in newroot.iter(m+"oMath")],"Math changed"
changed={pid for pid in oldparas if ET.tostring(oldparas[pid])!=ET.tostring(newparas[pid])}
assert changed==ids, sorted(changed^ids)
for pid,value in expected.items(): assert xmltext(newparas[pid])==value,pid
assert [ET.tostring(p) for p in oldparas["169C4009"].iter(w+"fldChar")]==[ET.tostring(p) for p in newparas["169C4009"].iter(w+"fldChar")]
temp=reviewed.with_suffix(".tmp")
with ZipFile(source) as a, ZipFile(temp,"w") as b:
    b.comment=a.comment
    for member in a.infolist(): b.writestr(copy(member),newraw if member.filename==document else a.read(member))
with ZipFile(reviewed) as a, ZipFile(temp) as b:
    assert b.testzip() is None
    assert a.namelist()==b.namelist()
    assert all(a.read(n)==b.read(n) for n in a.namelist() if n!=document)
ledger_path.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
os.replace(temp,reviewed)
assert hashlib.sha256(source.read_bytes()).hexdigest()==digest
print("Verified changed paragraphs:",len(changed))
print("Retained paragraphs:",len(newparas),"preserved math objects:",sum(1 for _ in newroot.iter(m+"oMath")))
for i in [*changes,24099]: print(f"document:{i:05d}",rows[i]["para_id"])
