#!/usr/bin/env python3
"""Apply anchored direct-source and spelling corrections to the photographed passage."""
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from copy import copy, deepcopy
from xml.sax.saxutils import unescape
import hashlib, json, os, re
from apply_verified_edits import apply_edits, source_paragraphs

root = Path(__file__).resolve().parents[1]
source = root / "source/r2.docx"
reviewed = root / "edits/r2-reviewed.docx"
ledger_path = root / "edits/approved.json"
report = root / "review/direct-citation-repair-candidates.json"
digest = "326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
assert hashlib.sha256(source.read_bytes()).hexdigest() == digest
ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
changes = json.loads(report.read_text(encoding="utf-8"))
ids = {c["para_id"] for c in changes}
assert len(ids) == len(changes)
removed = {c["para_id"] for c in changes if c.get("remove")}
assert not removed and len(changes) == 19
document = "word/document.xml"
w = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
w14 = "{http://schemas.microsoft.com/office/word/2010/wordml}"
m = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"
with ZipFile(source) as z:
    raw = z.read(document)
with ZipFile(reviewed) as z:
    old = z.read(document)
baseline=apply_edits(raw,ledger)
print("Previous reviewed XML equals full ledger regeneration:",baseline==old)
base_root=ET.fromstring(baseline)
base_paras={p.attrib[w14+"paraId"]:p for p in base_root.iter(w+"p") if w14+"paraId" in p.attrib}
anchors = source_paragraphs(raw, ids)
assert anchors.keys() == ids
oldroot = ET.fromstring(old)
rawroot = ET.fromstring(raw)
oldparas = {p.attrib[w14+"paraId"]:p for p in oldroot.iter(w+"p") if w14+"paraId" in p.attrib}
rawparas = {p.attrib[w14+"paraId"]:p for p in rawroot.iter(w+"p") if w14+"paraId" in p.attrib}
by_id = {p["para_id"]:deepcopy(p) for p in ledger}
assert len(by_id)==len(ledger)
def norm(s):
    return re.sub(r"\s+", "", s)
def xmltext(p):
    return "".join(t.text or "" for t in p.iter(w+"t"))
def decode(b):
    return ET.fromstring(b"<t>"+b+b"</t>").text or ""
replacements = {}
for c in changes:
    pid = c["para_id"]
    anchor = anchors[pid]
    assert anchor.ordinal == c["index"]
    assert pid in oldparas and pid in base_paras
    assert norm(xmltext(oldparas[pid])) in (norm(c["old_text"]), norm(c["new_text"])), (pid,"unexpected current text")
    assert norm(xmltext(oldparas[pid])) == norm(xmltext(base_paras[pid])), (pid,"target changed outside ledger")
    assert not list(oldparas[pid].iter(m+"oMath")) and not list(oldparas[pid].iter(w+"fldChar")),pid
    assert not list(rawparas[pid].iter(m+"oMath")), pid
    assert not list(rawparas[pid].iter(w+"fldChar")), pid
    values = [decode(raw[s:e]) for s,e in anchor.runs]
    assert norm("".join(values)) == norm(c["source_text"]), (pid,"source text")
    existing = by_id.get(pid,{})
    assert not existing.get("remove_paragraph_sha256") and not existing.get("insert_after"), pid
    entry = deepcopy(existing)
    entry.update(locator=f'document:{anchor.ordinal:05d}',para_id=pid,status="approved",
        kind="proof_revision",evidence=list(dict.fromkeys([*(entry.get("evidence") or []),
        f'document:{anchor.ordinal:05d}',"review/direct-citation-repair.md"])),
        inference_effect="ضبط الإملاء والترقيم ووضع مستند كل انتقال في موضعه مع حفظ البرهان",
        dependent_review="review/direct-citation-repair.md")
    if c.get("remove"):
        entry["runs"] = []
        entry["remove_paragraph_sha256"] = hashlib.sha256(raw[anchor.start:anchor.stop]).hexdigest()
        entry.pop("formatting_policy",None)
    else:
        nonempty = [i for i,x in enumerate(values) if x]
        assert nonempty, pid
        first = nonempty[0]
        new = c["new_text"]
        entry["runs"] = [{"run":i+1,"old":x,"new":new if i==first else ""}
            for i,x in enumerate(values) if x and x != (new if i==first else "")]
        assert entry["runs"], pid
        entry["formatting_policy"] = "regular-proof-prose-v1"
    replacements[pid]=entry
newledger=[replacements.pop(x["para_id"],x) for x in ledger]+list(replacements.values())
generated=apply_edits(raw,newledger)
current_anchors=source_paragraphs(old,ids)
updated_anchors=source_paragraphs(generated,ids-removed)
assert current_anchors.keys()==ids and updated_anchors.keys()==ids-removed
patches=[]
for pid,anchor in current_anchors.items():
    if pid in removed:
        replacement=b""
    else:
        updated=updated_anchors[pid]
        replacement=generated[updated.start:updated.stop]
    patches.append((anchor.start,anchor.stop,replacement))
parts=[]
end=0
for start,stop,replacement in sorted(patches):
    assert start>=end
    parts.extend((old[end:start],replacement))
    end=stop
newraw=b"".join([*parts,old[end:]])
newroot=ET.fromstring(newraw)
newparas={p.attrib[w14+"paraId"]:p for p in newroot.iter(w+"p") if w14+"paraId" in p.attrib}
assert list(newparas)==[pid for pid in oldparas if pid not in removed]
for c in changes:
    pid=c["para_id"]
    if c.get("remove"):
        assert pid not in newparas
    else:
        assert xmltext(newparas[pid])==c["new_text"],pid
for pid,p in oldparas.items():
    if pid not in ids:
        assert xmltext(p)==xmltext(newparas[pid]),pid
assert [ET.tostring(x) for x in oldroot.iter(m+"oMath")]==[ET.tostring(x) for x in newroot.iter(m+"oMath")]
# Preserve original theses and the already verified Proposition Zero.
for pid in ("04212317", "4E8E1A05", "3C892189", "500A1682"):
    assert xmltext(oldparas[pid])==xmltext(newparas[pid]),pid
for c in changes:
    oldtext=c["old_text"]
    newtext=c["new_text"]
    a=re.match(r"^\s*(\d+)\s",oldtext)
    if a:
        assert re.match(r"^\s*(\d+)\s",newtext).group(1)==a.group(1),c["index"]
temp=reviewed.with_suffix(".rebuild.tmp")
with ZipFile(reviewed) as a,ZipFile(temp,"w") as b:
    b.comment=a.comment
    for member in a.infolist():
        b.writestr(copy(member),newraw if member.filename==document else a.read(member))
with ZipFile(reviewed) as a,ZipFile(temp) as b:
    assert b.testzip() is None
    assert a.namelist()==b.namelist()
    assert all(a.read(n)==b.read(n) for n in a.namelist() if n!=document)
from normalize_arabic_parentheses import patch as patch_parentheses
patch_parentheses(temp, root / "review/direct-citation-rtl-audit.json")
ledger_path.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
os.replace(temp,reviewed)
assert hashlib.sha256(source.read_bytes()).hexdigest()==digest
print("Removed paragraphs:",len(removed))
print("Revised paragraphs:",len(changes)-len(removed))
print("Retained paragraph anchors:",len(newparas))
print("Original manuscript, central claims, mathematics, all non-target XML bytes before RTL pass and other package parts preserved.")

