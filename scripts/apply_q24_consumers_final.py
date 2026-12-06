#!/usr/bin/env python3
"""Apply the final logically exact Q24 consumer revision to the preserved manuscript."""
from copy import deepcopy, copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import hashlib
import json
import os
import re

from apply_verified_edits import source_paragraphs, apply_edits

ROOT = Path(__file__).resolve().parents[1]
source = ROOT / "source/r2.docx"
reviewed = ROOT / "edits/r2-reviewed.docx"
ledger_path = ROOT / "edits/approved.json"
candidate_path = ROOT / "review/q24-consumers-final-candidates.json"
digest = "326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
assert hashlib.sha256(source.read_bytes()).hexdigest() == digest

original_ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
candidates = json.loads(candidate_path.read_text(encoding="utf-8"))
ids = {p["para_id"] for p in candidates}
assert len(ids) == len(candidates)

document = "word/document.xml"
w = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
w14 = "{http://schemas.microsoft.com/office/word/2010/wordml}"
m = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"

with ZipFile(source) as z:
    raw = z.read(document)
with ZipFile(reviewed) as z:
    old = z.read(document)
# The reviewed package contains verified native insertions that are intentionally
# outside the legacy approved-ledger reconstruction.  Validate source anchors,
# then patch only the selected paragraphs in the current reviewed XML.
anchors = source_paragraphs(raw, ids)
assert anchors.keys() == ids
oldroot = ET.fromstring(old)
rawroot = ET.fromstring(raw)
oldparas = {p.attrib[w14+"paraId"]: p for p in oldroot.iter(w+"p") if w14+"paraId" in p.attrib}
rawparas = {p.attrib[w14+"paraId"]: p for p in rawroot.iter(w+"p") if w14+"paraId" in p.attrib}
by_id = {p["para_id"]: deepcopy(p) for p in original_ledger}
assert len(by_id) == len(original_ledger)

def normalized(text):
    return re.sub(r"\s+", "", text)

def xmltext(paragraph):
    return "".join(t.text or "" for t in paragraph.iter(w+"t"))

def decode(data):
    return ET.fromstring(b"<t>"+data+b"</t>").text or ""

replacements = {}
for c in candidates:
    pid = c["para_id"]
    para = anchors[pid]
    assert c["locator"] == f"document:{para.ordinal:05d}"
    assert not list(rawparas[pid].iter(m+"oMath")), pid
    assert not list(rawparas[pid].iter(w+"fldChar")), pid
    values = [decode(raw[start:stop]) for start, stop in para.runs]
    assert normalized("".join(values)) == normalized(c["source_text"]), (pid, "source mismatch")
    existing = by_id.get(pid)
    if existing:
        assert "remove_paragraph_sha256" not in existing, pid
    nonempty = [i for i,x in enumerate(values) if x]
    assert nonempty, pid
    first = nonempty[0]
    assert normalized(xmltext(oldparas[pid])) == normalized(c["prior_review_text"]), (
        pid, "prior review mismatch", xmltext(oldparas[pid]), c["prior_review_text"])
    new = c["new_text"]
    runs = [{"run":i+1,"old":x,"new":new if i==first else ""}
            for i,x in enumerate(values) if x and x != (new if i==first else "")]
    assert runs, pid
    entry = deepcopy(existing) if existing else {}
    entry.update({
        "locator": c["locator"],
        "para_id": pid,
        "status": "approved",
        "kind": "proof_revision",
        "runs": runs,
        "evidence": list(dict.fromkeys([
            *(entry.get("evidence") or []),
            c["locator"],
            "formal/BookProofs.lean#WaslFasl.ChapterOneEarlyPropositions.Q24 consumerFinal.exact_same_subject_representation_gives_both_poles",
            "formal/BookProofs.lean#WaslFasl.ChapterOneEarlyPropositions.Q24 consumerFinal.omission_alone_does_not_give_absence_witness",
            "formal/BookProofs.lean#WaslFasl.RealizationWitnessReconstruction.represented_subject_has_absence_witness",
            "formal/BookProofs.lean#WaslFasl.BookRecoveryAudit.q9_denied_necessity_has_witness",
            "review/nine-twenty-three-division.md",
        ])),
        "inference_effect": "تصحيح ق٩ بتعيين مجال الموارد المعتبرة لعين الموضوع وربط شاهد السلب بتمثيل تام لنفس المجال مع رد كفاية الحذف المفهومي",
        "dependent_review": "review/q24-consumers-final-resolution.md",
    })
    replacements[pid] = entry

newledger = [replacements.pop(x["para_id"], x) for x in original_ledger] + list(replacements.values())

# Patch only the text runs of the four target paragraphs in the CURRENT reviewed
# document.  This preserves native explanatory sections and every other package
# mutation already verified on main.
current = source_paragraphs(old, ids)
assert current.keys() == ids
changes = []
for c in candidates:
    pid = c["para_id"]
    para = current[pid]
    values = [decode(old[a:b]) for a,b in para.runs]
    assert normalized("".join(values)) == normalized(c["prior_review_text"]), (
        pid, "current review mismatch", "".join(values), c["prior_review_text"])
    nonempty = [i for i,x in enumerate(values) if x]
    assert nonempty, pid
    first = nonempty[0]
    for i,(a,b) in enumerate(para.runs):
        target = c["new_text"] if i == first else ""
        if values[i] != target:
            from xml.sax.saxutils import escape
            changes.append((a,b,escape(target).encode("utf-8")))

pieces=[]
cursor=0
for a,b,repl in sorted(changes):
    assert a >= cursor
    pieces.extend((old[cursor:a],repl))
    cursor=b
newraw=b"".join([*pieces,old[cursor:]])
newroot=ET.fromstring(newraw)

def paragraphs(root):
    return [(p.attrib[w14+"paraId"], ET.tostring(p, encoding="utf-8"))
            for p in root.iter(w+"p") if w14+"paraId" in p.attrib]

pa,pb=paragraphs(oldroot),paragraphs(newroot)
assert [i for i,_ in pa] == [i for i,_ in pb], "Paragraph identity/order changed"
changed={i for (i,x),(j,y) in zip(pa,pb) if x != y}
assert changed == ids, f"Unexpected paragraph differences {sorted(changed ^ ids)}"
assert [ET.tostring(p) for p in oldroot.iter(m+"oMath")] == [
    ET.tostring(p) for p in newroot.iter(m+"oMath")], "Math changed"
newparas={p.attrib[w14+"paraId"]:p for p in newroot.iter(w+"p") if w14+"paraId" in p.attrib}
for c in candidates:
    assert xmltext(newparas[c["para_id"]]) == c["new_text"], c["locator"]

temp = reviewed.with_suffix(".tmp")
with ZipFile(reviewed) as a, ZipFile(temp, "w") as b:
    b.comment = a.comment
    for member in a.infolist():
        b.writestr(copy(member), newraw if member.filename == document else a.read(member))
with ZipFile(reviewed) as a, ZipFile(temp) as b:
    assert b.testzip() is None
    assert a.namelist() == b.namelist()
    assert all(a.read(n) == b.read(n) for n in a.namelist() if n != document)

ledger_path.write_text(json.dumps(newledger, ensure_ascii=False, indent=2)+"\n", encoding="utf-8")
os.replace(temp, reviewed)
assert hashlib.sha256(source.read_bytes()).hexdigest() == digest
print("Verified changed paragraphs:", len(changed))
print("Retained paragraphs:", len(pb), "preserved math objects:", sum(1 for _ in newroot.iter(m+"oMath")))
for c in candidates:
    print(c["locator"], c["para_id"])
