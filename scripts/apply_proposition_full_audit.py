#!/usr/bin/env python3
"""Apply proposition-wide dependency repairs to the current reviewed manuscript."""
from copy import deepcopy, copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
import hashlib, json, os, re

from apply_verified_edits import source_paragraphs

ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/"source/r2.docx"
REVIEWED=ROOT/"edits/r2-reviewed.docx"
LEDGER=ROOT/"edits/approved.json"
CANDIDATES=ROOT/"review/proposition-full-audit-candidates.json"
DIGEST="326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02"
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST

document="word/document.xml"
w="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
w14="{http://schemas.microsoft.com/office/word/2010/wordml}"
m="{http://schemas.openxmlformats.org/officeDocument/2006/math}"

ledger=json.loads(LEDGER.read_text(encoding="utf-8"))
candidates=json.loads(CANDIDATES.read_text(encoding="utf-8"))
ids={c["para_id"] for c in candidates}
assert len(ids)==len(candidates)

with ZipFile(SOURCE) as z: raw=z.read(document)
with ZipFile(REVIEWED) as z: old=z.read(document)
source_loc=source_paragraphs(raw,ids)
current_loc=source_paragraphs(old,ids)
assert source_loc.keys()==ids==current_loc.keys()
rawroot=ET.fromstring(raw); oldroot=ET.fromstring(old)
rawparas={p.attrib[w14+"paraId"]:p for p in rawroot.iter(w+"p") if w14+"paraId" in p.attrib}
oldparas={p.attrib[w14+"paraId"]:p for p in oldroot.iter(w+"p") if w14+"paraId" in p.attrib}
by_id={x["para_id"]:deepcopy(x) for x in ledger}
assert len(by_id)==len(ledger)

def norm(t): return re.sub(r"\s+","",t)
def xmltext(p): return "".join(t.text or "" for t in p.iter(w+"t"))
def decode(data): return ET.fromstring(b"<t>"+data+b"</t>").text or ""

replacements={}
changes=[]
expected_changed=set()
for c in candidates:
    pid=c["para_id"]
    src=source_loc[pid]
    cur=current_loc[pid]
    assert c["locator"]==f"document:{src.ordinal:05d}",pid
    assert not list(rawparas[pid].iter(m+"oMath")),pid
    assert not list(rawparas[pid].iter(w+"fldChar")),pid
    source_values=[decode(raw[a:b]) for a,b in src.runs]
    current_values=[decode(old[a:b]) for a,b in cur.runs]
    assert norm("".join(source_values))==norm(c["source_text"]),(pid,"source mismatch")
    current_text="".join(current_values)
    new=c["new_text"]
    current_is_prior=norm(current_text)==norm(c["prior_review_text"])
    current_is_new=norm(current_text)==norm(new)
    existing=by_id.get(pid)
    approved_target="".join(r.get("new","") for r in (existing or {}).get("runs",[]))
    current_is_approved=bool(existing and existing.get("status")=="approved" and
      approved_target and norm(current_text)==norm(approved_target))
    assert current_is_prior or current_is_new or current_is_approved,(
      pid,"current review mismatch",current_text,c["prior_review_text"],new,approved_target)
    nonempty=[i for i,x in enumerate(source_values) if x]
    assert nonempty,pid
    first=nonempty[0]
    if current_is_prior:
        expected_changed.add(pid)
        for i,(a,b) in enumerate(cur.runs):
            target=new if i==first else ""
            if current_values[i]!=target:
                changes.append((a,b,escape(target).encode("utf-8")))
    if existing: assert "remove_paragraph_sha256" not in existing,pid
    if current_is_approved and not current_is_new:
        replacements[pid]=deepcopy(existing)
        continue
    runs=[{"run":i+1,"old":x,"new":new if i==first else ""}
          for i,x in enumerate(source_values) if x and x!=(new if i==first else "")]
    assert runs,pid
    entry=deepcopy(existing) if existing else {}
    entry.update({
      "locator":c["locator"],"para_id":pid,"status":"approved","kind":"proof_revision",
      "runs":runs,
      "evidence":list(dict.fromkeys([
        *(entry.get("evidence") or []),c["locator"],
        "formal/BookProofs.lean#WaslFasl.PropositionAudit.RegressRepair.strict_order_allows_groundless_regress",
        "formal/BookProofs.lean#WaslFasl.PropositionAudit.RegressRepair.finite_mediation_preserves_cycle_obstruction",
        "formal/BookProofs.lean#WaslFasl.PropositionAudit.RegressRepair.no_basis_no_generated_evidence",
        "formal/BookProofs.lean#WaslFasl.PropositionAudit.RegressRepair.first_external_ground_refutes_intrinsic",
        "formal/BookProofs.lean#WaslFasl.PropositionAudit.RegressRepair.necessity_divides_by_external_ground",
        "review/proposition-full-audit.md"
      ])),
      "inference_effect":"تصحيح تبعيات القضايا بعد ق٥ وق٦ وفصل الدور الصارم من التسلسل المطلق والشهادة المنجزة من الاحالة غير المنجزة",
      "dependent_review":"review/proposition-full-audit.md"
    })
    replacements[pid]=entry

newledger=[replacements.pop(x["para_id"],x) for x in ledger]+list(replacements.values())

pieces=[]; cursor=0
for a,b,repl in sorted(changes):
    assert a>=cursor
    pieces.extend((old[cursor:a],repl));cursor=b
newraw=b"".join([*pieces,old[cursor:]])
newroot=ET.fromstring(newraw)

def paragraphs(root):
    return [(p.attrib[w14+"paraId"],ET.tostring(p,encoding="utf-8"))
            for p in root.iter(w+"p") if w14+"paraId" in p.attrib]
pa,pb=paragraphs(oldroot),paragraphs(newroot)
assert [x for x,_ in pa]==[x for x,_ in pb],"paragraph identity/order changed"
changed={x for (x,a),(y,b) in zip(pa,pb) if a!=b}
assert changed==expected_changed,("unexpected paragraph changes",sorted(changed^expected_changed))
assert [ET.tostring(x) for x in oldroot.iter(m+"oMath")]==[ET.tostring(x) for x in newroot.iter(m+"oMath")],"math changed"
newparas={p.attrib[w14+"paraId"]:p for p in newroot.iter(w+"p") if w14+"paraId" in p.attrib}
for c in candidates:
    pid=c["para_id"]
    current=xmltext(newparas[pid])
    entry=by_id.get(pid) or {}
    approved_target="".join(r.get("new","") for r in entry.get("runs",[]))
    assert norm(current)==norm(c["new_text"]) or (
      entry.get("status")=="approved" and approved_target and norm(current)==norm(approved_target)
    ),c["locator"]

tmp=REVIEWED.with_suffix(".proposition-full-audit.tmp")
with ZipFile(REVIEWED) as a,ZipFile(tmp,"w") as b:
    b.comment=a.comment
    for member in a.infolist():
        b.writestr(copy(member),newraw if member.filename==document else a.read(member))
with ZipFile(REVIEWED) as a,ZipFile(tmp) as b:
    assert b.testzip() is None
    assert a.namelist()==b.namelist()
    assert all(a.read(n)==b.read(n) for n in a.namelist() if n!=document)
LEDGER.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
os.replace(tmp,REVIEWED)
assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
print("Verified proposition-wide changed paragraphs:",len(changed))
print("Retained paragraphs:",len(pb),"preserved math objects:",sum(1 for _ in newroot.iter(m+"oMath")))
for c in candidates: print(c["locator"],c["para_id"])
