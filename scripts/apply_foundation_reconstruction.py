#!/usr/bin/env python3
"""Apply the precisely anchored foundation review to the preserved manuscript."""
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
from xml.sax.saxutils import unescape
import hashlib
import json
import os
import re
import sys

from apply_verified_edits import source_paragraphs, apply_edits

ROOT = Path(__file__).resolve().parents[1]
source = ROOT / "source/r2.docx"
reviewed = ROOT / "edits/r2-reviewed.docx"
ledger_path = ROOT / "edits/approved.json"
candidate_path = ROOT / "review/foundation-reconstruction-candidates.json"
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
assert apply_edits(raw, original_ledger) == old, "Existing manuscript is not a reproduction of its ledger"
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
def section_evidence(locator):
    num = int(locator.split(":")[1])
    if num < 700:
        return ["formal/BookProofs.lean#WaslFasl.PriorMinusOne.RuleDependencyAudit.no_two_way_dependency_in_ranked_presentation",
                "formal/BookProofs.lean#WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop.propositional_soundness",
                "formal/BookProofs.lean#WaslFasl.PriorMinusOne.Completion.q5_transform_without_foundational_judgment"]
    root = "formal/BookProofs.lean#WaslFasl.FoundationalReconstruction."
    if num < 3000 or 4300 <= num < 4400:
        return [root+"arbitrary_premise_closed_entailment_has_origin", root+"origin_free_network_cannot_force_right"]
    if num < 4100:
        return [root+"transmitted_content_does_not_identify_its_acts", root+"no_ready_act_before_its_occurrence"]
    if num < 4887:
        return [root+"total_withdrawal_refutes_dependence", root+"insufficient_act_can_remain_a_necessary_condition", root+"report_invariance_can_coexist_with_collective_dependence"]
    if num < 5091:
        return [root+"actual_inherence_excludes_bearerless_accident", root+"distinct_intensions_can_apply_to_same_ungrounded_subject"]
    if num < 6300:
        return [root+"refutation_of_negation_with_explicit_split"]
    if num < 6400:
        return [root+"actual_asymmetric_condition_refutes_reverse",root+"empty_application_satisfies_definition"]
    return [root+"contingent_exercise_refutes_unconditional_sufficiency",root+"invariant_source_with_contingent_joint_effect"]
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
    new = c["new_text"]
    runs = [{"run":i+1,"old":x,"new":new if i==first else ""} for i,x in enumerate(values)
            if x and x != (new if i==first else "")]
    assert runs, pid
    entry = deepcopy(existing) if existing else {}
    entry.update({
        "locator":c["locator"], "para_id":pid, "status":"approved", "kind":"proof_revision",
        "runs":runs,
        "evidence":list(dict.fromkeys([*(entry.get("evidence") or []),c["locator"],*section_evidence(c["locator"])])),
        "inference_effect":"تحرير الانتقال في عين جهته مع حفظ المطلوب الأصلي، بحسب التحقيق وصورنته؛ لا يثبت هذا التحرير وحده عموم المطالب المفتوحة",
        "dependent_review":"review/foundational-reconstruction-q75.md"
    })
    replacements[pid] = entry
newledger = [replacements.pop(x["para_id"], x) for x in original_ledger] + list(replacements.values())
newraw = apply_edits(raw, newledger)
newroot = ET.fromstring(newraw)
def paragraphs(root):
    return [(p.attrib[w14+"paraId"], ET.tostring(p, encoding="utf-8")) for p in root.iter(w+"p") if w14+"paraId" in p.attrib]
pa,pb=paragraphs(oldroot),paragraphs(newroot)
assert [i for i,_ in pa] == [i for i,_ in pb], "Paragraph identity/order changed"
changed = {i for (i,x),(j,y) in zip(pa,pb) if x!=y}
assert changed == ids, f"Unexpected paragraph differences {sorted(changed ^ ids)}"
assert [ET.tostring(p) for p in oldroot.iter(m+"oMath")] == [ET.tostring(p) for p in newroot.iter(m+"oMath")], "Math changed"
newparas={p.attrib[w14+"paraId"]:p for p in newroot.iter(w+"p") if w14+"paraId" in p.attrib}
for c in candidates:
    assert xmltext(newparas[c["para_id"]]) == c["new_text"], c["locator"]
    assert xmltext(oldparas[c["para_id"]]) != c["new_text"], c["locator"]
temp = reviewed.with_suffix(".tmp")
with ZipFile(source) as a, ZipFile(temp,"w") as b:
    b.comment=a.comment
    from copy import copy
    for member in a.infolist():
        b.writestr(copy(member), newraw if member.filename==document else a.read(member))
with ZipFile(reviewed) as a, ZipFile(temp) as b:
    assert b.testzip() is None
    assert a.namelist() == b.namelist()
    assert all(a.read(n)==b.read(n) for n in a.namelist() if n!=document)
ledger_path.write_text(json.dumps(newledger,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
os.replace(temp,reviewed)
assert hashlib.sha256(source.read_bytes()).hexdigest()==digest
print("Verified changed paragraphs:",len(changed))
print("Retained paragraphs:",len(pb),"preserved math objects:",sum(1 for _ in newroot.iter(m+"oMath")))
for c in candidates:
    print(c["locator"],c["para_id"])
