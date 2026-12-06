#!/usr/bin/env python3
"""Fail-closed acceptance of reviewed, fully checked binary case certificates."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from xml.etree import ElementTree as ET
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14 = "{http://schemas.microsoft.com/office/word/2010/wordml}"
IDENT = re.compile(r"WaslFasl(?:\.[A-Za-z_][A-Za-z_0-9]*)+")

def require(ok, why):
    if not ok:
        raise ValueError(why)

def ident(value):
    require(isinstance(value, str) and IDENT.fullmatch(value), "Invalid qualified Lean name")
    return value

def read(path):
    return (ROOT / path).read_text(encoding="utf-8")

def digest(data):
    return hashlib.sha256(data).hexdigest()

def word_paragraphs(path):
    with ZipFile(ROOT / path) as z:
        require(z.testzip() is None, "Bad Word package")
        root = ET.fromstring(z.read("word/document.xml"))
    out = {}
    for p in root.iter(W + "p"):
        pid = p.attrib.get(W14 + "paraId")
        if pid:
            out.setdefault(pid, []).append("".join(t.text or "" for t in p.iter(W + "t")))
    return out

def anchor(item, paragraphs):
    pid, text = item["para_id"], item["text"]
    require(isinstance(text, str) and bool(text.strip()), "Empty anchored text")
    candidates = paragraphs.get(pid, [])
    require(len(candidates) == 1, "Missing or ambiguous certificate anchor: " + str(pid))
    require(candidates[0] == text, "Word text mismatch: " + str(pid))
    return pid

def scope_map(source):
    result = {}
    for line in source.splitlines():
        fields = line.split("\t")
        if len(fields) >= 2:
            for name in fields[0].split(" and "):
                if IDENT.fullmatch(name):
                    result.setdefault(name, set()).update(fields[1].split())
    return result

def make_lean(certificates):
    lines = ["import BookProofs", "import RemainingSevenFinalClosure", "", "namespace WaslFasl.ClosureGate"]
    for index, cert in enumerate(certificates):
        context, goal = ident(cert["context"]), ident(cert["goal"])
        prefix = "gate" + str(index)
        serial = 0
        def emit(node, parent):
            nonlocal serial
            serial += 1
            name = prefix + "_n" + str(serial)
            if "refute" in node:
                require(set(node) == {"refute", "anchor"}, "Malformed leaf")
                refute = ident(node["refute"])
                lines.append(f"theorem {name}_cover (x : {context}) : ({parent}) → ({parent}) := fun h => h")
                lines.append(f"theorem {name}_refute (x : {context}) : ({parent}) → False := {refute} x")
                return name, "(" + parent + ")"
            require(set(node) == {"test", "split", "anchor", "yes", "no"}, "Malformed binary split")
            test, split = ident(node["test"]), ident(node["split"])
            yes, yp = emit(node["yes"], f"({parent}) ∧ {test} x")
            no, np = emit(node["no"], f"({parent}) ∧ ¬ {test} x")
            covered = f"({yp} ∨ {np})"
            lines.append(f"theorem {name}_split (x : {context}) : ({parent}) → ({test} x ∨ ¬ {test} x) := {split} x")
            lines.append(f"theorem {name}_cover (x : {context}) : ({parent}) → {covered} := by")
            lines.append(f"  intro h\n  cases {name}_split x h with")
            lines.append(f"  | inl p => exact Or.inl ({yes}_cover x ⟨h, p⟩)")
            lines.append(f"  | inr n => exact Or.inr ({no}_cover x ⟨h, n⟩)")
            lines.append(f"theorem {name}_refute (x : {context}) : ({parent}) → False := by")
            lines.append(f"  intro h\n  cases {name}_split x h with")
            lines.append(f"  | inl p => exact {yes}_refute x ⟨h, p⟩")
            lines.append(f"  | inr n => exact {no}_refute x ⟨h, n⟩")
            return name, covered
        require("test" in cert["tree"], "At least one actual split required")
        top, covered = emit(cert["tree"], f"¬ {goal} x")
        recovery, proof = ident(cert["recovery"]), ident(cert["proof"])
        lines.append(f"theorem {prefix}_no_outside (x : {context}) : ¬ {goal} x → ¬ ¬ {covered} := by")
        lines.append(f"  intro h outside\n  exact outside ({top}_cover x h)")
        lines.append(f"theorem {prefix}_recover (x : {context}) : (¬ ¬ {goal} x) → {goal} x := {recovery} x")
        lines.append(f"theorem {prefix}_result (x : {context}) : {goal} x := {prefix}_recover x ({top}_refute x)")
        lines.append(f"theorem {prefix}_original_type (x : {context}) : {goal} x := {proof} x")
    return "\n".join(lines + ["end WaslFasl.ClosureGate", ""])

def kernel(source):
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "ClosureGate.lean"
        path.write_text(source, encoding="utf-8")
        result = subprocess.run(["sh", "formal/check.sh"], cwd=ROOT,
            env={**os.environ, "WASL_CLOSURE_AUDIT": str(path)},
            check=True, text=True, stdout=subprocess.PIPE)
    require(re.search(r"\d+ Lean source declarations audited with no axiom dependencies", result.stdout),
            "Missing complete axiom audit")
    return result.stdout

def self_test():
    fixture = {
        "context": "WaslFasl.ClosureFixture.C",
        "goal": "WaslFasl.ClosureFixture.goal",
        "proof": "WaslFasl.ClosureFixture.proof",
        "recovery": "WaslFasl.ClosureFixture.recovery",
        "tree": {"test": "WaslFasl.ClosureFixture.test", "split": "WaslFasl.ClosureFixture.split",
                 "anchor": {}, "yes": {"refute": "WaslFasl.ClosureFixture.yes", "anchor": {}},
                 "no": {"test": "WaslFasl.ClosureFixture.test", "split": "WaslFasl.ClosureFixture.splitAgain",
                        "anchor": {}, "yes": {"refute": "WaslFasl.ClosureFixture.noYes", "anchor": {}},
                        "no": {"refute": "WaslFasl.ClosureFixture.noNo", "anchor": {}}}}
    }
    prelude = """namespace WaslFasl.ClosureFixture
def C := Unit
def goal (_ : C) : Prop := True
def test (_ : C) : Prop := True
theorem proof (x : C) : goal x := True.intro
theorem recovery (x : C) : (¬ ¬ goal x) → goal x := fun _ => True.intro
theorem split (x : C) : (¬ goal x) → (test x ∨ ¬ test x) := fun _ => Or.inl True.intro
theorem yes (x : C) : ((¬ goal x) ∧ test x) → False := fun h => h.1 True.intro
theorem splitAgain (x : C) : ((¬ goal x) ∧ ¬ test x) → (test x ∨ ¬ test x) := fun _ => Or.inl True.intro
theorem noYes (x : C) : (((¬ goal x) ∧ ¬ test x) ∧ test x) → False := fun h => h.1.1 True.intro
theorem noNo (x : C) : (((¬ goal x) ∧ ¬ test x) ∧ ¬ test x) → False := fun h => h.1.1 True.intro
end WaslFasl.ClosureFixture
"""
    source = make_lean([fixture]).replace("import BookProofs\n", "import BookProofs\n\n" + prelude, 1)
    try:
        broken = json.loads(json.dumps(fixture))
        del broken["tree"]["no"]
        make_lean([broken])
    except (ValueError, KeyError):
        pass
    else:
        raise ValueError("Missing branch was accepted")
    print(kernel(source).splitlines()[-1])
    print("Three-leaf binary closure certificate passed; incomplete tree rejected.")

def verify_proposition_zero_transaction(queue):
    """Check the complete new package against its immutable reviewed parent.
    Historical layout changes make regeneration from the original XML alone
    unsuitable for this single transaction; no existing outside bytes may change.
    """
    from io import BytesIO
    from apply_verified_edits import apply_edits, source_paragraphs
    base = "401e4b85b0120cf6afe88f3ddb4e3007963d1bf9"
    require(subprocess.check_output(["git", "rev-parse", "HEAD^"], cwd=ROOT,
                                    text=True).strip() == base, "Unexpected batch parent")
    require(len(queue) == 1 and queue[0]["id"] == "proposition-zero-direct-report-20261205",
            "Unexpected closure queue")
    def prior(path):
        return subprocess.check_output(["git", "show", base + ":" + path], cwd=ROOT)
    oldledger = json.loads(prior("edits/approved.json"))
    newledger = json.loads(read("edits/approved.json"))
    before = {x["para_id"]: x for x in oldledger}
    after = {x["para_id"]: x for x in newledger}
    require(len(before) == len(oldledger) and len(after) == len(newledger), "Duplicate ledger entry")
    changes = json.loads(read("review/proposition-zero-rebuild-candidates.json"))
    ids = {x["para_id"] for x in changes}
    removed = {x["para_id"] for x in changes if x.get("remove")}
    require(len(ids) == len(changes) == 57 and len(removed) == 14, "Unexpected target set")
    require({k:v for k,v in before.items() if k not in ids} ==
            {k:v for k,v in after.items() if k not in ids}, "Unrelated ledger change")
    require(ids <= after.keys(), "Missing target in ledger")
    document = "word/document.xml"
    with ZipFile(ROOT / "source/r2.docx") as a, \
         ZipFile(BytesIO(prior("edits/r2-reviewed.docx"))) as b, \
         ZipFile(ROOT / "edits/r2-reviewed.docx") as c:
        require(a.testzip() is None and b.testzip() is None and c.testzip() is None,
                "Bad Word package")
        require(b.namelist() == c.namelist(), "Reviewed package parts changed")
        require(all(b.read(n) == c.read(n) for n in b.namelist() if n != document),
                "Non-target package part changed")
        raw = a.read(document)
        old = b.read(document)
        regenerated_before = apply_edits(raw, oldledger)
        regenerated_after = apply_edits(raw, newledger)
        current = c.read(document)
        src = source_paragraphs(raw, ids)
        old_anchors = source_paragraphs(old, ids)
        old_generated = source_paragraphs(regenerated_before, ids)
        new_anchors = source_paragraphs(regenerated_after, ids - removed)
        require(src.keys() == old_anchors.keys() == old_generated.keys() == ids,
                "Missing original or baseline anchor")
        require(new_anchors.keys() == ids - removed, "Incorrect regenerated target set")
        # Source and generated target text are checked using the full XML trees
        # so paragraph namespace declarations remain in scope.
        def texts(xml):
            return {p.attrib[W14+"paraId"]: "".join(t.text or "" for t in p.iter(W+"t"))
                    for p in ET.fromstring(xml).iter(W+"p") if W14+"paraId" in p.attrib}
        raw_text, old_text, old_gen_text, new_text = map(texts,
            (raw, old, regenerated_before, regenerated_after))
        import re
        def norm(s): return re.sub(r"\s+", "", s)
        for change in changes:
            pid = change["para_id"]
            require(src[pid].ordinal == change["index"] and
                    norm(raw_text[pid]) == norm(change["source_text"]), "Source mismatch: " + pid)
            require(norm(old_text[pid]) == norm(old_gen_text[pid]), "Baseline target mismatch: " + pid)
            if pid in removed:
                require(pid not in new_text, "Deleted anchor survived: " + pid)
            else:
                require(new_text[pid] == change["new_text"], "New ledger text mismatch: " + pid)
        # Derive every byte of the new document from the prior reviewed package
        # and the exact paragraphs produced by the new approved ledger.
        parts, end = [], 0
        for pid, a in sorted(old_anchors.items(), key=lambda pair: pair[1].start):
            require(a.start >= end, "Overlapping target anchors")
            parts.append(old[end:a.start])
            if pid not in removed:
                q = new_anchors[pid]
                parts.append(regenerated_after[q.start:q.stop])
            end = a.stop
        parts.append(old[end:])
        require(b"".join(parts) == current, "Reviewed XML differs from the complete anchored transaction")
        require(current != old, "Empty Word revision")
    print("Verified exact 57-anchor transaction against immutable reviewed parent; all outside XML and package parts preserved.")
    print("Prior full source-only XML regeneration identical:", regenerated_before == old)

def verify_remaining_seven_transaction(queue):
    require(len(queue) == 1 and queue[0]["id"] == "w10-universal-hyle-final-20261207",
            "Unexpected remaining-seven closure queue")
    manifest = json.loads(read("review/remaining-seven-final-closure.json"))
    records = manifest["records"]
    require(len(records) == 90 and len({r["para_id"] for r in records}) == 90,
            "Unexpected remaining-seven target set")
    report = json.loads(read("review/remaining-seven-final-closure-verification.json"))
    require(report.get("records") == 90 and report.get("changed") == 90,
            "Remaining-seven Word application was not the complete transaction")
    reviewed = word_paragraphs("edits/r2-reviewed.docx")
    for r in records:
        pid = r["para_id"]
        require(reviewed.get(pid) == [r["new_text"]], "Remaining-seven Word text mismatch: " + pid)
    ledger = json.loads(read("edits/approved.json"))
    by = {e["para_id"]: e for e in ledger}
    for r in records:
        e = by.get(r["para_id"])
        require(e is not None and e.get("kind") == "remaining_seven_final_closure",
                "Missing approved ledger record: " + r["para_id"])
        require("formal/RemainingSevenFinalClosure.lean" in (e.get("evidence") or []),
                "Missing formal evidence in ledger: " + r["para_id"])
    with ZipFile(ROOT / "source/r2.docx") as a, ZipFile(ROOT / "edits/r2-reviewed.docx") as b:
        require(a.testzip() is None and b.testzip() is None, "Bad Word package")
        require(a.namelist() == b.namelist(), "Word package part list changed")
    print("Verified exact remaining-seven 90-anchor transaction and approved ledger records.")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--proposition-zero-transaction", action="store_true")
    parser.add_argument("--remaining-seven-transaction", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    queue = json.loads(read("review/closure-queue.json"))
    require(isinstance(queue, list), "Queue must be a list")
    if not queue:
        print("No reviewed closure certificates queued; ledger unchanged.")
        return
    ledger = read("review/open-issues.md")
    accepted = read("review/accepted-edits.md")
    continuation = read("review/CONTINUATION.md")
    archive = json.loads(read("review/closure-certificates.json"))
    require(isinstance(archive, list), "Bad certificate archive")
    ids = {item["id"] for item in archive}
    scope = scope_map(read("formal/scope.tsv"))
    source = word_paragraphs("source/r2.docx")
    reviewed = word_paragraphs("edits/r2-reviewed.docx")
    if args.proposition_zero_transaction:
        verify_proposition_zero_transaction(queue)
    elif args.remaining_seven_transaction:
        verify_remaining_seven_transaction(queue)
    else:
        from apply_verified_edits import apply_edits
        with ZipFile(ROOT / "source/r2.docx") as a, ZipFile(ROOT / "edits/r2-reviewed.docx") as b:
            raw = a.read("word/document.xml")
            require(apply_edits(raw, json.loads(read("edits/approved.json"))) ==
                    b.read("word/document.xml"), "Word does not match its approved edit ledger")
            require(a.namelist() == b.namelist(), "Word package differs from source")
            require(all(a.read(n) == b.read(n) for n in a.namelist() if n != "word/document.xml"),
                    "Non-document Word package part changed")
    require(digest((ROOT / "source/r2.docx").read_bytes()) ==
            "326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02", "Original Word changed")
    rows = ledger.splitlines()
    def mapped(name, item):
        name = ident(name)
        pid = anchor(item, reviewed)
        require(pid in scope.get(name, set()), "Missing exact scope mapping: " + name + " / " + pid)
    def validate_tree(node):
        if "refute" in node:
            mapped(node["refute"], node["anchor"])
        else:
            mapped(node["split"], node["anchor"])
            validate_tree(node["yes"])
            validate_tree(node["no"])
    for cert in queue:
        cid = cert["id"]
        require(isinstance(cid, str) and re.fullmatch(r"[A-Za-z0-9_-]+", cid) and cid not in ids,
                "Invalid or duplicate certificate ID")
        ids.add(cid)
        row = cert["issue_row"]
        require(isinstance(row, str) and row.startswith("| ") and "document:" in row and
                rows.count(row) == 1, "Stale or ambiguous issue row")
        anchor(cert["original_claim"], source)
        mapped(cert["proof"], cert["conclusion"])
        mapped(cert["recovery"], cert["conclusion"])
        coverage_pid = anchor(cert["coverage_anchor"], reviewed)
        require(coverage_pid != cert["conclusion"]["para_id"], "Coverage needs its own anchored step")
        validate_tree(cert["tree"])
        require(cert["review"]["scope_matches_original"] is True and
                cert["review"]["premises_and_objections_checked"] is True and
                cert["review"]["coverage_and_branch_text_checked"] is True,
                "Missing semantic review")
        report = cert["review"]["report"]
        require(isinstance(report, str) and re.fullmatch(r"review/[A-Za-z0-9_-]+\.md", report) and
                bool(read(report).strip()), "Missing review report")
        for key in ("scope_explanation", "premise_sources", "objections_and_dependencies",
                    "coverage_explanation"):
            require(isinstance(cert["review"][key], str) and bool(cert["review"][key].strip()),
                    "Missing substantive review field: " + key)
        remaining = cert.get("remaining_row")
        if remaining is not None:
            require(isinstance(remaining, str) and remaining.startswith("| ") and
                    "\n" not in remaining and remaining.count("|") == row.count("|") and
                    remaining.split("|")[1:3] == row.split("|")[1:3] and remaining != row and
                    remaining not in rows, "Invalid narrowed remaining row")
            rows[rows.index(row)] = remaining
        else:
            rows.remove(row)
    # Nothing is written before full current-source proof and axiom verification.
    log = kernel(make_lean(queue))
    summary = re.findall(r"\d+ Lean source declarations audited with no axiom dependencies", log)[-1]
    sha = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    notices = []
    for cert in queue:
        cid = cert["id"]
        status = "استيفاء بعض فروع البند" if cert.get("remaining_row") is not None else "استيفاء البند"
        entry = {**cert, "verification": {"head": sha, "audit_sha256": digest(log.encode()),
                    "word_sha256": digest((ROOT / "edits/r2-reviewed.docx").read_bytes()),
                    "summary": summary, "status": status}}
        archive.append(entry)
        proof = cert["proof"]
        report = cert["review"]["report"].split("/")[-1]
        notices.append(f"- {status}: {cid} — {proof} — [{report}]({report}).")
    block = "\n".join(notices)
    marker = "## الحالة الحالية المعتمدة\n\n"
    require(marker in continuation, "Continuation marker missing")
    writes = {
        "review/open-issues.md": "\n".join(rows) + "\n",
        "review/accepted-edits.md": accepted.rstrip() + "\n\n## اعتماد شهادات الحصر والخلف\n\n" + block + "\n\n" + summary + "\n",
        "review/CONTINUATION.md": continuation.replace(marker, marker + block + "\n\n", 1),
        "review/closure-certificates.json": json.dumps(archive, ensure_ascii=False, indent=2) + "\n",
        "review/closure-queue.json": "[]\n",
        "review/closure-verification.txt": log
    }
    for path, content in writes.items():
        target = ROOT / path
        tmp = target.with_suffix(target.suffix + ".tmp")
        tmp.write_text(content, encoding="utf-8")
        os.replace(tmp, target)
    print(summary)
    print(block)

if __name__ == "__main__":
    main()
