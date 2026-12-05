"""Regenerate the reviewed manuscript with the anchored Preliminaries One proof."""
from pathlib import Path
from tempfile import TemporaryDirectory
from xml.etree import ElementTree as ET
from zipfile import ZipFile
import hashlib
import json
import re
import subprocess
import sys

from apply_verified_edits import DOCUMENT, source_paragraphs

ROOT = Path(__file__).resolve().parents[1]
WORD = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
ID = "{http://schemas.microsoft.com/office/word/2010/wordml}paraId"
MATH = "{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath"
SOURCE = ROOT / "source/r2.docx"
REVIEWED = ROOT / "edits/r2-reviewed.docx"
LEDGER = ROOT / "edits/approved.json"
REPORT = "review/preliminaries-one-material-witnesses.md"


def paragraphs(root):
    return list(root.iter(WORD + "p"))


def paragraph_text(node):
    return "".join(part.text or "" for part in node.iter(WORD + "t"))


def main():
    revision_path = Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT / "review/preliminaries-one-material-witnesses-revision.json"
    revision = json.loads(revision_path.read_text())
    indices = {int(key): value for key, value in revision.items()}
    rows = {}
    with (ROOT / "data/paragraphs.jsonl").open() as index:
        for line in index:
            entry = json.loads(line)
            if entry["index"] in indices and entry["part"] == DOCUMENT:
                rows[entry["index"]] = entry
    assert rows.keys() == indices.keys()
    new_text = {rows[i]["para_id"]: value for i, value in indices.items()}
    assert len(new_text) == len(indices)

    ledger = json.loads(LEDGER.read_text())
    edits = {entry["para_id"]: entry for entry in ledger}
    assert len(edits) == len(ledger)
    digest = (ROOT / "source/SHA256SUMS").read_text().split()[0]
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == digest
    with ZipFile(SOURCE) as source:
        xml = source.read(DOCUMENT)
    anchors = source_paragraphs(xml, set(new_text))
    original = {p.get(ID): p for p in paragraphs(ET.fromstring(xml)) if p.get(ID) in new_text}
    assert anchors.keys() == original.keys() == new_text.keys()
    for index, row in rows.items():
        pid = row["para_id"]
        anchor = anchors[pid]
        assert anchor.ordinal == index
        paragraph = original[pid]
        assert not any(paragraph.iter(MATH)) and not any(paragraph.iter(WORD + "fldChar")), pid
        assert re.sub(r"\s+", "", paragraph_text(paragraph)) == re.sub(r"\s+", "", row["text"]), pid
        runs = [ET.fromstring(b"<t>" + xml[lo:hi] + b"</t>").text or "" for lo, hi in anchor.runs]
        first = next(i for i, value in enumerate(runs) if value)
        entry = edits.get(pid, {}).copy()
        assert not entry.get("remove_paragraph_sha256"), pid
        old_evidence = entry.get("evidence", [])
        entry.update(
            locator=row["id"], para_id=pid, status="approved", kind="proof_revision",
            formatting_policy="regular-proof-prose-v1",
            evidence=list(dict.fromkeys([*old_evidence, row["id"], REPORT])),
            inference_effect="تحرير مآخذ المواد الثماني ومسار الاعتماد في قبلي ١",
            dependent_review=REPORT,
            runs=[
                {"run": i + 1, "old": value, "new": new_text[pid] if i == first else ""}
                for i, value in enumerate(runs)
                if value and value != (new_text[pid] if i == first else "")
            ],
        )
        assert entry["runs"], pid
        edits[pid] = entry

    with TemporaryDirectory(dir=REVIEWED.parent) as temp:
        tmp = Path(temp)
        new_ledger = tmp / "approved.json"
        candidate = tmp / REVIEWED.name
        new_ledger.write_text(json.dumps(list(edits.values()), ensure_ascii=False, indent=2) + "\n")
        subprocess.run(
            [sys.executable, str(ROOT / "scripts/apply_verified_edits.py"),
             str(SOURCE), str(new_ledger), str(candidate), "--sha256", digest],
            cwd=ROOT, check=True,
        )
        with ZipFile(REVIEWED) as before, ZipFile(candidate) as after:
            assert before.namelist() == after.namelist() and after.testzip() is None
            assert all(before.read(k) == after.read(k) for k in before.namelist() if k != DOCUMENT)
            old_root, new_root = (ET.fromstring(package.read(DOCUMENT)) for package in (before, after))
            assert [ET.tostring(x) for x in old_root.iter(MATH)] == [ET.tostring(x) for x in new_root.iter(MATH)]
            previous, following = paragraphs(old_root), paragraphs(new_root)
            assert len(previous) == len(following)
            changed = set()
            for old, new in zip(previous, following, strict=True):
                pid = old.get(ID)
                assert pid == new.get(ID), pid
                if ET.tostring(old) != ET.tostring(new):
                    assert pid in new_text and paragraph_text(new) == new_text[pid], pid
                    changed.add(pid)
            assert changed == new_text.keys(), sorted(changed ^ new_text.keys())
        new_ledger.replace(LEDGER)
        candidate.replace(REVIEWED)
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest() == digest
    print(f"Verified changed paragraphs: {len(changed)}")


if __name__ == "__main__":
    main()
