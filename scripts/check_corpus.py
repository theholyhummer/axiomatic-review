#!/usr/bin/env python3
"""Check the extracted book corpus against the Word package."""

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path
from xml.etree import ElementTree
from zipfile import ZipFile


W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"


def load_lines(path):
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream]


def reading_order(element):
    literals = {
        W + "tab": "\t",
        W + "br": "\n",
        W + "cr": "\n",
        W + "noBreakHyphen": "\u2011",
        W + "softHyphen": "\u00ad",
    }
    for child in element:
        if child.tag == W + "p":
            continue
        if child.tag in {W + "t", M + "t"}:
            yield child.text or ""
        elif child.tag in literals:
            yield literals[child.tag]
        else:
            yield from reading_order(child)


def need(condition, context):
    if not condition:
        raise SystemExit(context)


def same_tree(expected, actual):
    attributes = actual.get("attributes", {})
    children = actual.get("children", [])
    return (
        expected.tag == actual["tag"]
        and expected.attrib == attributes
        and (expected.text or "") == actual.get("text", "")
        and (expected.tail or "") == actual.get("tail", "")
        and len(expected) == len(children)
        and all(same_tree(xml, tree) for xml, tree in zip(expected, children, strict=True))
    )


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("corpus", type=Path)
    args = cli.parse_args()
    manifest = json.loads((args.corpus / "manifest.json").read_text(encoding="utf-8"))
    with args.source.open("rb") as stream:
        need(hashlib.file_digest(stream, "sha256").hexdigest() == manifest["source_sha256"], "Input hash mismatch")
    rows = load_lines(args.corpus / "paragraphs.jsonl")
    paragraphs = {row["id"]: row for row in rows}
    need(len(paragraphs) == len(rows), "Duplicate paragraph locator")
    need(Counter(row["part"] for row in rows) == manifest["paragraphs_by_part"], "Paragraph counts mismatch")
    need(Counter(row["role"] for row in rows) == manifest["paragraphs_by_role"], "Paragraph role counts mismatch")

    docs = [row for row in rows if row["part"] == "word/document.xml"]
    notes = Counter((row["part"], row["note_id"]) for row in rows if row["note_id"] is not None)
    math = load_lines(args.corpus / "math.jsonl")
    with ZipFile(args.source) as archive:
        need(archive.testzip() is None, "Word archive integrity failure")
        expected_parts = [
            {"name": entry.filename, "bytes": entry.file_size, "crc32": f"{entry.CRC:08x}"}
            for entry in archive.infolist()
        ]
        need(expected_parts == manifest["parts"], "Word archive inventory mismatch")
        xml_math_count = 0
        native_formulas = []
        for part, expected_count in manifest["paragraphs_by_part"].items():
            root = ElementTree.fromstring(archive.read(part))
            elements = list(root.iter(W + "p"))
            need(len(elements) == expected_count, f"Missing XML paragraphs in {part}")
            formulas = list(root.iter(M + "oMath"))
            xml_math_count += len(formulas)
            native_formulas.extend(formulas)
            for order, element in enumerate(elements, 1):
                locator = f"{Path(part).stem}:{order:05d}"
                row = paragraphs.get(locator)
                need(row is not None, f"Missing locator {locator}")
                need("".join(reading_order(element)) == row["text"], f"Original text mismatch at {locator}")
                for reference in row["notes"]:
                    need(
                        (f"word/{reference['kind']}s.xml", reference["id"]) in notes,
                        f"Unresolved note at {locator}",
                    )
        need(xml_math_count == len(math) == manifest["math_objects"], "Native formulas missing")
        for native, expr in zip(native_formulas, math, strict=True):
            need(expr["id"] in paragraphs[expr["paragraph"]]["math"], f"Orphan formula {expr['id']}")
            need(same_tree(native, expr["tree"]), f"Native mathematical structure mismatch {expr['id']}")

    units = load_lines(args.corpus / "units.jsonl")
    sections = load_lines(args.corpus / "sections.jsonl")
    toc = load_lines(args.corpus / "toc.jsonl")
    blocks = load_lines(args.corpus / "blocks.jsonl")
    unit_ids = {unit["id"] for unit in units}
    section_ids = {section["id"] for section in sections}
    need(len(unit_ids) == len(units), "Duplicate unit identifiers")
    need(len(section_ids) == len(sections) == manifest["major_sections"], "Scope counts mismatch")
    need(len(toc) == manifest["toc_records"], "TOC count mismatch")
    need(len(blocks) == manifest["body_blocks"], "Body block count mismatch")
    need(Counter(unit["kind"] for unit in units) == manifest["unit_counts"], "Marker counts mismatch")
    for section in sections:
        start, end = (paragraphs[section[key]]["index"] for key in ("start", "end"))
        need(start <= end, f"Inverted scope range {section['id']}")
        for row in docs[start-1:end]:
            if row["role"] == "body":
                need(row["scope"] == section["id"], f"Broken scope at {row['id']}")
    for row in docs:
        if row["role"] == "body":
            need(row["scope"] in section_ids, f"Missing scope at {row['id']}")
    for unit in units:
        text = paragraphs[unit["start"]]["text"]
        start, end = unit["start_offset"], unit["end_offset"]
        need(0 <= start <= end <= len(text), f"Out-of-range marker offset at {unit['id']}")
        need(text[start:end] == unit["heading"], f"Broken marker source text at {unit['id']}")
        need(unit["scope"] in section_ids, f"Orphan marker at {unit['id']}")
        for parent in (unit["subscope"], unit["proof"]):
            need(parent is None or parent in unit_ids, f"Missing marker parent at {unit['id']}")
    seen = [pid for block in blocks for pid in block["paragraphs"]]
    need(seen == [row["id"] for row in docs], "Body block indexing lost the source order")
    for entry in toc:
        need(paragraphs[entry["toc"]]["role"] == "toc", f"Not a TOC paragraph at {entry['toc']}")
        if entry["target"] is not None:
            need(entry["bookmark"] in paragraphs[entry["target"]]["bookmarks"], f"Broken TOC target at {entry['toc']}")
        if entry["target"] is not None and entry["page"] is not None:
            need(paragraphs[entry["target"]]["toc_page"] == entry["page"], f"Page cache mismatch at {entry['toc']}")
    print(f"{len(rows)} source paragraphs, {len(math)} OMML expressions, {len(units)} catalog markers verified against the Word package")


if __name__ == "__main__":
    main()
