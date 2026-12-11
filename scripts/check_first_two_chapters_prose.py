#!/usr/bin/env python3
"""Strict prose gate for the first two canonical chapters.

The gate is audit-only.  It checks the generated Word document after the
contextual prose-cleanup pass and rejects recurrent metadiscourse/templates
inside the range from Heading1 «الباب الأول» through the paragraph before
Heading1 «محطة».  Formal proof rows, premises, definitions, objections and
answers are excluded because the same connective can have an inferential
function there.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

DOC = "word/document.xml"
W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14 = "{http://schemas.microsoft.com/office/word/2010/wordml}"

FORMAL_START = re.compile(
    r"^\s*(?:[٠-٩0-9]+(?:[.)،:]|\s)|[متق]\s*[٠-٩0-9]+\*?\s|اعتراض\b|الجواب\b|بالخلف\b|لنفرض\b)"
)

DIACRITICS = re.compile(r"[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED]")
TRANSLATE = str.maketrans({"أ":"ا","إ":"ا","آ":"ا","ٱ":"ا","ى":"ي"})

FORMAL_CONCLUSION_PATTERNS = {
    "formulaic_proof_conclusion": re.compile(
        r"(?<!\w)(?:فثبت(?:ت)?|فلزم(?:ت)?|فيلزم|فينتج(?:\s+ان)?|فيترتب)(?=\s|[،,:؛.)])"
    ),
}

PATTERNS = {
    "metadiscourse": re.compile(
        r"(?<!\w)[وف]?(?:سنرى|سنوضح|سنناقش|سنعود|سنبين|سنقوم(?:\s+ب)?|سننتقل|سنذكر|سنفصل|سياتي بيان|كما سن(?:رى|وضح|بين|ناقش|عود))(?=\s|[،,:؛.)])"
    ),
    "generic_frame": re.compile(
        r"(?<!\w)[وف]?(?:في هذا السياق|ضمن هذا الاطار|على هذا المستوى|من هذا المنظور|يمكن القول|بمعنى اخر|من المهم|من الجدير بالذكر|من اللافت|تجدر الاشاره|لا شك)(?=\s|[،,:؛.)])"
    ),
    "touring_reader": re.compile(
        r"(?<!\w)[وف]?(?:نصل الى|نعود الى|نمر الى|نتجه الى|ننتقل الى|يفتح الطريق الى|يمهد الطريق الى)(?=\s|[،,:؛.)])"
    ),
    "vague_deictic": re.compile(
        r"(?<!\w)(?:و?هذا (?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز|يعني)|(?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز) هذا)(?=\s|[،,:؛.)])"
    ),
    "rephrase_marker": re.compile(
        r"(?<!\w)(?:وب?عباره اخرى|بعباره اخرى|وهذا يعني ان)(?=\s|[،,:؛.)])"
    ),
    "recurrent_guidance_template": re.compile(
        r"(?<!\w)(?:وعند استعمال النتيجه|عند استعمال النتيجه|وتفيد النتيجه|تفيد النتيجه|وثمره الوصل|ثمره الوصل|ومن هذه النتيجه|من هذه النتيجه)(?=\s|[،,:؛.)])"
    ),
    "balanced_proof_negation": re.compile(
        r"(?<!\w)(?:يثبت|تثبت)\b[^.؟!\n]{0,180}?\b(?:ولا|فلا|ولكن\s+لا|لكن\s+لا)\s+(?:يثبت|تثبت)\b"
    ),
}


def text(p):
    return "".join(t.text or "" for t in p.iter(W + "t")).strip()


def style(p):
    n = p.find(W + "pPr/" + W + "pStyle")
    return n.get(W + "val") if n is not None else ""


def norm(s):
    return DIACRITICS.sub("", s).translate(TRANSLATE)


def check(docx: Path, report: Path):
    with ZipFile(docx) as z:
        root = ET.fromstring(z.read(DOC))

    paragraphs = []
    for ordinal, p in enumerate(root.iter(W + "p"), 1):
        t = text(p)
        if not t:
            continue
        paragraphs.append({
            "ordinal": ordinal,
            "para_id": p.get(W14 + "paraId"),
            "style": style(p),
            "text": t,
        })

    starts = [p for p in paragraphs if p["text"] == "الباب الأول" and p["style"] == "Heading1"]
    seconds = [p for p in paragraphs if p["text"] == "الباب الثاني" and p["style"] == "Heading1"]
    ends = [p for p in paragraphs if p["text"] == "محطة" and p["style"] == "Heading1"]
    assert len(starts) == 1, ("first chapter heading", starts)
    assert len(seconds) == 1, ("second chapter heading", seconds)
    assert len(ends) == 1, ("chapter-two end marker", ends)
    start, second, end = starts[0]["ordinal"], seconds[0]["ordinal"], ends[0]["ordinal"]
    assert start < second < end, (start, second, end)

    records = []
    counts = {k: 0 for k in {**FORMAL_CONCLUSION_PATTERNS, **PATTERNS}}
    scanned = 0
    formal_skipped = 0
    chapter_stats = {
        "الباب الأول": {"scanned_nonformal_paragraphs": 0, "formal_paragraphs_excluded": 0},
        "الباب الثاني": {"scanned_nonformal_paragraphs": 0, "formal_paragraphs_excluded": 0},
    }
    for p in paragraphs:
        if not (start <= p["ordinal"] < end):
            continue
        if p["style"].startswith("Heading"):
            continue
        t = p["text"]
        chapter = "الباب الأول" if p["ordinal"] < second else "الباب الثاني"
        n = norm(t)
        categories = {}
        for name, rg in FORMAL_CONCLUSION_PATTERNS.items():
            matches = [m.group(0) for m in rg.finditer(n)]
            if matches:
                categories[name] = matches
                counts[name] += len(matches)
        if FORMAL_START.match(t):
            formal_skipped += 1
            chapter_stats[chapter]["formal_paragraphs_excluded"] += 1
            if categories:
                records.append({
                    "ordinal": p["ordinal"],
                    "para_id": p["para_id"],
                    "style": p["style"],
                    "text": t,
                    "categories": categories,
                })
            continue
        scanned += 1
        chapter_stats[chapter]["scanned_nonformal_paragraphs"] += 1
        for name, rg in PATTERNS.items():
            matches = [m.group(0) for m in rg.finditer(n)]
            if matches:
                categories[name] = matches
                counts[name] += len(matches)
        if categories:
            records.append({
                "ordinal": p["ordinal"],
                "para_id": p["para_id"],
                "style": p["style"],
                "text": t,
                "categories": categories,
            })

    if records:
        print(json.dumps({"status":"failed","records":records}, ensure_ascii=False))
        raise AssertionError(("first-two-chapter prose hits", len(records), records[:20]))
    assert all(v["scanned_nonformal_paragraphs"] > 0 for v in chapter_stats.values()), chapter_stats
    result = {
        "status": "verified",
        "range": {
            "start_heading": "الباب الأول",
            "start_ordinal": start,
            "second_heading": "الباب الثاني",
            "second_ordinal": second,
            "end_heading_exclusive": "محطة",
            "end_ordinal": end,
        },
        "scanned_nonformal_paragraphs": scanned,
        "formal_paragraphs_excluded": formal_skipped,
        "chapter_stats": chapter_stats,
        "pattern_hits": counts,
        "candidate_paragraphs": 0,
        "policy": "contextual first-two-chapter prose cleanup; proof and objection language preserved; recurrent metadiscourse/templates forbidden in nonformal prose",
    }
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, ensure_ascii=False))


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("docx", type=Path)
    ap.add_argument("--report", type=Path, required=True)
    args = ap.parse_args()
    check(args.docx, args.report)
