#!/usr/bin/env python3
"""Strict prose and review-metadata gate for the ethics chapter."""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile

DOC="word/document.xml"
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
CHAPTER_PID="7E455330"
END_PID="18BD28BE"

FORMAL_START=re.compile(
    r"^\s*(?:[٠-٩0-9]+(?:[.)،:]|\s)|[متق]\s*[٠-٩0-9]+\*?\s|اعتراض\b|الجواب\b|بالخلف\b|لنفرض\b)"
)
DIACRITICS=re.compile(r"[\u0610-\u061A\u064B-\u065F\u0670\u06D6-\u06ED]")
TRANSLATE=str.maketrans({"أ":"ا","إ":"ا","آ":"ا","ٱ":"ا","ى":"ي"})

PATTERNS={
    "metadiscourse":re.compile(
        r"(?<!\w)[وف]?(?:سنرى|سنوضح|سنناقش|سنعود|سنبين|سنقوم(?:\s+ب)?|سننتقل|سنذكر|سنفصل|سياتي بيان|كما سن(?:رى|وضح|بين|ناقش|عود))(?=\s|[،,:؛.)])"
    ),
    "generic_frame":re.compile(
        r"(?<!\w)[وف]?(?:في هذا السياق|ضمن هذا الاطار|على هذا المستوى|من هذا المنظور|يمكن القول|بمعنى اخر|من المهم|من الجدير بالذكر|من اللافت|تجدر الاشاره|لا شك)(?=\s|[،,:؛.)])"
    ),
    "touring_reader":re.compile(
        r"(?<!\w)[وف]?(?:نصل الى|نعود الى|نمر الى|نتجه الى|ننتقل الى|يفتح الطريق الى|يمهد الطريق الى|ينظر هذا الباب|يبدا البحث|ثم ينتقل البحث|بهذا ينتظم الباب|يمكن تمثيل مواد الباب|الفائده من هذا الترتيب)(?=\s|[،,:؛.)])"
    ),
    "vague_deictic":re.compile(
        r"(?<!\w)(?:و?هذا (?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز|يعني)|(?:يشكل|يمثل|يعكس|يكشف|يوضح|يبين|يبرز) هذا)(?=\s|[،,:؛.)])"
    ),
    "rephrase_marker":re.compile(
        r"(?<!\w)(?:وب?عباره اخرى|بعباره اخرى|وهذا يعني ان)(?=\s|[،,:؛.)])"
    ),
    "recurrent_guidance_template":re.compile(
        r"(?<!\w)(?:وعند استعمال النتيجه|عند استعمال النتيجه|وتفيد النتيجه|تفيد النتيجه|وثمره الوصل|ثمره الوصل|ومن هذه النتيجه|من هذه النتيجه)(?=\s|[،,:؛.)])"
    ),
}

FORBIDDEN_BOOK_META=(
    "المطالب الاصلية المحفوظة",
    "المطالب الأصلية المحفوظة",
    "المواد المعتمدة",
    "نثبت في هذا الوصل الدعوى الآتية",
    "اطروحات الباب",
    "إشارة - توضيح",
    "اشارة - توضيح",
    "مبرهن جزئيا",
    "مبرهن جزئيًا",
    "محلول جزئيا",
    "محلول فرعيا",
    "المؤلف",
)

def text(p):
    return "".join(t.text or "" for t in p.iter(W+"t")).strip()

def style(p):
    n=p.find(W+"pPr/"+W+"pStyle")
    return n.get(W+"val") if n is not None else ""

def norm(s):
    return DIACRITICS.sub("",s).translate(TRANSLATE)

def check(docx:Path,report:Path):
    with ZipFile(docx) as z:
        root=ET.fromstring(z.read(DOC))
    paragraphs=[]
    boundaries=[]
    for ordinal,p in enumerate(root.iter(W+"p"),1):
        t=text(p)
        record={
            "ordinal":ordinal,
            "para_id":p.get(W14+"paraId"),
            "style":style(p),
            "text":t,
        }
        boundaries.append(record)
        if t:
            paragraphs.append(record)
    starts=[p for p in boundaries if p["para_id"]==CHAPTER_PID]
    ends=[p for p in boundaries if p["para_id"]==END_PID]
    assert len(starts)==1,("ethics chapter start",starts)
    assert len(ends)==1,("ethics chapter end",ends)
    start,end=starts[0]["ordinal"],ends[0]["ordinal"]
    assert start<end,(start,end)

    region=[p for p in paragraphs if start<=p["ordinal"]<end]
    full_text="\n".join(p["text"] for p in region)
    for marker in FORBIDDEN_BOOK_META:
        assert marker not in full_text,("ethics review or AI marker leaked",marker)

    records=[]
    counts={k:0 for k in PATTERNS}
    scanned=formal_skipped=0
    for p in region:
        if p["style"].startswith("Heading"):
            continue
        t=p["text"]
        if FORMAL_START.match(t):
            formal_skipped+=1
            continue
        scanned+=1
        n=norm(t)
        categories={}
        for name,rg in PATTERNS.items():
            matches=[m.group(0) for m in rg.finditer(n)]
            if matches:
                categories[name]=matches
                counts[name]+=len(matches)
        if categories:
            records.append({
                "ordinal":p["ordinal"],
                "para_id":p["para_id"],
                "text":t,
                "categories":categories,
            })
    assert scanned>0,scanned
    assert not records,records[:30]
    result={
        "status":"verified",
        "start_para_id":CHAPTER_PID,
        "end_para_id_exclusive":END_PID,
        "scanned_nonformal_paragraphs":scanned,
        "formal_paragraphs_excluded":formal_skipped,
        "pattern_hits":counts,
        "candidate_paragraphs":0,
        "forbidden_book_meta_hits":0,
        "policy":"ethics chapter contains no review ledger prose and no recurrent AI-like discourse templates outside formal proof language",
    }
    report.parent.mkdir(parents=True,exist_ok=True)
    report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result,ensure_ascii=False))

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("docx",type=Path)
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()
    check(a.docx,a.report)
