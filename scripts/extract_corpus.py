#!/usr/bin/env python3
"""Extract a source-addressable Word corpus and the book's declared logical units."""

import argparse
import hashlib
import json
import re
import unicodedata
from collections import Counter
from contextlib import contextmanager
from pathlib import Path
from zipfile import ZipFile

from lxml import etree


W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"
W14 = "{http://schemas.microsoft.com/office/word/2010/wordml}"
MC = "{http://schemas.openxmlformats.org/markup-compatibility/2006}"
REL = "{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
A = "{http://schemas.openxmlformats.org/drawingml/2006/main}"
LEAVES = {
    W + "tab": "\t",
    W + "br": "\n",
    W + "cr": "\n",
    W + "noBreakHyphen": "\u2011",
    W + "softHyphen": "\u00ad",
}
VISIBLE_TEXT = {W + "t", M + "t"}
STYLES = {"Heading1", "Heading2", "Heading3"}
CHAPTER_TWO_CONTINUATION_PID = "7ABC034D"
PART_NAME = re.compile(r"^word/(?:document|footnotes|endnotes|header\d+|footer\d+)\.xml$")
NUMBER = r"[+\-−]?\d+(?:[.,،٫]\d+)*"
PUNCT = r"(?=$|[\s:؛،.,؛)\]—–-])"
FOLD = str.maketrans(
    "أإآٱىة١٢٣٤٥٦٧٨٩٠۱۲۳۴۵۶۷۸۹۰",
    "اااايه12345678901234567890",
)
STEP = re.compile(r"^\s*[\(\[]?(?P<label>\d+)(?:[.)\]:-])?(?=\s+)\s+")
ORDINAL = r"الاول[ىي]?ه?|الثانيه?|الثالثه?|الرابعه?|الخامسه?|السادسه?|السابعه?|الثامنه?|التاسعه?|العاشره?"
ALPHA_LABEL = r"[ابتثجحخدذرزسشصضطظعغفقكلمنهوي]{1,3}"
MAIN_HEADINGS = {
    "preliminary": re.compile(rf"^قبلي\s*(?P<label>(?:ناقص\s*\d+|الانتقال|{NUMBER})){PUNCT}"),
    "proposition": re.compile(rf"^(?:ال)?قضيه\s*(?P<label>{NUMBER}){PUNCT}"),
    "connection": re.compile(rf"^(?:ال)?وصل\s*(?:/\s*(?:ال)?مبرهنه\s*)?(?P<label>{NUMBER}){PUNCT}"),
    "paradox": re.compile(rf"^(?:ال)?تناقض\s+(?P<label>{NUMBER}|{ORDINAL})(?:\b|(?=\s))"),
    "dialectical_obligation": re.compile(rf"^الزام\s*(?P<label>{NUMBER}){PUNCT}"),
    "dialectical_appendix": re.compile(r"^ملحق\s*(?=$|\()"),
    "prophecy_section": re.compile(r"^قسم النبوه\s*$"),
}
UNSTYLED_HEADINGS = {
    "proposition": re.compile(rf"^(?:ال)?قضيه\s*(?P<label>{NUMBER})\s*[-–—/]\s*(?:تابعه|لازمه)\b"),
    "connection": re.compile(rf"^(?:ال)?وصل\s*/\s*(?:ال)?مبرهنه\s*(?P<label>{NUMBER})\s*$"),
}
INLINE = [
    ("premise", rf"^\s*[\(\[]?م\s*(?P<label>{NUMBER})[\)\]]?{PUNCT}"),
    ("definition", rf"^\s*[\(\[]?ت\s*(?P<star1>\*)?\s*(?P<label>{NUMBER})(?P<star2>\*)?[\)\]]?{PUNCT}"),
    ("definition", rf"^\s*(?:ال)?تعريف\s*[\(\[]?\s*(?P<label>{NUMBER})(?P<star2>\*)?\s*[\)\]]?{PUNCT}"),
    ("definition", rf"^\s*(?:ال)?تعريف\s+(?P<label>صفر\s+{ALPHA_LABEL}|{ALPHA_LABEL})(?P<star2>\*)?\s*[:：]"),
    ("axiom", rf"^\s*(?:ال)?مسلمه\s*(?P<label>{NUMBER}|{ORDINAL}|الوحيده)\b"),
    ("premises_heading", r"^\s*(?:المسلمات|مسلمه|المقدمات|الاسس والمبادئ)\s*[:.：]?$"),
    ("definitions_heading", r"^\s*(?:التعريفات|الحدود)\s*[:.：]?$"),
    ("subtheorem", rf"^\s*(?:ال)?مبرهنه\s*(?P<label>{NUMBER})\s*(?=$|[:：]|\()"),
    ("local_proposition", rf"^\s*ق\s*(?P<label>{NUMBER})\s*[:：]"),
    ("local_proposition", rf"^\s*(?:ال)?قضيه\s+(?P<label>صفر\s+{NUMBER}|المركزيه|{ORDINAL})\s*[:：]"),
    ("local_proposition", r"^\s*(?:ال)?قضيه\s+(?P<label>[^:\n：]{1,35})\s*[:：]\s*$"),
    ("result", rf"^\s*\(?(?:ال)?نتيجه(?:\s+(?P<label>{NUMBER}|القسم))?\s*(?=$|[:：]|\))"),
    ("conclusion_marker", r"^\s*ف?(?:ثبتت?|يثبت|نخلص)\s+(?:ان|ذلك|المطلوب|الدعوى|القضيه|المبرهنه|التعريف|الحد|المدعى)\b"),
    ("subproof", rf"^\s*(?:ال)?برهان(?:\s+(?P<label>{ORDINAL}|{NUMBER}))?(?:\s+[^:\n：]{{1,125}})?\s*(?=$|[:：])"),
    ("subproof", r"^\s*اثبات(?:ها|ه|\s+(?:انضباط|لزوم|صحه|القيد|الحد)[^:\n：]{0,35})\s*[:：]"),
    ("corollary", rf"^\s*(?:ال)?فصل\s*/?\s*لازمه(?:\s+التعريف)?(?:\s+(?P<label>{NUMBER}))?"),
    ("corollary", rf"^\s*(?:ال)?لازمه\s*(?P<label>{NUMBER})?\s*(?=$|[:：])"),
    ("objection", rf"^\s*(?:ال)?اعتراض(?:ات)?(?:\s+(?P<label>{ALPHA_LABEL}|\d+|{ORDINAL}))?\s*(?=$|[:：.(])"),
    ("reply", rf"^\s*(?:ال)?(?:جواب|رد)(?:\s+(?P<label>{ALPHA_LABEL}|\d+|{ORDINAL}))?\s*(?=$|[:：.(])"),
    ("introduction", r"^\s*[\(\[]?(?:ال)?تمهيد\b"),
    ("comment", r"^\s*(?:ملحوظه|ملاحظه|تنبيه(?:ات)?|تنويه|اشاره)\b"),
]
INLINE = [(kind, re.compile(expression)) for kind, expression in INLINE]
EMBEDDED_MARKER = re.compile(
    r"(?<!\w)(?P<kind>الجواب|جواب|الرد|رد|اعتراض|الاعتراض|البرهان|برهان|النتيجه|نتيجه)"
    rf"(?:\s+(?P<label>{ALPHA_LABEL}|\d+|{ORDINAL}))?\s*[:：]"
)


def local(name):
    return name.rsplit("}", 1)[-1]


def parse(archive, part):
    parser = etree.XMLParser(resolve_entities=False, no_network=True, load_dtd=False)
    return etree.fromstring(archive.read(part), parser=parser)


def json_line(stream, item):
    stream.write(json.dumps(item, ensure_ascii=False, separators=(",", ":")) + "\n")


@contextmanager
def output_lines(output, filename):
    with (output / filename).open("w", encoding="utf-8", newline="\n") as stream:
        yield stream


def title_text(paragraph):
    return next((n.get(W + "val") for n in paragraph.iterfind(W + "pPr/" + W + "pStyle")), None)


def row_context(paragraph, tree):
    return [
        tree.getpath(parent)
        for parent in reversed(list(paragraph.iterancestors()))
        if parent.tag in {W + "tbl", W + "tr", W + "tc", W + "txbxContent"}
    ]


def node_tokens(node):
    result = {"tag": node.tag}
    if node.attrib:
        result["attributes"] = dict(node.attrib)
    if node.text:
        result["text"] = node.text
    if len(node):
        result["children"] = [node_tokens(c) for c in node if isinstance(c.tag, str)]
    if node.tail:
        result["tail"] = node.tail
    return result


def collect_blocks(body, tree):
    return {
        node: {
            "id": f"body:{ordinal:05d}",
            "ordinal": ordinal,
            "kind": local(node.tag),
            "path": tree.getpath(node),
        }
        for ordinal, node in enumerate(body, 1) if isinstance(node.tag, str)
    }


def assigned_block(paragraph, blocks):
    if paragraph in blocks:
        return blocks[paragraph]["id"]
    return next((blocks[ancestor]["id"] for ancestor in paragraph.iterancestors() if ancestor in blocks), None)


def decorative_layout_paragraph(paragraph):
    for sdt in paragraph.iterancestors(W + "sdt"):
        tag=sdt.find(W+"sdtPr/"+W+"tag")
        if tag is None:
            continue
        value=tag.get(W+"val")
        if value in {"ClassicParadoxDiagram","ClassicDetailedTOC","AuthorProofExplanationAppendix"} or (value or "").startswith("AuthorProofExplanationsAtUnitEnd:"):
            return True
        if value=="ClassicHeading3Rule":
            # Keep the actual centered heading paragraph; ignore only the
            # empty side-rule cells used for the native Word ornament.
            text="".join(t.text or "" for t in paragraph.iter(W+"t")).strip()
            if not text:
                return True
    return False


def paragraph_record(paragraph, part, locators, tree, blocks, toc, math_count):
    math_objects, asset_objects = [], []
    texts, positions = [], 0
    bookmarks, links, fields, note_refs = [], [], [], []
    for node in paragraph.iter():
        if node is paragraph or not isinstance(node.tag, str):
            continue
        if node.tag not in VISIBLE_TEXT and node.tag not in LEAVES and node.tag not in {
            M + "oMath", W + "bookmarkStart", W + "hyperlink", W + "instrText",
            W + "footnoteReference", W + "endnoteReference", A + "blip",
        }:
            continue
        if next(node.iterancestors(W + "p"), None) is not paragraph:
            continue
        if node.tag in VISIBLE_TEXT or node.tag in LEAVES:
            value = LEAVES.get(node.tag, node.text or "")
            texts.append(value)
            positions += len(value)
        elif node.tag == M + "oMath":
            math_id = f"{locators[paragraph]}:math:{len(math_objects)+1:02d}"
            math_objects.append(math_id)
            math_count.append({
                "id": math_id,
                "paragraph": locators[paragraph],
                "part": part,
                "path": tree.getpath(node),
                "text_offset": positions,
                "display": next(node.iterancestors(M + "oMathPara"), None) is not None,
                "tree": node_tokens(node),
            })
        elif node.tag == W + "bookmarkStart":
            bookmarks.append(node.get(W + "name"))
        elif node.tag == W + "hyperlink" and node.get(W + "anchor"):
            links.append(node.get(W + "anchor"))
        elif node.tag == W + "instrText":
            fields.append(node.text or "")
        elif node.tag in {W + "footnoteReference", W + "endnoteReference"}:
            note_refs.append({"kind": local(node.tag).removesuffix("Reference"), "id": node.get(W + "id")})
        elif node.tag == A + "blip":
            asset_objects.append({
                "path": tree.getpath(node),
                "embed": node.get(REL + "embed"),
                "link": node.get(REL + "link"),
            })

    parent = next(paragraph.iterancestors(W + "p"), None)
    alternate = next((n for n in paragraph.iterancestors() if n.tag in {MC + "Choice", MC + "Fallback"}), None)
    note = next((n for n in paragraph.iterancestors() if n.tag in {W + "footnote", W + "endnote"}), None)
    role = "body" if part == "word/document.xml" else Path(part).stem.rstrip("0123456789")
    if toc is not None and toc in paragraph.iterancestors(W + "sdt"):
        role = "toc"
    elif (
        toc is not None and not "".join(texts).strip() and paragraph.getparent() is toc.getparent()
        and toc in paragraph.itersiblings(preceding=True)
    ):
        role = "trailing"
    if alternate is not None and alternate.tag == MC + "Fallback":
        role = "compatibility_fallback"
    return {
        "id": locators[paragraph],
        "index": int(locators[paragraph].partition(":")[2]),
        "part": part,
        "path": tree.getpath(paragraph),
        "para_id": paragraph.get(W14 + "paraId"),
        "style": title_text(paragraph),
        "role": role,
        "body_block": assigned_block(paragraph, blocks),
        "parent_paragraph": locators.get(parent),
        "containers": row_context(paragraph, tree),
        "note_id": note.get(W + "id") if note is not None else None,
        "note_type": note.get(W + "type") if note is not None else None,
        "notes": note_refs,
        "assets": asset_objects,
        "bookmarks": bookmarks,
        "hyperlinks": links,
        "field_instructions": fields,
        "math": math_objects,
        "text": "".join(texts),
    }


def fold_with_offsets(text):
    folded, offsets = [], []
    for offset, char in enumerate(text):
        if unicodedata.category(char) in {"Mn", "Me"} or char in "\u0640\u200e\u200f\u061c":
            continue
        folded.append(char.translate(FOLD))
        offsets.append(offset)
    offsets.append(len(text))
    return "".join(folded), offsets


def clean_label(label):
    if label is None:
        return None
    value=label.translate(str.maketrans("−،٫,", "-...")).strip()
    m=re.fullmatch(r"ناقص\s*(\d+)",value)
    if m:return "-"+m.group(1)
    if value=="الانتقال":return "transition"
    return value


def capture_match(match):
    if match is None:
        return None, False
    groups = match.groupdict()
    return clean_label(groups.get("label")), bool(groups.get("star1") or groups.get("star2"))


def chapter_for(paragraph):
    folded, _ = fold_with_offsets(paragraph["text"])
    folded = folded.strip()
    if paragraph["style"] != "Heading1":
        return None
    prefixes = [
        ("الباب الثاني ونصف", "2.5"),
        ("الباب الرابع", "4"),
        ("الباب الثالث", "3"),
        ("الباب الثاني", "2"),
        ("الباب الاول", "1"),
        ("الباب صفر", "0"),
        ("المقدمه", "intro"),
        ("محطه", "interlude"),
    ]
    return next((chapter for prefix, chapter in prefixes if folded.startswith(prefix)), None)


def primary_heading(paragraph):
    if paragraph["style"] is not None and paragraph["style"] not in STYLES:
        return None
    folded, _ = fold_with_offsets(paragraph["text"])
    folded = folded.strip()
    patterns = MAIN_HEADINGS if paragraph["style"] in STYLES else UNSTYLED_HEADINGS
    for kind, pattern in patterns.items():
        match = pattern.match(folded)
        if not match:
            continue
        if kind == "connection" and paragraph["style"] in STYLES:
            # A major connection heading is the standalone unit label.  Local
            # analytic headings such as "الوصل ٣ (عدم الاستلزام): ..." may
            # use Heading3 for visual hierarchy but remain inside the current
            # proof and must never enter the global connection series.
            tail = folded[match.end():].strip()
            if re.sub(r"[:؛،.,؛)\]—–-]+", "", tail).strip():
                continue
        return kind, clean_label(match.groupdict().get("label"))
    return None


def section_part(text):
    folded, _ = fold_with_offsets(text)
    match = re.search(r"القسم\s+(الاول|الثاني|الثالث|الرابع|الخامس|السادس|السابع|الثامن|التاسع|العاشر|\d+)", folded)
    return match[1] if match is not None else None


def units_in(paragraph, suppress_primary=False):
    text = paragraph["text"]
    folded, offsets = fold_with_offsets(text)
    primary = None if suppress_primary else primary_heading(paragraph)
    if primary is not None:
        kind, label = primary
        origin = "heading" if paragraph["style"] in STYLES else "unstyled_heading"
        yield kind, label, False, 0, len(text), origin, None
        return

    found, steps = [], []
    for line_match in re.finditer(r"[^\n]+", folded):
        line = line_match[0]
        step_match = STEP.match(line)
        step = step_match["label"] if step_match is not None else None
        lead = step_match.end() if step_match is not None else 0
        content = line[lead:]
        for kind, pattern in INLINE:
            match = pattern.match(content)
            if not match:
                continue
            label, starred = capture_match(match)
            start = line_match.start() + lead + len(content) - len(content.lstrip())
            if kind == "corollary" and paragraph["containers"] and paragraph["chapter"] == "preface":
                continue
            origin = "inline_marker"
            if kind in {"premise", "definition"} and re.match(r"^[\s\[(]*[مت]\s*\*?\s*\d+", content):
                origin = "short_label"
            found.append((kind, label, starred, start, origin, step))
            break
        for marker in EMBEDDED_MARKER.finditer(line, lead):
            origin = line_match.start() + marker.start()
            if any(entry[3] == origin for entry in found):
                continue
            literal = marker["kind"].removeprefix("ال")
            kind = {
                "رد": "reply", "جواب": "reply", "برهان": "subproof",
                "اعتراض": "objection", "نتيجه": "result",
            }[literal]
            found.append((kind, clean_label(marker["label"]), False, origin, "embedded_marker", step))
        if step is not None:
            steps.append(("numbered_step", step, False, offsets[line_match.start()], offsets[line_match.end()], "step_number", step))

    found.sort(key=lambda item: item[3])
    for i, (kind, label, starred, start, origin, step) in enumerate(found):
        end = found[i + 1][3] if i + 1 < len(found) else len(folded)
        steps.append((kind, label, starred, offsets[start], offsets[end], origin, step))
    yield from sorted(steps, key=lambda item: item[3])
    if paragraph["style"] in STYLES and not found:
        kind = "chapter" if chapter_for(paragraph) is not None else "heading"
        yield kind, None, False, 0, len(text), "heading", None


def build_index(rows):
    sections, units = [], []
    scope, chapter, local_theorem, proof, region = None, "preface", None, None, None
    physical_chapter, dialectical = "preface", False
    chapter_two_continuation = False
    previous = None
    for row in rows:
        if row["role"] != "body":
            if row["role"] == "toc" and scope is not None:
                scope["end"] = previous["id"]
                scope, previous = None, None
            continue
        chapter_heading = chapter_for(row)
        if row.get("para_id") == CHAPTER_TWO_CONTINUATION_PID:
            chapter_two_continuation = True
        primary = primary_heading(row)
        local_prophecy_connection = bool(
            primary is not None
            and primary[0] == "connection"
            and physical_chapter == "3"
            and dialectical
            and not chapter_two_continuation
        )
        if local_prophecy_connection:
            primary = None
        if scope is None or chapter_heading is not None or primary is not None:
            if scope is not None:
                scope["end"] = previous["id"]
            if chapter_heading is not None:
                chapter = physical_chapter = chapter_heading
                dialectical = False
            kind, label = primary or ("chapter_segment", None)
            if kind == "dialectical_appendix":
                dialectical = True
            if kind == "connection" and (
                physical_chapter == "2.5"
                or (physical_chapter == "3" and chapter_two_continuation)
            ):
                chapter = "2"
                dialectical = False
            scope = {
                "id": f"scope:{row['id']}",
                "kind": kind,
                "chapter": chapter,
                "physical_chapter": physical_chapter,
                "dialectical": dialectical,
                "label": label,
                "part_label": section_part(row["text"]) if primary else None,
                "heading": row["text"],
                "start": row["id"],
                "end": row["id"],
            }
            sections.append(scope)
            local_theorem, proof, region = None, None, None
        row["chapter"] = chapter
        row["physical_chapter"] = physical_chapter
        row["dialectical"] = dialectical
        row["scope"] = scope["id"]
        for local_index, item in enumerate(
            units_in(row, suppress_primary=local_prophecy_connection), 1
        ):
            kind, label, starred, start, end, origin, step = item
            unit_id = f"unit:{row['id']}:{local_index:02d}"
            if kind in {"subtheorem", "local_proposition", "corollary"}:
                local_theorem, proof, region = unit_id, None, "claim"
            if kind == "subproof":
                proof, region = unit_id, "proof"
            if kind in {"premises_heading", "definitions_heading", "objection", "reply"}:
                region = kind
            if origin == "short_label" and kind == "definition" and not starred and region != "definitions_heading":
                following = row["text"][start:end]
                if not re.match(r"^[\s\[(]*ت\s*[0-9٠-٩۰-۹]+[.)\]：:]", following):
                    kind = "definition_label_candidate"
            if origin == "short_label" and kind == "premise" and region not in {"premises_heading", "definitions_heading"}:
                following = row["text"][start:end]
                if step is not None and not re.match(r"^[\s\[(]*م\s*[0-9٠-٩۰-۹]+[.)\]：:]", following):
                    kind = "premise_label_candidate"
            units.append({
                "id": unit_id,
                "kind": kind,
                "label": label,
                "starred": starred,
                "chapter": chapter,
                "dialectical": dialectical,
                "scope": scope["id"],
                "subscope": local_theorem if local_theorem != unit_id else None,
                "proof": proof if proof != unit_id else None,
                "region": region,
                "start": row["id"],
                "end": row["id"],
                "start_offset": start,
                "end_offset": end,
                "heading": row["text"][start:end],
                "origin": origin,
                "step": step,
            })
        previous = row
    if scope is not None and previous is not None:
        scope["end"] = previous["id"]
    return sections, units


def link_pages(rows):
    ids_by_bookmark = {
        bookmark: row["id"]
        for row in rows if row["role"] == "body"
        for bookmark in row["bookmarks"] if bookmark
    }
    index = {}
    answers = []
    for row in rows:
        if row["role"] != "toc" or not row["style"] or row["style"] == "TOCHeading":
            continue
        anchors = [link for link in row["hyperlinks"] if link.startswith("_Toc")]
        if not anchors:
            continue
        title, sep, raw_page = row["text"].rpartition("\t")
        dest = ids_by_bookmark.get(anchors[0])
        page = int(raw_page.strip()) if sep and raw_page.strip().isdigit() else None
        answer = {
            "toc": row["id"],
            "bookmark": anchors[0],
            "target": dest,
            "title": title.strip(),
            "page": page,
        }
        answers.append(answer)
        if dest and page is not None:
            index[dest] = page
    previous = None
    for row in rows:
        if row["role"] != "body":
            continue
        page = index.get(row["id"])
        if page is not None:
            row["toc_page"] = page
            previous = {"heading": row["id"], "page": page}
        row["previous_toc_anchor"] = previous
    return answers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    rows, math, body_blocks, inventory = [], [], {}, []
    with ZipFile(args.source) as archive:
        if bad := archive.testzip():
            raise SystemExit(f"Corrupt source entry: {bad}")
        for item in archive.infolist():
            inventory.append({"name": item.filename, "bytes": item.file_size, "crc32": f"{item.CRC:08x}"})
        parts = sorted((part for part in archive.namelist() if PART_NAME.match(part)), key=lambda p: (p != "word/document.xml", p))
        for part in parts:
            root = parse(archive, part)
            tree = root.getroottree()
            paragraphs = [p for p in root.iter(W + "p") if not decorative_layout_paragraph(p)]
            prefix = Path(part).stem
            locators = {p: f"{prefix}:{i:05d}" for i, p in enumerate(paragraphs, 1)}
            if part == "word/document.xml":
                body_blocks = collect_blocks(root.find(W + "body"), tree)
            toc = next((
                sdt for sdt in root.iter(W + "sdt")
                if any(re.search(r"\bTOC\b", instruction.text or "") for instruction in sdt.iter(W + "instrText"))
            ), None)
            for p in paragraphs:
                rows.append(paragraph_record(p, part, locators, tree, body_blocks, toc, math))
        app = parse(archive, "docProps/app.xml")
        word_metadata = {local(node.tag): node.text for node in app if isinstance(node.tag, str)}
    sections, units = build_index(rows)
    pages = link_pages(rows)
    body_blocks_cpu = list(body_blocks.values())
    block_ids = {block["id"]: block for block in body_blocks_cpu}
    for block in body_blocks_cpu:
        block["paragraphs"] = []
    for row in rows:
        if row["body_block"]:
            block_ids[row["body_block"]]["paragraphs"].append(row["id"])
    for name, items in {
        "paragraphs.jsonl": rows, "math.jsonl": math, "blocks.jsonl": body_blocks_cpu,
        "sections.jsonl": sections, "units.jsonl": units, "toc.jsonl": pages,
    }.items():
        with output_lines(args.output, name) as stream:
            for item in items:
                json_line(stream, item)
    with args.source.open("rb") as stream:
        source_hash = hashlib.file_digest(stream, "sha256").hexdigest()
    manifest = {
        "source_sha256": source_hash,
        "word_metadata": word_metadata,
        "parts": inventory,
        "paragraphs_by_part": dict(Counter(row["part"] for row in rows)),
        "paragraphs_by_role": dict(Counter(row["role"] for row in rows)),
        "unit_counts": dict(Counter(row["kind"] for row in units)),
        "major_sections": len(sections),
        "body_blocks": len(body_blocks_cpu),
        "math_objects": len(math),
        "toc_records": len(pages),
        "toc_resolved": sum(row["target"] is not None for row in pages),
        "toc_printed_page_labels": sum(row["page"] is not None for row in pages),
    }
    with output_lines(args.output, "manifest.json") as stream:
        stream.write(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
