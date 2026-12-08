#!/usr/bin/env python3
"""Build a source-anchored reference graph. Resolution is not proof validation."""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import unicodedata


DIGITS = r"-?[0-9]+(?:[.،,][0-9]+)?"
INTEGER = r"[0-9]+"
END_LABEL = r"(?!\w|\.[0-9])"
ORDINALS = {
    "صفر": "0", "الاول": "1", "الاولي": "1", "الثاني": "2",
    "الثانيه": "2", "الثالث": "3", "الثالثه": "3",
    "الرابع": "4", "الرابعه": "4", "الخامس": "5",
    "الخامسه": "5", "السادس": "6", "السادسه": "6",
    "السابع": "7", "السابعه": "7", "الثامن": "8",
    "الثامنه": "8", "التاسع": "9", "التاسعه": "9",
    "العاشر": "10", "العاشره": "10",
}
ORDINAL = "|".join(sorted(ORDINALS, key=len, reverse=True))
LABEL = rf"(?:{DIGITS}|{ORDINAL})"
SPACE = r"[ \t\u00a0]+"
PREFIX = r"(?<!\w)[وفبلك]?"
CUE = re.compile(
    r"بالاستناد(?:\s+الصريح)?(?:\s+|ا)الي|"
    r"بالرجوع\s+الي|اعتمادا\s+علي|بناء\s+علي|بمقتضي|بموجب|"
    r"مستندا?\s+الي|بمقتضي|"
    r"(?:كما|قد)\s+(?:ثبت|اثبت|برهن|بين|تقدم)|"
    r"(?:مما|ما)\s+ثبت|(?:ثبت|يثبت)\s+(?:في|من)|"
    r"(?:يخالف|يناقض)\s+(?:المسلم[هه]|[م]\s*\d)"
)
REFERENTIAL_WORD = re.compile(
    r"(?:بالاستناد|بالاعتماد|بالرجوع|بناء\s+علي|بمقتضي|يخالف)"
)
UNLINKED_CUE = re.compile(
    r"بالاستناد(?:\s+[ء-ي]+)?\s+(?:الي|علي)|بالرجوع\s+الي"
)
PART_RE = re.compile(rf"{PREFIX}القسم\s+(?P<label>{LABEL})(?!\w)")
CHAP_RE = re.compile(rf"{PREFIX}الباب\s+(?P<label>{LABEL})(?!\w)")
MAJOR_RE = {
    "preliminary": re.compile(rf"{PREFIX}قبل(?:ي|يه)\s*(?P<label>(?:ناقص\s*[0-9]+|الانتقال|{DIGITS}))(?!\w)"),
    "proposition": re.compile(rf"{PREFIX}(?:القضيه|قضيه|لقضيه)\s*(?P<label>{DIGITS}){END_LABEL}"),
    "connection": re.compile(rf"{PREFIX}(?:الوصل|وصل|لوصل)\s*(?:/\s*(?:المبرهنه|مبرهنه)\s*)?(?P<label>{DIGITS}){END_LABEL}"),
    "paradox": re.compile(rf"{PREFIX}(?:التناقض|البارادوكس)\s+(?P<label>{LABEL})(?!\w)"),
    "dialectical_argument": re.compile(rf"{PREFIX}(?:الزام|الالزام)\s+(?P<label>{DIGITS})(?!\w)"),
}
MINOR_RE = {
    "theorem": re.compile(rf"{PREFIX}(?:المبرهنه|مبرهنه)\s+(?:التمهيديه\s+)?(?P<label>د?{LABEL}){END_LABEL}"),
    "definition": re.compile(rf"{PREFIX}(?:التعريف|تعريف)(?:\s+اخر\s+لنسميه\s+التعريف)?\s*\(?\s*(?P<label>{LABEL}){END_LABEL}\)?\*?"),
    "axiom": re.compile(rf"{PREFIX}(?:المسلمه|مسلمه)\s*\(?\s*(?P<label>{LABEL}){END_LABEL}\)?"),
    "corollary": re.compile(rf"{PREFIX}(?:(?:الفصل|فصل)\s*/\s*)?(?:اللازمه|لازمه|الفصل|فصل)(?:\s+التعريف)?\s*\(?\s*(?P<label>{LABEL})(?![\w.])\)?"),
    "result": re.compile(rf"{PREFIX}(?:النتيجه|نتيجه)\s*\(?\s*(?P<label>{LABEL})(?![\w.])\)?"),
}
SHORT_RE = re.compile(rf"{PREFIX}(?P<letter>[متق])\s*(?P<label>(?:صفر\s+)?{DIGITS}){END_LABEL}\*?")
STEP_RE = re.compile(rf"{PREFIX}(?P<word>الخطو(?:ه|ات|تين|تان)|خطو(?:ه|ات|تين|تان))\s*(?:رقم\s*)?\(?\s*(?P<label>{INTEGER}){END_LABEL}\)?")
STEP_DECL = re.compile(r"^\s*\(?(?P<label>[0-9]{1,3})(?:(?:[.)،:–-](?![0-9])\s*)|\s+)(?=\S)")
PROOF_HEADING = re.compile(
    r"^(?:\(?برهان\s*(?:الخلف\)?|[\w ]{0,100}:)|البرهان(?:[ :؛،]|$)|"
    r"برهانه(?:[ :؛،]|$)|برهانها(?:[ :؛،]|$)|"
    r"اثبات\s+(?:انضباط|لزوم|الانضباط)|اثباتها\s*:)"
)
SCOPE_RESET = re.compile(r"^(?:القسم|الطريق|المسلك|الفرع|الجزء)\s+(?:[0-9]|[ء-ي])")
DIALECTIC = re.compile(r"^(?:\(?ال?اعتراض|\(?اعتراض|\(?ال?التباس|\(?التباس|اشاره|تنبيه|ملحوظه|تنويه)")
REPLY = re.compile(r"(?:الجواب|جوابه|جواب|الرد|ورده|الاجابه)\s*[:：]?")
PROSPECT = re.compile(r"(?:سنبرهن|سيبرهن|سنثبت|سيثبت|سنخصص|سنناقش|سنعالج|سنوضح|سنذكر|سناتي|سنري|سنبين|سياتي)(?:هما|ها|هم|ه)?\b")
SHORT_KINDS = {"م": "short_axiom", "ت": "short_definition", "ق": "short_proposition"}


def normalize(text: str) -> tuple[str, list[int]]:
    chars: list[str] = []
    offsets: list[int] = []
    repl = {"أ": "ا", "إ": "ا", "آ": "ا", "ٱ": "ا", "ة": "ه", "ى": "ي",
            "−": "-", "–": "-", "—": "-", "٫": ".", "٬": "،"}
    for index, char in enumerate(text):
        if unicodedata.combining(char) or unicodedata.category(char) == "Cf" or char == "ـ":
            continue
        if char.isdecimal():
            char = str(unicodedata.decimal(char))
        chars.append(repl.get(char, char))
        offsets.append(index)
    return "".join(chars), offsets


def label(value: str) -> str:
    value=value.strip()
    m=re.fullmatch(r"ناقص\s*([0-9]+)",value)
    if m:return "-"+m.group(1)
    if value=="الانتقال":return "transition"
    return ORDINALS.get(value, value.replace("،", ".").replace(",", "."))


def row_id(number: int) -> str:
    return f"document:{number:05d}"


@dataclass
class Line:
    paragraph: dict
    chapter: str
    offset: int
    text: str
    normalized: str
    offsets: list[int]
    scope: str = ""
    block: int = 0
    section: str = ""
    node: str = ""
    exclusions: list[tuple[int, int]] = field(default_factory=list)
    role: str = "main"
    proof_region: str = "main"

    @property
    def index(self) -> int:
        return self.paragraph["index"]

    @property
    def key(self) -> str:
        return self.paragraph["id"] if self.offset == 0 else f"{self.paragraph['id']}@{self.offset}"

    def raw_span(self, start: int, end: int) -> tuple[list[int], str]:
        lo = self.offsets[start]
        hi = self.offsets[end-1] + 1
        while hi < len(self.text) and unicodedata.combining(self.text[hi]):
            hi += 1
        return [self.offset + lo, self.offset + hi], self.text[lo:hi]


@dataclass
class Reference:
    kind: str
    label: str
    start: int
    end: int
    scope_ref: Reference | None = None
    section: str | None = None
    chapter: str | None = None
    range_from: str | None = None
    series_of: Reference | None = None
    proof_region: str | None = None


class Graph:
    def __init__(self) -> None:
        self.lines: list[Line] = []
        self.nodes: dict[str, dict] = {}
        self.major: dict[tuple[str, str], list[str]] = defaultdict(list)
        self.catalogue: dict[tuple[str, str, str], list[str]] = defaultdict(list)
        self.locals: dict[tuple[str, str, str], list[str]] = defaultdict(list)
        self.steps: dict[tuple[str, str], list[str]] = defaultdict(list)
        self.references: list[dict] = []
        self.uncaptured: list[dict] = []
        self.source_exclusions: Counter = Counter()
        self.corpus_units: dict[tuple[str, int], list[str]] = defaultdict(list)
        self.canonical_chapter_numbering = False
        self.dialectical_chapter = "2.5"
        self.presentation_chapter = "3"

    def add_node(self, line: Line, kind: str, value: str | None = None, *,
                 scope: str | None = None, suffix: bool = False) -> str:
        ident = line.key if not suffix else f"{line.key}/{kind}:{value}"
        if ident in self.nodes:
            suffix_id = 2
            while f"{ident}#{suffix_id}" in self.nodes:
                suffix_id += 1
            ident = f"{ident}#{suffix_id}"
        self.nodes[ident] = {
            "id": ident, "kind": kind, "label": value,
            "paragraph": line.paragraph["id"], "word_para_id": line.paragraph["para_id"],
            "source_part": line.paragraph["part"], "source_xpath": line.paragraph["path"],
            "paragraph_index": line.index, "line_offset": line.offset,
            "chapter": line.chapter, "scope": scope or line.scope or ident,
            "corpus_scope": line.paragraph.get("scope"),
            "corpus_units": self.corpus_units.get((line.paragraph["id"], line.offset), []),
            "proof_block": line.block, "section": line.section, "role": line.role,
            "proof_region": line.proof_region,
        }
        line.node = line.node or ident
        return ident

    def add_major(self, line: Line, kind: str, value: str, section: str | None = None,
                  *, register: bool = True) -> str:
        line.section = section or ""
        ident = self.add_node(line, kind, value, scope=line.key)
        if register:
            key = (kind, value) if not section else (kind, f"{value}/section:{section}")
            self.major[key].append(ident)
        return ident

    def load_lines(self, path: Path) -> None:
        # The canonical numbering pass renames historical chapter 2.5 to 3
        # and historical chapter 3 to 4. Detect the numbering layer from the
        # presence of the chapter-four heading so the dependency builder gives
        # both the legacy and canonical book the same semantic chapter roles.
        self.canonical_chapter_numbering = False
        for probe in path.open(encoding="utf-8"):
            item = json.loads(probe)
            if item.get("part") == "word/document.xml" and item.get("style") == "Heading1":
                if normalize(item.get("text") or "")[0].strip().startswith("الباب الرابع"):
                    self.canonical_chapter_numbering = True
                    break
        self.dialectical_chapter = "3" if self.canonical_chapter_numbering else "2.5"
        self.presentation_chapter = "4" if self.canonical_chapter_numbering else "3"
        chapter = "preface"
        for raw in path.open(encoding="utf-8"):
            p = json.loads(raw)
            if p["part"] != "word/document.xml":
                self.source_exclusions[f"auxiliary:{p['part']}"] += 1
                chapter_for_paragraph = "auxiliary"
            elif p.get("role") == "compatibility_fallback":
                self.source_exclusions["compatibility_fallback"] += 1
                continue
            elif p.get("role") == "toc" or p["style"] in {"TOCHeading", "TOC1", "TOC2", "TOC3"} or "/w:sdt" in p["path"] and p["index"] >= 23920:
                self.source_exclusions["toc"] += 1
                continue
            else:
                chapter_for_paragraph = chapter
            if p["style"] == "Heading1" and chapter_for_paragraph != "auxiliary":
                title = normalize(p["text"])[0].strip()
                if title.startswith("المقدمه"):
                    chapter = "introduction"
                elif title.startswith("الباب صفر"):
                    chapter = "0"
                elif title.startswith("الباب الاول"):
                    chapter = "1"
                elif title.startswith("الباب الثاني ونصف"):
                    chapter = "2.5"
                elif title.startswith("الباب الرابع"):
                    chapter = "4"
                elif title.startswith("الباب الثالث"):
                    chapter = "3"
                elif title.startswith("الباب الثاني"):
                    chapter = "2"
                chapter_for_paragraph = chapter
            if p["style"] == "Heading3" and chapter == self.dialectical_chapter and MAJOR_RE["connection"].match(normalize(p["text"])[0].strip()):
                chapter = chapter_for_paragraph = "2"
            offset = 0
            for raw_line in p["text"].splitlines(keepends=True):
                text = raw_line.rstrip("\r\n")
                norm, offsets = normalize(text)
                if norm.strip():
                    self.lines.append(Line(p, chapter_for_paragraph, offset, text, norm, offsets))
                offset += len(raw_line)

    def identify_nodes(self) -> None:
        scope = ""
        chapter = ""
        block = 0
        section = ""
        step_number: int | None = None
        last_scope_kind = ""
        proof_region = "main"
        for line in self.lines:
            norm = line.normalized
            first = len(norm) - len(norm.lstrip())
            text = norm.strip()
            if line.chapter != chapter:
                chapter = line.chapter
                scope, section, step_number, block = "", "", None, 0
                last_scope_kind = ""
                proof_region = "main"
            line.scope = scope
            line.section = section
            line.block = block
            match: re.Match | None = None
            new_scope_kind, new_scope_label, sub = "", "", None
            has_heading = line.paragraph["style"] == "Heading3" or bool(re.match(
                rf"^(?:(?:القضيه|قضيه)\s+{DIGITS}\s*(?:/\s*|[-–]\s*|\s+)"
                rf"(?:تابعه\s+مباشره|لازمه)\s+للقضيه\s+{DIGITS}\s*$|"
                rf"الوصل\s*/\s*المبرهنه\s+{DIGITS}\s*$)",
                text,
            ))
            if has_heading and chapter not in {"preface", "introduction", self.presentation_chapter, "auxiliary"}:
                for kind, prefix in MAJOR_RE.items():
                    match = prefix.match(norm, first)
                    if match:
                        new_scope_kind = kind
                        new_scope_label = label(match["label"])
                        sub_match = PART_RE.search(norm, match.end())
                        sub = label(sub_match["label"]) if sub_match else None
                        break
            if new_scope_kind:
                block, step_number, proof_region = 0, None, "main"
                line.block = block
                scope = self.add_major(line, new_scope_kind, new_scope_label, sub)
                line.scope = scope
                section = line.section
                last_scope_kind = new_scope_kind
                if match:
                    line.exclusions.append((match.start(), match.end()))
                continue
            if not scope:
                scope = self.add_major(line, "chapter_start", chapter, register=False)
                line.scope = scope

            if line.paragraph["style"] == "Heading3" and re.match(r"^(?:اشاره|اعتراض)(?:\s|$)", text):
                proof_region = line.key
                block += 1
                step_number = None
            line.proof_region = proof_region
            if DIALECTIC.match(text):
                line.role = "dialectic_or_commentary"
            elif proof_region != "main":
                line.role = "subordinate_discussion"
            if declaration := STEP_DECL.match(norm):
                position = int(declaration["label"])
                if step_number is not None and position <= step_number:
                    block += 1
                line.block = block
                self.steps[(scope, str(position))].append(self.add_node(line, "step", str(position)))
                line.exclusions.append((declaration.start("label"), declaration.end("label")))
                step_number = position
                continue

            if SCOPE_RESET.match(text):
                marked_section = PART_RE.match(norm, first)
                if marked_section:
                    section = label(marked_section["label"])
                    line.section = section
                block += 1
                line.block = block
                step_number = None
            elif PROOF_HEADING.match(text):
                block += 1
                line.block = block
                step_number = None
            if (late := re.match(r"تعريف اخر لنسميه التعريف\s*(?P<label>[0-9]+)", text)):
                match = late
                kind = "definition"
                absolute = first + match.start()
                end = first + match.end()
            else:
                match = None
                for kind, pat in MINOR_RE.items():
                    candidate = pat.match(norm, first)
                    if candidate and self.is_declaration(line, kind, candidate):
                        match = candidate
                        break
                absolute, end = (match.start(), match.end()) if match else (0, 0)
            if match:
                value = label(match["label"])
                if kind == "definition" and (
                    chapter == "1" and 2987 <= line.index <= 3260
                    or chapter == "2" and line.paragraph["style"] == "Heading3"
                ) or kind == "axiom" and chapter == "1" and 3303 <= line.index <= 3331:
                    # Global definitions and global axioms have their own proof
                    # step namespace while remaining in the chapter catalogue.
                    block, step_number = 0, None
                    line.block = block
                    scope = self.add_major(line, kind, value, register=False)
                    line.scope = scope
                    last_scope_kind = kind
                    self.catalogue[(chapter, kind, value)].append(scope)
                    self.locals[(scope, kind, value)].append(scope)
                else:
                    if kind in {"theorem", "definition"} and chapter == "0":
                        block += 1
                        step_number = None
                        line.block = block
                    ident = self.add_node(line, kind, value)
                    self.locals[(scope, kind, value)].append(ident)
                line.exclusions.append((absolute, end))
            elif (short := SHORT_RE.match(norm, first)) and self.is_declaration(line, SHORT_KINDS[short["letter"]], short):
                value = label(short["label"])
                kind = SHORT_KINDS[short["letter"]]
                ident = self.add_node(line, kind, value)
                self.locals[(scope, kind, value)].append(ident)
                line.exclusions.append((short.start(), short.end()))
                continuation = re.match(r"\s+و(?=\s*[متق]\s*[0-9])", norm[short.end():])
                if continuation:
                    secondary = SHORT_RE.match(norm, short.end() + continuation.end())
                    if secondary and SHORT_KINDS[secondary["letter"]] == kind and norm[secondary.end():].lstrip().startswith(":"):
                        other_value = label(secondary["label"])
                        other_id = self.add_node(line, kind, other_value, suffix=True)
                        self.locals[(scope, kind, other_value)].append(other_id)
                        line.exclusions.append((secondary.start(), secondary.end()))
            elif chapter == "0" and (special := re.match(
                r"^\s*القضيه\s+صفر\s+(?P<label>[0-9]+)\s*:", norm
            )):
                value = f"صفر {special['label']}"
                ident = self.add_node(line, "short_proposition", value)
                self.locals[(scope, "short_proposition", value)].append(ident)
                line.exclusions.append((special.start(), special.end()))
            elif last_scope_kind == "preliminary" and chapter == "0" and (special := re.match(
                r"^\s*التعريف\s+(?P<label>[ء-ي]{1,3})\*\s*:", norm
            )):
                ident = self.add_node(line, "symbolic_definition", special["label"])
                self.locals[(scope, "symbolic_definition", special["label"])].append(ident)
                line.exclusions.append((special.start(), special.end()))
            if line.node:
                continue
            self.add_node(line, "paragraph")

    def is_declaration(self, line: Line, kind: str, match: re.Match) -> bool:
        rest = line.normalized[match.end():].lstrip()
        if line.paragraph["style"] in {"Heading3", "Heading2"}:
            return True
        if not rest or rest.startswith((":", "：", "-", "–", " هو", " هي")):
            return True
        if kind == "axiom" and line.chapter == "1" and 3303 <= line.index <= 3331:
            return True
        if kind in {"short_axiom", "short_definition", "short_proposition"}:
            return not rest.startswith(("من ", "في ", "،", ")", "الذي ", "التي "))
        if kind in {"definition", "axiom"} and (
            line.normalized.lstrip().startswith(("تعريف ", "مسلمه ")) or
            line.chapter == self.dialectical_chapter
        ):
            return not rest.startswith(("من ", "في ", "و", "،", ")"))
        return False

    @staticmethod
    def _active(span: tuple[int, int], line: Line) -> bool:
        start, end = span
        return not any(start < right and left < end for left, right in line.exclusions)

    def extract(self, line: Line) -> list[Reference]:
        text = line.normalized
        refs: list[Reference] = []
        occupied: list[tuple[int, int]] = []
        for kind, pat in [*MAJOR_RE.items(), *MINOR_RE.items()]:
            for m in pat.finditer(text):
                if not self._active(m.span(), line) or any(m.start() < right and left < m.end() for left, right in occupied):
                    continue
                ref = Reference(kind, label(m["label"]), m.start(), m.end())
                part = PART_RE.match(text, self._next_space(text, m.end()))
                if part and kind == "proposition":
                    ref.section = label(part["label"])
                    ref.end = part.end()
                refs.append(ref)
                occupied.append((ref.start, ref.end))
        for m in re.finditer(rf"{PREFIX}القضيه\s+صفر\s+(?P<label>[0-9]+)(?!\w)", text):
            if self._active(m.span(), line):
                refs.append(Reference("short_proposition", f"صفر {m['label']}", m.start(), m.end()))
        for m in SHORT_RE.finditer(text):
            if not self._active(m.span(), line) or any(m.start() < right and left < m.end() for left, right in occupied):
                continue
            refs.append(Reference(SHORT_KINDS[m["letter"]], label(m["label"]), m.start(), m.end()))
        for m in STEP_RE.finditer(text):
            if not self._active(m.span(), line):
                continue
            series = Reference("step", m["label"], m.start(), m.end())
            refs.append(series)
            # A cited range/list belongs to this same step reference. Keep one
            # location for each explicitly enumerated or bounded address.
            pos = m.end()
            for _ in range(40):
                tail = re.match(r"\s*(?P<sep>الي|حتي|[-–]|[،,؛]|و)\s*\(?\s*(?P<num>[0-9]{1,3})(?![\w.])\)?", text[pos:])
                if not tail:
                    break
                old = refs[-1]
                endpoint = tail["num"]
                end = pos + tail.end()
                if tail["sep"] in {"الي", "حتي", "-", "–"} and int(endpoint) >= int(old.label):
                    if int(endpoint) - int(old.label) <= 500:
                        refs.append(Reference("step_range", endpoint, old.start, end, range_from=old.label, series_of=series))
                else:
                    refs.append(Reference("step", endpoint, pos + tail.start("num"), end, series_of=series))
                pos = end
        refs.sort(key=lambda ref: (ref.start, -ref.end))
        self.attach_qualifiers(line, refs)
        return refs

    @staticmethod
    def _next_space(text: str, pos: int) -> int:
        while pos < len(text) and text[pos].isspace():
            pos += 1
        return pos

    def attach_qualifiers(self, line: Line, refs: list[Reference]) -> None:
        text = line.normalized
        previous: Reference | None = None
        current_context: Reference | None = None
        for ref in refs:
            if ref.series_of is not None:
                continue
            if current_context and ref.start >= current_context.end and re.search(r"[()؛.\n]", text[current_context.end:ref.start]):
                current_context = None
            gap = text[previous.end:ref.start] if previous else ""
            chapter_match = [m for m in CHAP_RE.finditer(text, 0, ref.start)
                             if re.fullmatch(r"[\s،,:]*", text[m.end():ref.start])]
            if chapter_match:
                ref.chapter = label(chapter_match[-1]["label"])
            closely_related = previous is not None and re.fullmatch(
                rf"[\s،,:]*(?:القسم\s+(?:{LABEL})\s*)?", gap
            )
            if ref.kind in MAJOR_RE or ref.kind == "short_proposition":
                current_context = ref
            elif closely_related and current_context:
                if ref.kind in {"theorem", "definition", "axiom", "corollary", "step", "step_range", "short_definition", "short_axiom", "short_proposition"}:
                    ref.scope_ref = current_context
                    qualifier = PART_RE.search(gap)
                    if qualifier:
                        ref.section = label(qualifier["label"])
                    if ref.kind in {"theorem", "definition", "axiom"}:
                        current_context = ref
            tail_end = max((n.end for n in refs if n.series_of is ref), default=ref.end)
            if ref.kind == "step":
                section_link = re.match(r"\s+(?:من|في)\s+", text[tail_end:])
                if section_link and (part := PART_RE.match(text, tail_end + section_link.end())):
                    ref.section = label(part["label"])
                    tail_end = part.end()
            if not ref.scope_ref and ref.kind in {"step", "corollary", "short_axiom", "short_definition", "short_proposition"}:
                following = [n for n in refs if n.start >= ref.end and n.kind in {"definition", "theorem", *MAJOR_RE}]
                gap_after = text[tail_end:following[0].start] if following else ""
                if following and re.fullmatch(r"\s*(?:من|في)\s+(?:(?:ال)?برهان(?:\s+(?:الاصلي|الاول))?\s+)?(?:ل)?", gap_after):
                    ref.scope_ref = following[0]
                    if re.search(r"الاصلي|الاول", gap_after):
                        ref.proof_region = "main"
            if ref.scope_ref and ref.kind == "step" and re.search(
                r"(?:البرهان|برهان)\s+(?:الاصلي|الاول)", text[max(0, ref.scope_ref.start - 30):ref.start]
            ):
                ref.proof_region = "main"
            previous = ref
        for ref in refs:
            if ref.series_of is not None:
                ref.scope_ref = ref.series_of.scope_ref
                ref.section = ref.series_of.section
                ref.chapter = ref.series_of.chapter
                ref.proof_region = ref.series_of.proof_region

    def modes(self, line: Line, ref: Reference) -> tuple[str, str]:
        text = line.normalized
        left = max(text.rfind("(", 0, ref.start), text.rfind("؛", 0, ref.start), text.rfind(".", 0, ref.start))
        right = text.find(")", ref.start)
        context = text[left + 1:ref.start + 18]
        raw_prefix = text[max(0, ref.start - 90):ref.start + 12]
        in_parenthesis = left >= 0 and text[left] == "(" and right >= ref.end
        if ref.scope_ref or CUE.search(context) or CUE.search(raw_prefix):
            mode = "declared_citation"
        elif in_parenthesis and (
            re.fullmatch(r"\s*(?:(?:من|راجع|بعد|انظر)\s+)?", text[left + 1:ref.start])
            or self.nodes[line.node]["kind"] in {"step", "short_axiom", "short_definition", "definition", "axiom"}
        ):
            mode = "parenthetical_label"
        else:
            mode = "textual_mention"
        previous_boundary = max(left, text.rfind(")", 0, ref.start), text.rfind("،", 0, ref.start))
        clause = text[previous_boundary + 1:ref.start]
        prospective_matches = list(PROSPECT.finditer(clause))
        if prospective_matches and not REFERENTIAL_WORD.search(clause[prospective_matches[-1].end():]):
            mode = "prospective_note"
        role = line.role
        if role == "dialectic_or_commentary" and REPLY.search(text[:ref.start]):
            role = "reply"
        if line.chapter in {"preface", "introduction", self.presentation_chapter, "auxiliary"}:
            role = "paratext_or_presentation"
        elif self.nodes[line.node]["kind"] == "step" and line.offset == 0 and re.match(
            r"^\s*\(?[0-9]+[\s.)-]+(?:ملحوظه|تنبيه|تنويه|اشاره)\b", text
        ):
            role = "numbered_comment"
        elif line.chapter == self.dialectical_chapter and self.nodes[line.scope]["kind"] == "dialectical_argument":
            role = "dialectical_appendix"
        return mode, role

    def candidates(self, line: Line, ref: Reference, done: set[int] | None = None) -> tuple[list[str], str]:
        if done is None:
            done = set()
        if id(ref) in done:
            return [], "recursive_qualifier"
        done = done | {id(ref)}
        context = [line.scope]
        if ref.scope_ref:
            context, _ = self.candidates(line, ref.scope_ref, done)
            if not context:
                return [], "unresolved_qualifier"
        value = ref.label
        kind = ref.kind
        if kind in MAJOR_RE:
            key = f"{value}/section:{ref.section}" if ref.section else value
            hits = self.major.get((kind, key), [])
            if hits:
                return hits, "named_unit"
            if ref.section and self.major.get((kind, value)):
                return [], "section_not_independently_indexed"
            return [], "named_unit_not_found"
        if kind in {"step", "step_range"}:
            if kind == "step_range":
                values = [str(n) for n in range(int(ref.range_from), int(value) + 1)]
            else:
                values = [value]
            answers = []
            for current in values:
                pool = []
                for item in context:
                    target = self.nodes[item]
                    scope = target["scope"]
                    group = line.block if not ref.scope_ref else target["proof_block"]
                    available = self.filter_section(self.steps.get((scope, current), []), ref)
                    if ref.proof_region is not None:
                        available = [hit for hit in available if self.nodes[hit]["proof_region"] == ref.proof_region]
                    elif not ref.scope_ref:
                        peers = [hit for hit in available if self.nodes[hit]["proof_region"] == line.proof_region]
                        available = peers or available
                    local = [hit for hit in available if self.nodes[hit]["proof_block"] == group]
                    if ref.scope_ref and target["kind"] in {"definition", "theorem", "axiom"}:
                        # The declaration can be immediately followed by a proof
                        # heading that starts the sequence in the following block.
                        near = [hit for hit in available if self.nodes[hit]["proof_block"] == group + 1]
                        local = local or near
                    pool.extend(local if local else available)
                answers.append(list(dict.fromkeys(pool)))
            if kind == "step" and answers[0]:
                return answers[0], "step_address"
            if kind == "step_range":
                if any(len(xs) != 1 for xs in answers):
                    return [x for subset in answers for x in subset], "range_members_missing_or_ambiguous"
                unique = [xs[0] for xs in answers]
                blocks = {(self.nodes[x]["scope"], self.nodes[x]["proof_block"]) for x in unique}
                if len(blocks) > 1:
                    return unique, "range_crosses_proof_blocks"
                return unique, "step_range_address"
            return [], "step_not_found"
        if kind == "short_proposition":
            if ref.scope_ref or self.locals.get((line.scope, kind, value)):
                return [x for s in context for x in self.locals.get((self.nodes[s]["scope"], kind, value), [])], "local_shorthand"
            if "." in value and line.chapter in {"1", "2", self.dialectical_chapter}:
                return self.major.get(("proposition", value), []), "decimal_proposition_shorthand"
            return self.major.get(("proposition", value), []), "unqualified_proposition_shorthand"
        if kind in {"short_axiom", "short_definition"}:
            long_kind = {"short_axiom": "axiom", "short_definition": "definition"}[kind]
            pool = [x for s in context for k in (kind, long_kind)
                    for x in self.locals.get((self.nodes[s]["scope"], k, value), [])]
            scoped_pool = self.filter_section(pool, ref)
            if not scoped_pool and not ref.scope_ref and line.chapter == "1":
                source = self.nodes[line.scope]
                if source["kind"] == "proposition" and source["section"]:
                    # Sectioned propositions inherit local shorthand declarations
                    # from their preceding sections by proposition identity.
                    # Use the current family label rather than the historical
                    # literal 23 so canonical renumbering (23 -> 34) preserves
                    # exactly the same resolution semantics.
                    family = str(source["label"])
                    preceding = [
                        root
                        for (scope_kind, scope_label), roots in self.major.items()
                        if scope_kind == "proposition" and (
                            scope_label == family or scope_label.startswith(family + "/section:")
                        )
                        for root in roots
                        if self.nodes[root]["paragraph_index"] < line.index
                    ]
                    inherited = [
                        x for root in preceding for k in (kind, long_kind)
                        for x in self.locals.get((root, k, value), [])
                    ]
                    if inherited:
                        return inherited, "possible_inherited_proposition23_declaration"
            if len(scoped_pool) > 1 and not ref.scope_ref:
                sibling_candidates = [x for x in scoped_pool if self.nodes[x]["proof_region"] == line.proof_region]
                scoped_pool = sibling_candidates or scoped_pool
            return scoped_pool, "local_shorthand"
        if ref.scope_ref:
            alt_kind = {"axiom": "short_axiom", "definition": "short_definition", "theorem": "short_proposition"}.get(kind)
            pool = [x for s in context for k in (kind, alt_kind) if k
                    for x in self.locals.get((self.nodes[s]["scope"], k, value), [])]
            return self.filter_section(pool, ref), "qualified_local_label"
        if ref.chapter:
            return self.catalogue.get((ref.chapter, kind, value), []), "chapter_catalogue"
        if kind in {"axiom", "definition"}:
            global_pool = self.catalogue.get(("1", kind, value), [])
            if line.chapter == "1" or kind == "axiom":
                return global_pool or self.locals.get((line.scope, kind, value), []), "default_chapter1_catalogue"
            if line.chapter == "2":
                second = self.catalogue.get(("2", kind, value), [])
                local = self.locals.get((line.scope, kind, value), [])
                return list(dict.fromkeys(second + global_pool + local)), "unqualified_definition_scope"
        if kind == "theorem" and line.chapter in {"2", self.dialectical_chapter}:
            pool = self.major.get(("connection", value), []) + self.locals.get((line.scope, kind, value), [])
            return list(dict.fromkeys(pool)), "unqualified_theorem_scope"
        return self.locals.get((line.scope, kind, value), []), "local_label"

    def filter_section(self, pool: list[str], ref: Reference) -> list[str]:
        found = list(dict.fromkeys(pool))
        if ref.section:
            return [x for x in found if self.nodes[x]["section"] == ref.section]
        return found

    def collect(self) -> None:
        for line in self.lines:
            refs = self.extract(line)
            for ref in refs:
                candidates, method = self.candidates(line, ref)
                mode, role = self.modes(line, ref)
                span, raw = line.raw_span(ref.start, ref.end)
                unique_range = method == "step_range_address"
                if not candidates:
                    status = "unresolved"
                elif method in {"range_members_missing_or_ambiguous", "range_crosses_proof_blocks"} or len(candidates) > 1 and not unique_range:
                    status = "ambiguous"
                elif method in {"unqualified_proposition_shorthand", "unqualified_theorem_scope", "unqualified_definition_scope", "possible_inherited_proposition23_declaration"}:
                    status = "candidate_target"
                else:
                    status = "unique_address"
                targets = candidates if status == "unique_address" else []
                self.references.append({
                    "source": line.node, "source_scope": line.scope, "source_paragraph": line.paragraph["id"],
                    "span": span, "raw": raw, "kind": ref.kind, "label": ref.label,
                    "section": ref.section, "chapter": ref.chapter,
                    "qualified_proof_region": ref.proof_region,
                    "scope_qualifier": (
                        {"kind": ref.scope_ref.kind, "label": ref.scope_ref.label}
                        if ref.scope_ref else None
                    ),
                    "classification": mode, "source_role": role, "address_status": status,
                    "resolution": method, "targets": targets,
                    "candidates": candidates if not targets else [],
                    "forward_targets": [x for x in targets if self.nodes[x]["paragraph_index"] > line.index],
                    "self_targets": [x for x in targets if x == line.node],
                })
            for cue in UNLINKED_CUE.finditer(line.normalized):
                end = line.normalized.find(")", cue.end())
                if end == -1:
                    end = min(cue.end() + 180, len(line.normalized))
                if not any(cue.end() <= ref.start < end for ref in refs):
                    span, raw = line.raw_span(cue.start(), end)
                    self.uncaptured.append({
                        "source": line.node, "source_paragraph": line.paragraph["id"],
                        "span": span, "text": raw, "reason": "citation_cue_without_numbered_reference",
                    })

    def cross_scope_edges(self) -> list[dict]:
        result: dict[tuple[str, str], dict] = {}
        for index, ref in enumerate(self.references, 1):
            if ref["address_status"] != "unique_address" or ref["source_role"] != "main" or ref["classification"] not in {"declared_citation", "parenthetical_label"}:
                continue
            source = ref["source_scope"]
            for target in ref["targets"]:
                scope = self.nodes[target]["scope"]
                if source == scope:
                    continue
                pair = (source, scope)
                if pair not in result:
                    result[pair] = {
                        "dependent_scope": source, "cited_scope": scope,
                        "evidence": [],
                        "forward_in_document": self.nodes[scope]["paragraph_index"] > self.nodes[source]["paragraph_index"],
                        "status": "citation_evidence_only",
                    }
                result[pair]["evidence"].append(index)
        return sorted(result.values(), key=lambda edge: (edge["dependent_scope"], edge["cited_scope"]))

    def incoming_references(self) -> list[dict]:
        incoming = defaultdict(list)
        candidates = defaultdict(list)
        for index, ref in enumerate(self.references, 1):
            for target in ref["targets"]:
                incoming[target].append(index)
            for candidate in ref["candidates"]:
                candidates[candidate].append(index)
        return [
            {
                "target": target,
                "unique_address_evidence": incoming[target],
                "possible_address_evidence": candidates[target],
            }
            for target in sorted(incoming.keys() | candidates.keys())
        ]


def scc(edges: list[dict]) -> list[list[str]]:
    outgoing = defaultdict(set)
    nodes = set()
    for edge in edges:
        a, b = edge["dependent_scope"], edge["cited_scope"]
        outgoing[a].add(b)
        nodes.update((a, b))

    order: list[str] = []
    visited: set[str] = set()
    for start in sorted(nodes):
        if start in visited:
            continue
        stack = [(start, False)]
        while stack:
            node, closing = stack.pop()
            if closing:
                order.append(node)
            elif node not in visited:
                visited.add(node)
                stack.append((node, True))
                stack.extend((child, False) for child in sorted(outgoing[node]))
    incoming = defaultdict(set)
    for source, children in outgoing.items():
        for target in children:
            incoming[target].add(source)
    components = []
    visited.clear()
    for start in reversed(order):
        if start in visited:
            continue
        stack = [start]
        component = []
        while stack:
            node = stack.pop()
            if node not in visited:
                visited.add(node)
                component.append(node)
                stack.extend(incoming[node])
        if len(component) > 1:
            components.append(sorted(component))
    return sorted(components, key=lambda xs: (-len(xs), xs))


def emit_jsonl(path: Path, records) -> None:
    with path.open("w", encoding="utf-8") as stream:
        for row in records:
            stream.write(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paragraphs", type=Path, default=Path("data/paragraphs.jsonl"))
    parser.add_argument("--units", type=Path, default=Path("data/units.jsonl"))
    parser.add_argument("--output", type=Path, default=Path("data/dependencies"))
    args = parser.parse_args()
    graph = Graph()
    if args.units.is_file():
        with args.units.open(encoding="utf-8") as units:
            for raw in units:
                unit = json.loads(raw)
                graph.corpus_units[(unit["start"], unit["start_offset"])].append(unit["id"])
    graph.load_lines(args.paragraphs)
    graph.identify_nodes()
    graph.collect()
    edges = graph.cross_scope_edges()
    cycles = scc(edges)
    graph_scope_nodes = {node["scope"] for node in graph.nodes.values()}
    assert graph_scope_nodes <= graph.nodes.keys()
    assert all(ref["source"] in graph.nodes and ref["source_scope"] in graph.nodes for ref in graph.references)
    assert all(target in graph.nodes for ref in graph.references for target in ref["targets"] + ref["candidates"])
    assert all(0 < n <= len(graph.references) for edge in edges for n in edge["evidence"])
    assert all(ref["span"][0] < ref["span"][1] and ref["raw"] for ref in graph.references)
    paragraphs = {line.paragraph["id"]: line.paragraph["text"] for line in graph.lines}
    assert all(
        paragraphs[ref["source_paragraph"]][slice(*ref["span"])] == ref["raw"]
        for ref in graph.references
    )

    args.output.mkdir(parents=True, exist_ok=True)
    emit_jsonl(args.output / "nodes.jsonl", graph.nodes.values())
    emit_jsonl(args.output / "references.jsonl", graph.references)
    emit_jsonl(args.output / "cross_scope_edges.jsonl", edges)
    emit_jsonl(args.output / "incoming_references.jsonl", graph.incoming_references())
    emit_jsonl(args.output / "citation_cues_to_check.jsonl", graph.uncaptured)
    summary = {
        "address_method": "Source-label resolution. No inference or implicit dependency is certified.",
        "reference_direction": "dependent -> cited",
        "evidence_index": "One-based line number in references.jsonl",
        "source_exclusions": graph.source_exclusions,
        "node_counts": Counter(node["kind"] for node in graph.nodes.values()),
        "references_total": len(graph.references),
        "reference_kind_counts": Counter(ref["kind"] for ref in graph.references),
        "address_status_counts": Counter(ref["address_status"] for ref in graph.references),
        "role_counts": Counter(ref["source_role"] for ref in graph.references),
        "classification_counts": Counter(ref["classification"] for ref in graph.references),
        "cross_scope_edges": len(edges),
        "forward_cross_scope_edges": sum(edge["forward_in_document"] for edge in edges),
        "forward_reference_occurrences": sum(bool(ref["forward_targets"]) for ref in graph.references),
        "self_reference_occurrences": sum(bool(ref["self_targets"]) for ref in graph.references),
        "citation_cues_to_check": len(graph.uncaptured),
        "candidate_cross_scope_cycles": cycles,
    }
    (args.output / "summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
