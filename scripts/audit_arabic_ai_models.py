#!/usr/bin/env python3
"""Read-only Arabic AI-text model audit for the reviewed Word manuscript.

The script never rewrites the DOCX. It protects formal/proof material from model
triage, scores only prose windows, and maps window scores back to source-addressable
Word paragraphs.
"""
from __future__ import annotations

import argparse
import json
import re
import statistics
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable
from xml.etree import ElementTree as ET
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/paragraphs.jsonl"
DOC = "word/document.xml"
W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14 = "{http://schemas.microsoft.com/office/word/2010/wordml}"
M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"

DEFAULT_MODELS = (
    ("Rashidbm/farras-xlmr-arabic-ai-detector", 1),
    ("nawaf11570/arabic-ai-arabert", 1),
)

FORMAL_START = re.compile(
    r"^(?:[0-9٠-٩]+\s+|(?:م|ت|ق|د)\s*[0-9٠-٩]+[*:]?|"
    r"(?:تعريف|مسلمة|مقدمة|نتيجة|لازمة|مطلوب|فرض|برهان|خطوة)\s*[0-9٠-٩]*[:.]?)"
)
FORMAL_MARKERS = (
    "هذا هو فرض الخلف لنقيض المطلوب",
    "فرض الخلف لنقيض المطلوب",
    "وهذا يخالف م",
    "بالاستناد إلى الخطوات",
    "بالاستناد الى الخطوات",
)
SYMBOL_RE = re.compile(r"[∀∃→↔¬∧∨⊢⊨λ∑∏√≈≠≤≥]")
TOKEN_RE = re.compile(r"\S+")
SENTENCE_RE = re.compile(r"(?<=[.!؟؛])\s+")


@dataclass
class Paragraph:
    ordinal: int
    para_id: str | None
    locator: str | None
    source_index: int | None
    text: str
    in_table: bool = False
    has_math: bool = False
    protected: bool = False
    protection_reasons: list[str] = field(default_factory=list)
    model_scores: dict[str, list[float]] = field(default_factory=lambda: defaultdict(list))
    direct_scores: dict[str, list[float]] = field(default_factory=lambda: defaultdict(list))

    @property
    def words(self) -> int:
        return len(TOKEN_RE.findall(self.text))


@dataclass
class Window:
    index: int
    paragraph_indexes: list[int]
    text: str
    words: int
    kind: str = "context"


def ptext(p: ET.Element) -> str:
    return "".join(t.text or "" for t in p.iter(W + "t")).strip()


def source_map() -> dict[str, dict]:
    out: dict[str, dict] = {}
    if not DATA.exists():
        return out
    for line in DATA.read_text(encoding="utf-8").splitlines():
        if not line:
            continue
        x = json.loads(line)
        pid = x.get("para_id")
        if pid:
            out[pid] = {
                "locator": x.get("id"),
                "index": x.get("index"),
            }
    return out


def project_protected_ids() -> set[str]:
    """Reuse the project's source locks when available without making them required."""
    try:
        from remove_ai_prose_patterns import PROTECTED_PIDS  # type: ignore
        return set(PROTECTED_PIDS)
    except Exception:
        return set()


def iter_paragraph_elements(root: ET.Element) -> Iterable[tuple[ET.Element, bool]]:
    def walk(node: ET.Element, in_table: bool = False):
        current_table = in_table or node.tag == W + "tbl"
        if node.tag == W + "p":
            yield node, current_table
            return
        for child in list(node):
            yield from walk(child, current_table)

    yield from walk(root)


def load_paragraphs(docx: Path) -> list[Paragraph]:
    sm = source_map()
    locked = project_protected_ids()
    with ZipFile(docx) as z:
        root = ET.fromstring(z.read(DOC))

    out: list[Paragraph] = []
    ordinal = 0
    for p, in_table in iter_paragraph_elements(root):
        text = ptext(p)
        if not text:
            continue
        ordinal += 1
        pid = p.get(W14 + "paraId")
        src = sm.get(pid or "", {})
        reasons: list[str] = []
        has_math = any(True for _ in p.iter(M + "oMath")) or any(True for _ in p.iter(M + "oMathPara"))
        if in_table:
            reasons.append("table")
        if has_math:
            reasons.append("word_math")
        if pid and pid in locked:
            reasons.append("project_source_lock")
        if FORMAL_START.search(text):
            reasons.append("formal_opening")
        if any(marker in text for marker in FORMAL_MARKERS):
            reasons.append("formal_marker")
        if SYMBOL_RE.search(text):
            reasons.append("formal_symbol")
        anchor_count = len(re.findall(r"(?:\b[متقد]\s*[0-9٠-٩]+\b|\b(?:خطوة|الخطوات)\s*[0-9٠-٩]+)", text))
        if anchor_count >= 3 and len(text) < 900:
            reasons.append("dense_proof_anchors")
        out.append(
            Paragraph(
                ordinal=ordinal,
                para_id=pid,
                locator=src.get("locator"),
                source_index=src.get("index"),
                text=text,
                in_table=in_table,
                has_math=has_math,
                protected=bool(reasons),
                protection_reasons=reasons,
            )
        )
    return out


def prose_blocks(paras: list[Paragraph], min_words: int = 4) -> list[list[int]]:
    blocks: list[list[int]] = []
    current: list[int] = []
    for i, p in enumerate(paras):
        eligible = (not p.protected) and p.words >= min_words
        if eligible:
            current.append(i)
        else:
            if current:
                blocks.append(current)
                current = []
    if current:
        blocks.append(current)
    return blocks


def build_windows(
    paras: list[Paragraph],
    target_words: int = 120,
    stride_words: int = 60,
    min_words: int = 45,
) -> list[Window]:
    windows: list[Window] = []
    for block in prose_blocks(paras):
        start = 0
        while start < len(block):
            members: list[int] = []
            words = 0
            j = start
            while j < len(block) and words < target_words:
                idx = block[j]
                members.append(idx)
                words += paras[idx].words
                j += 1
            if words >= min_words:
                text = "\n".join(paras[i].text for i in members)
                windows.append(Window(len(windows), members, text, words, "context"))
            if j >= len(block):
                break
            advanced = 0
            while start < j and advanced < stride_words:
                advanced += paras[block[start]].words
                start += 1
    return windows


def build_direct_windows(paras: list[Paragraph], min_words: int = 15) -> list[Window]:
    windows: list[Window] = []
    for i, p in enumerate(paras):
        if p.protected or p.words < min_words:
            continue
        windows.append(Window(len(windows), [i], p.text, p.words, "direct"))
    return windows


def resolve_ai_index(model_id: str, model, configured: int | None) -> int:
    if configured is not None:
        return configured
    id2label = getattr(model.config, "id2label", {}) or {}
    for k, v in id2label.items():
        label = str(v).lower()
        if any(x in label for x in ("ai", "machine", "generated", "chatgpt")):
            return int(k)
    raise RuntimeError(
        f"Cannot infer AI label for {model_id}; pass --model MODEL_ID:AI_INDEX"
    )


def score_model(
    model_id: str,
    ai_index: int | None,
    windows: list[Window],
    batch_size: int,
    max_length: int,
) -> list[float]:
    try:
        import torch
        from transformers import AutoModelForSequenceClassification, AutoTokenizer
    except ImportError as exc:
        raise SystemExit(
            "Model scoring needs torch and transformers. Install them or run with --no-models."
        ) from exc

    tokenizer = AutoTokenizer.from_pretrained(model_id)
    model = AutoModelForSequenceClassification.from_pretrained(model_id)
    model.eval()
    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    model.to(device)
    ai_idx = resolve_ai_index(model_id, model, ai_index)
    scores: list[float] = []

    with torch.inference_mode():
        for start in range(0, len(windows), batch_size):
            batch = windows[start : start + batch_size]
            enc = tokenizer(
                [w.text for w in batch],
                return_tensors="pt",
                padding=True,
                truncation=True,
                max_length=max_length,
            )
            enc = {k: v.to(device) for k, v in enc.items()}
            logits = model(**enc).logits
            probs = torch.softmax(logits, dim=-1)[:, ai_idx].detach().cpu().tolist()
            scores.extend(float(x) for x in probs)
    return scores


def structural_features(text: str) -> dict[str, float | int]:
    words = TOKEN_RE.findall(text)
    sentences = [s.strip() for s in SENTENCE_RE.split(text) if s.strip()]
    lengths = [len(TOKEN_RE.findall(s)) for s in sentences if TOKEN_RE.findall(s)]
    lowered = [w.strip(".,،؛:!?؟()[]{}\"'«»").lower() for w in words]
    lowered = [w for w in lowered if w]
    ttr = len(set(lowered)) / len(lowered) if lowered else 0.0
    mean_len = statistics.mean(lengths) if lengths else float(len(words))
    cv = (statistics.pstdev(lengths) / mean_len) if len(lengths) > 1 and mean_len else 0.0
    return {
        "word_count": len(words),
        "sentence_count": len(sentences),
        "type_token_ratio": round(ttr, 4),
        "sentence_length_mean": round(mean_len, 3),
        "sentence_length_cv": round(cv, 4),
    }


def aggregate(
    paras: list[Paragraph],
    windows: list[Window],
    model_scores: dict[str, list[float]],
    threshold: float,
) -> tuple[list[dict], list[dict]]:
    for model_id, scores in model_scores.items():
        for win, score in zip(windows, scores):
            for idx in win.paragraph_indexes:
                target = paras[idx].direct_scores if win.kind == "direct" else paras[idx].model_scores
                target[model_id].append(score)

    rows: list[dict] = []
    for p in paras:
        model_summary = {}
        votes = 0
        available = 0
        mean_scores: list[float] = []
        model_ids = set(p.model_scores) | set(p.direct_scores)
        for model_id in sorted(model_ids):
            context_vals = p.model_scores.get(model_id, [])
            direct_vals = p.direct_scores.get(model_id, [])
            if not context_vals and not direct_vals:
                continue
            available += 1
            context_mean = statistics.mean(context_vals) if context_vals else None
            direct_mean = statistics.mean(direct_vals) if direct_vals else None
            # For paragraph-level review, prefer the score of the exact paragraph.
            # Context remains visible separately and is the fallback for short prose.
            mean = direct_mean if direct_mean is not None else context_mean
            peak = max([*context_vals, *direct_vals])
            mean_scores.append(mean)
            if mean >= threshold:
                votes += 1
            model_summary[model_id] = {
                "mean_ai_probability": round(mean, 6),
                "direct_ai_probability": round(direct_mean, 6) if direct_mean is not None else None,
                "context_mean_ai_probability": round(context_mean, 6) if context_mean is not None else None,
                "max_ai_probability": round(peak, 6),
                "context_windows": len(context_vals),
                "direct_windows": len(direct_vals),
            }
        ensemble = statistics.mean(mean_scores) if mean_scores else None
        rows.append(
            {
                "ordinal": p.ordinal,
                "para_id": p.para_id,
                "locator": p.locator,
                "source_index": p.source_index,
                "protected": p.protected,
                "protection_reasons": p.protection_reasons,
                "features": structural_features(p.text),
                "models": model_summary,
                "agreement_votes": votes,
                "models_available": available,
                "ensemble_mean_ai_probability": round(ensemble, 6) if ensemble is not None else None,
                "review_candidate": (not p.protected and available >= 2 and votes >= 2),
                "text": p.text,
            }
        )

    candidates = [r for r in rows if r["review_candidate"]]
    candidates.sort(
        key=lambda r: (
            r["agreement_votes"],
            r["ensemble_mean_ai_probability"] or -1.0,
            r["features"]["word_count"],
        ),
        reverse=True,
    )
    return rows, candidates


def parse_model_specs(values: list[str] | None) -> list[tuple[str, int | None]]:
    if not values:
        return list(DEFAULT_MODELS)
    out = []
    for value in values:
        if ":" in value:
            model_id, raw = value.rsplit(":", 1)
            if raw.isdigit():
                out.append((model_id, int(raw)))
                continue
        out.append((value, None))
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("docx", type=Path)
    ap.add_argument("--report", type=Path, required=True)
    ap.add_argument(
        "--model",
        action="append",
        help="Hugging Face model ID, optionally MODEL_ID:AI_LABEL_INDEX; repeatable",
    )
    ap.add_argument("--no-models", action="store_true", help="Only inventory protection and structural features")
    ap.add_argument("--threshold", type=float, default=0.75)
    ap.add_argument("--batch-size", type=int, default=16)
    ap.add_argument("--max-length", type=int, default=256)
    ap.add_argument("--window-words", type=int, default=120)
    ap.add_argument("--stride-words", type=int, default=60)
    ap.add_argument("--min-window-words", type=int, default=45)
    ap.add_argument("--min-direct-words", type=int, default=15)
    ap.add_argument("--source-index-min", type=int)
    ap.add_argument("--source-index-max", type=int)
    ap.add_argument("--start-para-id")
    ap.add_argument("--end-para-id")
    ap.add_argument("--top", type=int, default=300)
    args = ap.parse_args()

    paras = load_paragraphs(args.docx)
    if args.start_para_id or args.end_para_id:
        ids=[p.para_id for p in paras]
        lo=ids.index(args.start_para_id) if args.start_para_id else 0
        hi=ids.index(args.end_para_id) if args.end_para_id else len(paras)
        if lo>=hi:
            raise SystemExit(f"invalid paraId scope: {args.start_para_id}..{args.end_para_id}")
        paras=paras[lo:hi]
    elif args.source_index_min is not None or args.source_index_max is not None:
        lo = args.source_index_min if args.source_index_min is not None else -1
        hi = args.source_index_max if args.source_index_max is not None else 10**12
        paras = [p for p in paras if isinstance(p.source_index, int) and lo <= p.source_index <= hi]
    context_windows = build_windows(
        paras,
        target_words=args.window_words,
        stride_words=args.stride_words,
        min_words=args.min_window_words,
    )
    direct_windows = build_direct_windows(paras, min_words=args.min_direct_words)
    windows = context_windows + [
        Window(len(context_windows) + i, w.paragraph_indexes, w.text, w.words, w.kind)
        for i, w in enumerate(direct_windows)
    ]

    scores: dict[str, list[float]] = {}
    model_specs = [] if args.no_models else parse_model_specs(args.model)
    for model_id, ai_index in model_specs:
        print(json.dumps({"loading_model": model_id}, ensure_ascii=False), flush=True)
        scores[model_id] = score_model(
            model_id,
            ai_index,
            windows,
            batch_size=args.batch_size,
            max_length=args.max_length,
        )

    rows, candidates = aggregate(paras, windows, scores, args.threshold)
    protected = sum(1 for p in paras if p.protected)
    unprotected = len(paras) - protected
    scored = sum(1 for r in rows if r["models_available"] > 0)
    result = {
        "status": "audited",
        "mode": "read_only",
        "document": str(args.docx),
        "source_index_min": args.source_index_min,
        "source_index_max": args.source_index_max,
        "start_para_id": args.start_para_id,
        "end_para_id": args.end_para_id,
        "paragraphs": len(paras),
        "protected_paragraphs": protected,
        "unprotected_prose_paragraphs": unprotected,
        "windows": len(windows),
        "context_windows": len(context_windows),
        "direct_windows": len(direct_windows),
        "scored_paragraphs": scored,
        "models": [m for m, _ in model_specs],
        "threshold": args.threshold,
        "review_candidate_count": len(candidates),
        "review_candidates": candidates[: args.top],
        "paragraphs_detail": rows,
        "policy": (
            "triage only; protected proof/formal material is excluded from model windows; "
            "the DOCX is never modified; model probabilities are not proof of authorship"
        ),
    }
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(
        json.dumps(
            {
                "status": result["status"],
                "paragraphs": result["paragraphs"],
                "protected_paragraphs": protected,
                "windows": len(windows),
                "models": result["models"],
                "review_candidate_count": len(candidates),
                "report": str(args.report),
            },
            ensure_ascii=False,
        )
    )


if __name__ == "__main__":
    main()
