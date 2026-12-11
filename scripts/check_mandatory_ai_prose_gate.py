#!/usr/bin/env python3
"""Mandatory aggregate gate for AI-like prose patterns in the final Word build."""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def load(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def zero_map(d):
    return all(int(v) == 0 for v in (d or {}).values())


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--whole",type=Path,required=True)
    ap.add_argument("--variation",type=Path,required=True)
    ap.add_argument("--first-two",type=Path,required=True)
    ap.add_argument("--intro-prelim",type=Path,required=True)
    ap.add_argument("--ethics",type=Path,required=True)
    ap.add_argument("--internal-status",type=Path,required=True)
    ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args()

    whole=load(a.whole)
    variation=load(a.variation)
    first_two=load(a.first_two)
    intro=load(a.intro_prelim)
    ethics=load(a.ethics)
    internal_status=load(a.internal_status)

    checks={
        "whole_book_candidate_paragraphs_zero": whole.get("candidate_paragraphs")==0,
        "whole_book_pattern_hits_zero": zero_map(whole.get("pattern_hits",{})),
        "variation_verified": variation.get("status")=="verified",
        "variation_all_ai_discourse_hits_zero": zero_map(variation.get("ai_discourse_pattern_hits",{})),
        "first_two_verified": first_two.get("status")=="verified",
        "first_two_candidate_paragraphs_zero": first_two.get("candidate_paragraphs")==0,
        "first_two_pattern_hits_zero": zero_map(first_two.get("pattern_hits",{})),
        "intro_prelim_clean": intro.get("status")=="clean",
        "intro_prelim_candidate_paragraphs_zero": intro.get("candidate_paragraphs")==0,
        "intro_prelim_pattern_hits_zero": zero_map(intro.get("pattern_hits",{})),
        "ethics_verified": ethics.get("status")=="verified",
        "ethics_candidate_paragraphs_zero": ethics.get("candidate_paragraphs")==0,
        "ethics_pattern_hits_zero": zero_map(ethics.get("pattern_hits",{})),
        "ethics_forbidden_book_meta_zero": ethics.get("forbidden_book_meta_hits")==0,
        "internal_status_verified": internal_status.get("status")=="verified",
        "internal_status_hits_zero": internal_status.get("hits")==0,
        "internal_status_pattern_hits_zero": zero_map(internal_status.get("pattern_hits",{})),
    }
    failed=[k for k,v in checks.items() if not v]
    result={
        "status":"verified" if not failed else "failed",
        "mandatory":True,
        "checks":checks,
        "failed":failed,
        "policy":"final Word cannot be accepted or committed unless all AI-prose audits and internal-status prose gates are clean",
    }
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result,ensure_ascii=False))
    if failed:
        raise SystemExit(2)

if __name__=="__main__":
    main()
