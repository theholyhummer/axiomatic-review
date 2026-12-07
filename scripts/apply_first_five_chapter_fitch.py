#!/usr/bin/env python3
"""Retired table-Fitch compatibility entry point.

scripts/apply_first_five_chapter_fitch.py must not recreate table-based Fitch in the proposition chapter.
Delegate to the canonical inline paragraph-rail generator instead.
"""
from pathlib import Path
import os,sys
target=Path(__file__).with_name("apply_propositions_q2_q24_inline_fitch.py")
os.execv(sys.executable,[sys.executable,str(target),*sys.argv[1:]])
