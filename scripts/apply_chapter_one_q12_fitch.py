#!/usr/bin/env python3
"""Compatibility entry point.

The chapter-one q2-q12 table-based Fitch generator was retired by author
instruction.  This entry point now delegates to the canonical inline
q2-q24 paragraph-rail generator so an old manual command cannot recreate
Fitch tables in the protected proposition range.
"""
from pathlib import Path
import os,sys

target=Path(__file__).with_name("apply_propositions_q2_q24_inline_fitch.py")
os.execv(sys.executable,[sys.executable,str(target),*sys.argv[1:]])
