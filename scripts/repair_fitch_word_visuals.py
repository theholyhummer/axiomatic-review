#!/usr/bin/env python3
"""Compatibility entry point for retired table-Fitch visual repair.

Table-based Fitch is forbidden in the proposition chapter.  Delegate any old
manual invocation to the canonical inline paragraph formatter.
"""
from pathlib import Path
import os,sys
target=Path(__file__).with_name("apply_propositions_q2_q24_inline_fitch.py")
os.execv(sys.executable,[sys.executable,str(target),*sys.argv[1:]])
