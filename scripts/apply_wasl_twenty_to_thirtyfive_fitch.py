#!/usr/bin/env python3
"""Apply the verified continuous RTL Fitch transformation to connections 21-35.

Connection 20 is intentionally left untouched because it is already covered by
WaslFitchTenToTwenty.  This module reuses the proven 10-20 transformer with a
new target set, caption and editorial manifest so the preservation and scope
checks remain identical.
"""
from pathlib import Path
import apply_wasl_ten_to_twenty_fitch as base

ROOT=Path(__file__).resolve().parents[1]
CAP='WaslFitchTwentyToThirtyFive'
LABELS=('21','21.5','22','23','24','25','26','27','27.5','28','29','30','31','31.5','32','33','34','35')

base.CAP=CAP
base.CAPS=base.CAPS|{CAP}
base.LABELS=LABELS
base.MANIFEST=ROOT/'review/wasl-twenty-to-thirtyfive-explanatory.json'

if __name__=='__main__':
    base.main()
