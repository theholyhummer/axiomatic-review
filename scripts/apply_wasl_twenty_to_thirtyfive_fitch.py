#!/usr/bin/env python3
"""Apply the verified continuous RTL Fitch transformation to connections 21-35.

Connection 20 is intentionally left untouched because it is already covered by
WaslFitchTenToTwenty.  The only scope override is in connection 35 where the
generic transitive dependency fallback overextends discharged branch
assumptions through later conclusions.  The override closes those branches at
their explicit local conclusions while preserving the enclosing section scope.
"""
from pathlib import Path
import apply_wasl_ten_to_twenty_fitch as base

ROOT=Path(__file__).resolve().parents[1]
CAP='WaslFitchTwentyToThirtyFive'
LABELS=('21','21.5','22','23','24','25','26','27','27.5','28','29','30','31','31.5','32','33','34','35')
_original_repair=base.repair_scope_map

def repair_scope_map(lines,intervals,meta):
    intervals,meta=_original_repair(lines,intervals,meta)
    numbers={x['n'] for x in lines}
    texts=' '.join(x['text'] for x in lines[:6])
    if 47 in numbers and 'نموذجا تجريبيا' in texts and 'الاعتبار عملي' in texts:
        replacements={(10,41):(10,12),(22,46):(22,29),(29,46):(29,32)}
        changed=[]
        patched=[]
        for iv in intervals:
            nv=replacements.get(tuple(iv),tuple(iv))
            if nv!=tuple(iv):changed.append({'from':list(iv),'to':list(nv),'reason':'explicit local branch conclusion in connection 35'})
            patched.append(nv)
        intervals=sorted(dict.fromkeys(patched),key=lambda z:(z[0],-z[1]))
        crossing=[]
        for i,(a,b) in enumerate(intervals):
            for c,d in intervals[i+1:]:
                if base.qf.interval_cross(a,b,c,d):crossing.append(((a,b),(c,d)))
        invalid=[(a,z) for a,z in intervals if a not in numbers or not (z in numbers or z-1 in numbers)]
        meta=dict(meta)
        meta['connection35_local_branch_repairs']=changed
        meta['crossing']=crossing
        meta['invalid_endpoint']=invalid
        meta['scope_map_verified']=not crossing and not invalid and not meta.get('unresolved') and not meta.get('continuity_violations')
    return intervals,meta

base.CAP=CAP
base.CAPS=base.CAPS|{CAP}
base.LABELS=LABELS
base.MANIFEST=ROOT/'review/wasl-twenty-to-thirtyfive-explanatory.json'
base.repair_scope_map=repair_scope_map

if __name__=='__main__':
    base.main()
