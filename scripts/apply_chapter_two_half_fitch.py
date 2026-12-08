#!/usr/bin/env python3
"""Apply continuous RTL Fitch styling to the non-connection units of chapter 2.5.

Targets:
- chapter 2.5 introductory segment
- six paradoxes
- dialectical appendix and obligations 1-13
- prophecy section marker

Connections 14.5-35 are deliberately outside the target set because their
Fitch geometry was already verified by the 10-20 and 21-35 passes.  The base
transformer proves that all non-target body XML remains byte-identical.
"""
from pathlib import Path
import json
import apply_wasl_ten_to_twenty_fitch as base

ROOT=Path(__file__).resolve().parents[1]
CAP='ChapterTwoHalfFitch'
MANIFEST=ROOT/'review/chapter-two-half-explanatory-fitch.json'

def key_for(section):
    kind=section['kind']
    if kind=='chapter_segment': return 'chapter:2.5'
    if kind=='paradox': return 'paradox:'+str(section['label'])
    if kind=='dialectical_appendix': return 'appendix'
    if kind=='prophecy_section': return 'prophecy'
    if kind=='dialectical_obligation': return 'obligation:'+str(section['label'])
    return None

def source_ranges():
    sections=[json.loads(x) for x in (ROOT/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
    selected=[s for s in sections if str(s.get('physical_chapter'))=='2.5' and key_for(s) is not None]
    starts={s['start'] for s in selected}
    anchors={}
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        r=json.loads(line)
        if r['id'] in starts: anchors[r['id']]=r['para_id']
    all_starts={s['start']:s for s in sections}
    all_anchors={}
    needed=set(starts)
    for s in selected:
        idx=sections.index(s)
        if idx+1<len(sections): needed.add(sections[idx+1]['start'])
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        r=json.loads(line)
        if r['id'] in needed: all_anchors[r['id']]=r['para_id']
    out=[]
    for s in selected:
        idx=sections.index(s)
        if idx+1>=len(sections): raise AssertionError('missing following boundary')
        lo=all_anchors[s['start']]
        hi=all_anchors[sections[idx+1]['start']]
        out.append((key_for(s),lo,hi))
    expected=['chapter:2.5']+[f'paradox:{x}' for x in ('الاول','الثاني','الثالث','الرابع','الخامس','السادس')]+['appendix']+[f'obligation:{i}' for i in range(1,10)]+['prophecy']+[f'obligation:{i}' for i in range(10,14)]
    assert [x[0] for x in out]==expected,(expected,[x[0] for x in out])
    return out

base.CAP=CAP
base.CAPS=base.CAPS|{CAP}
base.MANIFEST=MANIFEST
base.source_ranges=source_ranges

if __name__=='__main__':
    base.main()
