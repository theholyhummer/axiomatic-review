#!/usr/bin/env python3
"""Apply a standalone RTL Fitch carrier to dialectical obligations 1-13 only.

The obligation pass is deliberately narrower than the chapter 2.5 pass.  It
unwraps prior ChapterTwoHalfFitch carriers only inside obligation ranges,
rebuilds those linear proof blocks as ObligationFitch, reuses the already
inserted explanatory guidance by stable paragraph IDs, and proves that every
non-obligation body node is byte-identical.
"""
from pathlib import Path
import json
import apply_chapter_two_half_fitch as chapter

ROOT=Path(__file__).resolve().parents[1]
CAP='ObligationFitch'
MANIFEST=ROOT/'review/obligations-explanatory-fitch.json'

def source_ranges():
    sections=[json.loads(x) for x in (ROOT/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
    selected=[(i,s) for i,s in enumerate(sections) if s.get('kind')=='dialectical_obligation']
    expected=[str(i) for i in range(1,14)]
    assert [str(s.get('label')) for _,s in selected]==expected
    needed={s['start'] for _,s in selected}
    for i,s in selected:
        assert i+1<len(sections)
        needed.add(sections[i+1]['start'])
    anchors={}
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        r=json.loads(line)
        if r['id'] in needed:
            anchors[r['id']]=r['para_id']
    out=[]
    for i,s in selected:
        out.append((f"obligation:{s['label']}",anchors[s['start']],anchors[sections[i+1]['start']]))
    assert len(out)==13
    return out

def no_authored_parallel_rewrite(tbl):
    # Authored tables inside obligations are not proof-scope carriers.
    return 0,0

chapter.CAP=CAP
chapter.PARALLEL_CAP='ObligationParallelFitch'
chapter.MANIFEST=MANIFEST
chapter.source_ranges=source_ranges
chapter.style_parallel_table=no_authored_parallel_rewrite
chapter.base.CAP=CAP
chapter.base.CAPS=chapter.base.CAPS|{CAP,'ChapterTwoHalfFitch'}
chapter.base.MANIFEST=MANIFEST
chapter.base.source_ranges=source_ranges
chapter.base.process=chapter.process

if __name__=='__main__':
    chapter.main()
