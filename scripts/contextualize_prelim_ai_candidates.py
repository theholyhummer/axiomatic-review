#!/usr/bin/env python3
"""Attach local manuscript context and TOC unit labels to AI-model candidates."""
from __future__ import annotations
import argparse,json,re
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'
TOC=ROOT/'data/toc.jsonl'
DOCID=re.compile(r'document:(\d+)')

def n(x):
    m=DOCID.fullmatch(x or '')
    return int(m.group(1)) if m else None

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('report',type=Path)
    ap.add_argument('--output',type=Path,required=True)
    ap.add_argument('--radius',type=int,default=2)
    a=ap.parse_args()
    d=json.loads(a.report.read_text(encoding='utf-8'))
    paras=[]
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line:continue
        x=json.loads(line)
        if isinstance(x.get('index'),int):
            paras.append(x)
    by_index={x['index']:x for x in paras}
    toc=[]
    for line in TOC.read_text(encoding='utf-8').splitlines():
        if not line:continue
        x=json.loads(line);idx=n(x.get('target'))
        if idx is not None:toc.append((idx,x))
    toc.sort()
    out=[]
    for c in d.get('review_candidates',[]):
        idx=c.get('source_index')
        if not isinstance(idx,int):continue
        unit=None
        for t,x in toc:
            if t>idx:break
            unit=x
        context=[]
        for j in range(max(1,idx-a.radius),idx+a.radius+1):
            x=by_index.get(j)
            if x and x.get('text','').strip():
                context.append({'index':j,'para_id':x.get('para_id'),'text':x.get('text','')})
        out.append({
            'para_id':c.get('para_id'),'locator':c.get('locator'),'source_index':idx,
            'ensemble_mean_ai_probability':c.get('ensemble_mean_ai_probability'),
            'models':c.get('models',{}),'features':c.get('features',{}),
            'toc_unit':unit,'text':c.get('text',''),'context':context,
        })
    result={'status':'contextualized','source_report':str(a.report),'candidate_count':len(out),'records':out}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'status':'contextualized','candidate_count':len(out)},ensure_ascii=False))

if __name__=='__main__':
    main()
