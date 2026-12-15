#!/usr/bin/env python3
"""Generate only semantically empty surface patches from a real model audit.

This pass removes recurring answer labels and the prose wrapper around already
present parenthetical references. It never invents wording and never changes
the reference atoms themselves.
"""
from __future__ import annotations
import argparse,json,re
from pathlib import Path

ANSWER=re.compile(r'(?<=\s)الجواب\s*[:.،]\s*')

def transform(text:str)->str:
    x=ANSWER.sub('',text)
    x=x.replace('بالاستناد إلى ','')
    x=re.sub(r' {2,}',' ',x)
    return x

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('audit',type=Path)
    ap.add_argument('--output',type=Path,required=True)
    a=ap.parse_args()
    d=json.loads(a.audit.read_text(encoding='utf-8'))
    records=[]
    for x in d.get('review_candidates',[]):
        old=x['text'];new=transform(old)
        if new==old:continue
        if old.startswith('اعتراض'):genre='objection'
        elif old.startswith(('تنويه','ملحوظة','تنبيه','إشارة','اشارة')):genre='signal'
        else:genre='main'
        records.append({'para_id':x['para_id'],'old':old,'new':new,'genre':genre})
    result={'scope':'preliminaries_surface_pass','records':records}
    a.output.parent.mkdir(parents=True,exist_ok=True)
    a.output.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'patches':len(records),'objections':sum(r['genre']=='objection' for r in records)},ensure_ascii=False))

if __name__=='__main__':
    main()
