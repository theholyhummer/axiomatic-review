#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'

def text_of(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def style_of(p):
    x=p.find(W+'pPr/'+W+'pStyle')
    return x.get(W+'val') if x is not None else ''

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--start-para-id',default='2BAF6E24')
    ap.add_argument('--end-para-id',default='2DF4A8D8')
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--require-complete',action='store_true')
    a=ap.parse_args()
    with ZipFile(a.docx) as z:
        root=ET.fromstring(z.read(DOC))
    ps=[p for p in root.iter(W+'p') if p.get(W14+'paraId')]
    ids=[p.get(W14+'paraId') for p in ps]
    lo=ids.index(a.start_para_id); hi=ids.index(a.end_para_id)
    scoped=ps[lo:hi]
    cases=[]
    for i,p in enumerate(scoped):
        t=text_of(p)
        if style_of(p).startswith('Heading') and re.match(r'^القضية\s',t):
            cases.append(i)
    rows=[]
    for n,i in enumerate(cases):
        j=cases[n+1] if n+1<len(cases) else len(scoped)
        p=scoped[i]; sig=[]
        for q in scoped[i:j]:
            t=text_of(q)
            if style_of(q).startswith('Heading') and (t.startswith('إشارة') or t.startswith('اشارة')):
                sig.append({'para_id':q.get(W14+'paraId'),'title':t})
        rows.append({'case_para_id':p.get(W14+'paraId'),'case_title':text_of(p),'signals':sig,'signal_count':len(sig)})
    missing=[r for r in rows if not r['signals']]
    report={'scope':{'start_para_id':a.start_para_id,'end_para_id':a.end_para_id},
            'case_sections':len(rows),'missing_signal_count':len(missing),
            'missing':missing,'records':rows}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({'case_sections':len(rows),'missing_signal_count':len(missing),
                      'missing_case_para_ids':[r['case_para_id'] for r in missing]},ensure_ascii=False))
    if a.require_complete:
        assert not missing,missing

if __name__=='__main__':
    main()
