#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
STAR=re.compile(r'^ت[٠-٩0-9]+\*\s')
INLINE=re.compile(r'(?:إثبات|اثبات|إثباته|اثباته|إثباتها|اثباتها|سيثبت|سيتم\s+إثبات|سيتم\s+اثبات|بالخلف|لنفرض|إثبات\s+سلامة\s+الحد|اثبات\s+سلامة\s+الحد|إثبات\s+انضباط\s+الحد|اثبات\s+انضباط\s+الحد)')
PRIOR=re.compile(r'(?:بالاستناد|الاستناد)\s+إلى?[^.؛]{0,260}(?:الخطوة|الخطوات|النتيجة|المبرهنة|البرهان)')
EXACT_PRIOR=re.compile(r'\([^)]*(?:الخطوة|الخطوات|النتيجة|المبرهنة|البرهان)[^)]*\)')

def text(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('docx',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--fail-on-unproved',action='store_true')
    a=ap.parse_args()
    with ZipFile(a.docx) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(huge_tree=True))
    rows=[]
    for ordinal,p in enumerate(root.iter(W+'p'),1):
        t=text(p)
        if not STAR.match(t):
            continue
        pid=p.get(W14+'paraId')
        inline=bool(INLINE.search(t))
        prior=bool(PRIOR.search(t) or EXACT_PRIOR.search(t))
        proved=inline or prior
        rows.append({'ordinal':ordinal,'para_id':pid,'text':t,'inline_proof':inline,'exact_prior_proof':prior,'proved_before_use':proved})
    bad=[x for x in rows if not x['proved_before_use']]
    result={'status':'clean' if not bad else 'unproved_starred_definitions','starred_definitions':len(rows),'proved_before_use':len(rows)-len(bad),'unproved':len(bad),'records':bad}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))
    if a.fail_on_unproved and bad:
        for x in bad:
            print(json.dumps(x,ensure_ascii=False))
        raise SystemExit(2)

if __name__=='__main__':
    main()
