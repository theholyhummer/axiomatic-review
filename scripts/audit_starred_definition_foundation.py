#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re,unicodedata
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
STAR=re.compile(r'^ت[٠-٩0-9]+\*\s')
DIRECT_PROOF=re.compile(
    r'(?:اثبات\s+سلامه\s+الحد|اثبات\s+انضباط\s+الحد|'
    r'تحرير\s+الحد\s+وبرهانه|تحرير\s+الحد\s+وطريق\s+اختباره|'
    r'التعريف\s+اللازم|تسمية\s+بعد\s+ثبوت\s+الماده|مادته\s+المبرهنه|'
    r'اثباته\s*:\s*لنفرض|اثباتها\s*:\s*لنفرض|اثباته\s+بالخلف|اثباتها\s+بالخلف|'
    r'اثبات\s+حدها\s+بالخلف|اثبات\s+الحد\s*:|اثبات\s+الحد\s+بالخلف|لنفرض|هذا\s+هو\s+فرض\s+الخلف|نتيجه\s+مبرهنه|دليله\s+في\s+القسم)'
)
CONSERVATIVE_LABEL=re.compile(r'(?:تحرير\s+الحد|تحرير\s+محل\s+(?:الدعوي|الحصر|القضيه))')
PRIOR_STRONG=re.compile(
    r'(?:الخطوه(?:\s+رقم)?\s*[٠-٩0-9]+|الخطوات(?:\s+رقم)?\s*[٠-٩0-9]+|المبرهنه\s*[٠-٩0-9]+|'
    r'البرهان\s+الكلي\s*[٠-٩0-9]+|النتيجه(?:\s+الجامعه)?|'
    r'القضيه\s*[٠-٩0-9]+|ق[٠-٩0-9]+|الوصل\s*[٠-٩0-9]+|وصل\s*[٠-٩0-9]+|'
    r'قبلي(?:\s+ناقص)?\s*[٠-٩0-9]+|برهان\s+التعريف\s*[٠-٩0-9]+)'
)
HANDLE=re.compile(r'(?<!\w)(?:[وف])?[مت][٠-٩0-9]+\*?')

def norm(s):
    s=''.join(c for c in unicodedata.normalize('NFD',s) if unicodedata.category(c)!='Mn')
    return s.replace('أ','ا').replace('إ','ا').replace('آ','ا').replace('ى','ي').replace('ة','ه')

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
        n=norm(t)
        direct=bool(DIRECT_PROOF.search(n))
        prior=bool(PRIOR_STRONG.search(n))
        handles=HANDLE.findall(n)
        conservative=bool(CONSERVATIVE_LABEL.search(n) and handles)
        proved=direct or prior or conservative
        rows.append({
            'ordinal':ordinal,'para_id':p.get(W14+'paraId'),'text':t,
            'direct_proof':direct,'exact_prior_proof':prior,
            'conservative_definition_with_prior_material':conservative,
            'support_handles':handles,'proved_before_use':proved
        })
    bad=[x for x in rows if not x['proved_before_use']]
    result={'status':'clean' if not bad else 'unproved_starred_definitions',
            'starred_definitions':len(rows),'proved_before_use':len(rows)-len(bad),
            'unproved':len(bad),'records':bad}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))
    for x in bad:
        print(json.dumps(x,ensure_ascii=False))
    if a.fail_on_unproved and bad:
        raise SystemExit(2)

if __name__=='__main__':
    main()
