#!/usr/bin/env python3
from __future__ import annotations
import argparse,json,re,unicodedata
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
MAT=re.compile(r'^م([٠-٩0-9]+)\s')
INLINE=re.compile(r'(?:إثبات\s+الاعتماد|اثبات\s+الاعتماد|إثبات\s+سلامة\s+المادة|اثبات\s+سلامه\s+الماده|إثبات\s+قانون\s+التركيب|اثبات\s+قانون\s+التركيب|إثبات\s+استيفاء\s+مواضع\s+الرابط|اثبات\s+استيفاء\s+مواضع\s+الرابط|إثباته|اثباته|إثباتها|اثباتها|برهانه|بالخلف|لنفرض|هذا\s+هو\s+فرض\s+الخلف|وهذا\s+يخالف|لأن\s+فرض|لان\s+فرض)')
EXTERNAL=re.compile(
    r'(?:'
    r'القضيه\s*(?:[٠-٩0-9]+|صفر)|قضيه\s*(?:[٠-٩0-9]+|صفر)|ق[٠-٩0-9]+'
    r'|الوصل(?:\s+ناقص)?\s*[٠-٩0-9]+|وصل(?:\s+ناقص)?\s*[٠-٩0-9]+'
    r'|قبلي(?:\s+ناقص)?\s*[٠-٩0-9]+'
    r'|الالزام\s*[٠-٩0-9]+|الزام\s*[٠-٩0-9]+'
    r'|المبرهنه\s*[٠-٩0-9]+'
    r'|البرهان\s+الكلي\s*[٠-٩0-9]+'
    r'|الخطوه\s*[٠-٩0-9]+|الخطوات\s*[٠-٩0-9]+'
    r'|النتيجه(?:\s+الجامعه)?'
    r'|تعريف\s*[٠-٩0-9]+'
    r'|(?:المسلمه|مسلمه)\s*(?:[٠-٩0-9]+|الاولي|الثانيه|الثالثه|الرابعه)'
    r'|الباب\s+(?:الاول|الثاني|الثالث|الرابع)'
    r')'
)
LOCAL=re.compile(r'(?<!\w)(?:[وف])?([مت])([٠-٩0-9]+)\*?')

def norm(s):
    s=''.join(c for c in unicodedata.normalize('NFD',s) if unicodedata.category(c)!='Mn')
    return s.replace('أ','ا').replace('إ','ا').replace('آ','ا').replace('ى','ي').replace('ة','ه')

def text(p):
    return ''.join(t.text or '' for t in p.iter(W+'t')).strip()

def arabic_num(s):
    return s.translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789'))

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
        m=MAT.match(t)
        if not m:
            continue
        own=int(arabic_num(m.group(1)))
        ntext=norm(t)
        inline=bool(INLINE.search(ntext))
        external=bool(EXTERNAL.search(ntext))
        locals_found=[]
        for typ,num in LOCAL.findall(ntext):
            n=int(arabic_num(num))
            if typ=='م' and n<own:
                locals_found.append(f'{typ}{n}')
        local=bool(locals_found)
        founded=inline or external or local
        rows.append({
            'ordinal':ordinal,'para_id':p.get(W14+'paraId'),'label':f'M{own}','text':t,
            'inline_proof':inline,'external_prior_source':external,
            'nonself_local_support':locals_found,'founded_before_use':founded
        })
    bad=[x for x in rows if not x['founded_before_use']]
    result={
        'status':'clean' if not bad else 'review_required',
        'materials':len(rows),'founded_before_use':len(rows)-len(bad),
        'unproved':len(bad),'records':bad
    }
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in result.items() if k!='records'},ensure_ascii=False))
    for x in bad:
        print(json.dumps(x,ensure_ascii=False))
    if a.fail_on_unproved and bad:
        raise SystemExit(2)

if __name__=='__main__':
    main()
