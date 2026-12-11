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
PROOF_FORM=re.compile(
    r'(?:'
    r'إثبات\s+سلامة\s+الحد|اثبات\s+سلامة\s+الحد'
    r'|إثبات\s+انضباط\s+الحد|اثبات\s+انضباط\s+الحد'
    r'|تحرير\s+الحد\s+وبرهانه|تحرير\s+الحد\s+وطريق\s+اختباره'
    r'|التعريف\s+اللازم|تسمية\s+بعد\s+ثبوت\s+المادة'
    r'|مادته\s+المبره[نةَ]*|مادته\s+المبرهنة'
    r'|بالخلف|لنفرض'
    r')'
)
EXACT_PRIOR=re.compile(
    r'(?:'
    r'الخطوة\s*[٠-٩0-9]+|الخطوات\s*[٠-٩0-9]+'
    r'|المبرهنة\s*[٠-٩0-9]+|المبرهنه\s*[٠-٩0-9]+'
    r'|البرهان\s+الكلي\s*[٠-٩0-9]+'
    r'|النتيجة(?:\s+الجامعة)?'
    r'|القضية\s*[٠-٩0-9]+|ق[٠-٩0-9]+'
    r'|الوصل\s*[٠-٩0-9]+|وصل\s*[٠-٩0-9]+'
    r'|قبلي(?:\s+ناقص)?\s*[٠-٩0-9]+'
    r')'
)
SUPPORT_HANDLE=re.compile(r'(?<!\w)[مت][٠-٩0-9]+\*?')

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
        proof_form=bool(PROOF_FORM.search(t))
        exact_prior=bool(EXACT_PRIOR.search(t))
        support_handles=SUPPORT_HANDLE.findall(t)
        # A starred definition is accepted when it contains an explicit proof-of-definition form,
        # or when it explicitly identifies an earlier proof/theorem/result. Bare M/T citations alone
        # are recorded but do not certify a substantive new definition.
        proved=proof_form or exact_prior
        rows.append({
            'ordinal':ordinal,'para_id':pid,'text':t,
            'proof_form':proof_form,'exact_prior_proof':exact_prior,
            'support_handles':support_handles,'proved_before_use':proved
        })
    bad=[x for x in rows if not x['proved_before_use']]
    result={
        'status':'clean' if not bad else 'unproved_starred_definitions',
        'starred_definitions':len(rows),'proved_before_use':len(rows)-len(bad),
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
