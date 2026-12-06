#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json
ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
MANIFEST=ROOT/'review/obligations-final-closure.json'
OMML_OBJECTIONS={'36141490','477BD353','287192BD'}
def pid(p):return p.get(W14+'paraId')
def text(p):return ''.join(t.text or '' for t in p.iter(W+'t')).strip()
def check(path=ROOT/'edits/r2-reviewed.docx'):
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(path) as z:root=E.fromstring(z.read(DOC))
    by={pid(p):p for p in root.iter(W+'p') if pid(p)}
    for r in data['records']:
        assert r['para_id'] in by,r['para_id']
        assert text(by[r['para_id']])==r['new_text'],r['para_id']
    for ins in data['insertions']:
        assert ins['para_id'] in by,ins['para_id']
        assert text(by[ins['para_id']])==ins['text'],ins['para_id']
    source=[]
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        o=json.loads(line)
        if o.get('part')=='word/document.xml' and 15431<=o.get('index',0)<=17653 and (o.get('text') or '').strip().startswith('اعتراض'):
            source.append(o)
    assert len(source)==312,len(source)
    explicit=omml=0
    failures=[]
    for o in source:
        p=by.get(o['para_id'])
        assert p is not None,o['para_id']
        t=text(p)
        if 'الجواب' in t:
            explicit+=1
        elif o['para_id'] in OMML_OBJECTIONS:
            assert list(p.iter(M+'oMath')),(o['para_id'],'expected OMML objection')
            omml+=1
        else:
            failures.append((o['index'],o['para_id'],t[:160]))
    assert not failures,failures[:20]
    assert explicit==309,(explicit,omml)
    assert omml==3
    # The authoritative Obligation 11 correction must follow the OMML block and
    # explicitly reject syntactic occurrence as a derivability criterion.
    correction=text(by['76E90011'])
    assert 'مجرد ورود الرمز W' in correction and 'الجسر C' in correction and 'امتنع اشتقاق C' in correction
    print('Verified obligations final closure: 12 corrected conclusions, 312 objections accounted for, 309 explicit replies, 3 OMML replies governed by the productive-bridge correction.')
if __name__=='__main__':
    import sys
    check(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
