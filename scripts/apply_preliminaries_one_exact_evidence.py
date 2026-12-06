#!/usr/bin/env python3
"""Migrate seven verified proof steps in Qabli One, preserving current Word."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
import json,re
from apply_verified_edits import source_paragraphs
from apply_explanatory_sections import pars,plain,splice,DOC,W,W14
ROOT=Path(__file__).resolve().parents[1]
def compact(s):
    return re.sub(r'\s+','',s)
def patch(path):
    path=Path(path)
    data=json.loads((ROOT/'review/preliminaries-one-exact-evidence-migration.json').read_text(encoding='utf-8'))['records']
    ids={r['id'] for r in data}
    ledger_path=ROOT/'edits/approved.json'
    ledger=json.loads(ledger_path.read_text(encoding='utf-8'))
    entries={e['para_id']:e for e in ledger}
    with ZipFile(path) as z:old=z.read(DOC)
    root,prior=pars(old)
    assert ids<=prior.keys() and ids<=entries.keys()
    loc=source_paragraphs(old,ids)
    patches=[];updated=set()
    math='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    for r in data:
        k=r['id'];p=prior[k];e=entries[k]
        assert len(e['runs'])==1 and e['runs'][0]['new'] in (r['old'],r['text']),k
        assert not list(p.iter(math+'oMath')) and not list(p.iter(W+'fldChar')) and not list(p.iter(W+'instrText')),k
        if plain(p)!=r['text']:
            assert compact(plain(p))==compact(r['old']),(k,'unexpected current text')
            spans=loc[k].runs
            vals=[ET.fromstring(b'<t>'+old[a:b]+b'</t>').text or '' for a,b in spans]
            assert compact(''.join(vals))==compact(plain(p))
            first=next(i for i,v in enumerate(vals) if v)
            for i,(a,b) in enumerate(spans):
                v=r['text'] if i==first else ''
                if v!=vals[i]:patches.append((a,b,escape(v).encode('utf-8')))
            updated.add(k)
        e['runs'][0]['new']=r['text']
        e['evidence']=list(dict.fromkeys(e.get('evidence',[])+['review/preliminaries-one-exact-evidence.md']))
        e['dependent_review']='review/preliminaries-one-exact-evidence.md'
        e['inference_effect']='استيعاب موارد الفرض المفتوح في عين شجرة الدليل وإحلال المآخذ السابقة'
    new=splice(old,patches)
    rr,ps=pars(new)
    assert list(prior)==list(ps)
    assert all(plain(ps[r['id']])==r['text'] for r in data)
    assert all(ET.tostring(p)==ET.tostring(ps[k]) for k,p in prior.items() if k not in updated)
    for tag in (math+'oMath',W+'footnoteReference',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag
    if patches:
        tmp=path.with_suffix('.qabli-one-evidence.tmp')
        with ZipFile(path) as z,ZipFile(tmp,'w') as out:
            out.comment=z.comment
            for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
        with ZipFile(path) as z,ZipFile(tmp) as out:
            assert out.testzip() is None and z.namelist()==out.namelist()
            assert all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
        tmp.replace(path)
    ledger_path.write_text(json.dumps(ledger,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified Qabli One exact evidence proof: seven anchored steps; preserved all unrelated paragraphs and package parts.')
