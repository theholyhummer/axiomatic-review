#!/usr/bin/env python3
"""Apply authorial prose patches to a temporary DOCX under semantic locks.

This tool does not generate rewrites. It applies already proposed rewrites after
checking source identity, project source locks, Word payload safety, terminology,
references, numbers, and hard logical markers.
"""
from __future__ import annotations
import argparse,json,re
from copy import copy
from pathlib import Path
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
from zipfile import ZipFile

from apply_explanatory_sections import pars,plain,splice,DOC,W
from apply_verified_edits import source_paragraphs
from check_authorial_semantic_lock import compare
from remove_ai_prose_patterns import PROTECTED_PIDS

ROOT=Path(__file__).resolve().parents[1]
LOCK=ROOT/'review/authorial-terminology-lock.json'
DATA=ROOT/'data/paragraphs.jsonl'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'

def compact(s:str)->str:
    return re.sub(r'\s+',' ',s or '').strip()

def metadata()->dict[str,dict]:
    out={}
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line:continue
        x=json.loads(line);pid=x.get('para_id')
        if pid:out[pid]=x
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--patches',type=Path,required=True)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--allow-source-locked',action='store_true')
    a=ap.parse_args()

    payload=json.loads(a.patches.read_text(encoding='utf-8'))
    records=payload['records'] if isinstance(payload,dict) else payload
    assert records and isinstance(records,list)
    ids=[r['para_id'] for r in records]
    assert len(ids)==len(set(ids)),'duplicate para_id in patches'
    lock=json.loads(LOCK.read_text(encoding='utf-8'))
    meta=metadata()

    with ZipFile(a.source) as z:old=z.read(DOC)
    root,prior=pars(old)
    missing=set(ids)-set(prior)
    assert not missing,('missing paraIds',sorted(missing))
    loc=source_paragraphs(old,set(ids))
    changes=[];report=[];expected={}

    for rec in records:
        pid=rec['para_id'];p=prior[pid];current=plain(p)
        old_text=rec.get('old',rec.get('source',current))
        new_text=rec['new']
        genre=rec.get('genre','main')
        failures=[];warnings=[]
        if compact(current)!=compact(old_text):
            failures.append({'kind':'source_mismatch','current':current,'patch_old':old_text})
        md=meta.get(pid,{})
        if any('/w:tbl' in x for x in md.get('containers',[])):
            failures.append({'kind':'table_protected'})
        if list(p.iter(M+'oMath')) or list(p.iter(M+'oMathPara')):
            failures.append({'kind':'word_math_protected'})
        if list(p.iter(W+'fldChar')) or list(p.iter(W+'instrText')):
            failures.append({'kind':'field_protected'})
        if pid in PROTECTED_PIDS and not a.allow_source_locked:
            failures.append({'kind':'project_source_lock'})
        gate=compare(current,new_text,lock)
        failures.extend(gate['failures']);warnings.extend(gate['warnings'])
        if genre in {'main','proof','definition'} and gate['warnings']:
            failures.extend({'kind':'strict_'+x['kind'],'before':x.get('before'),'after':x.get('after')} for x in gate['warnings'])
            warnings=[]
        if failures:
            report.append({'para_id':pid,'genre':genre,'status':'rejected','failures':failures,'warnings':warnings})
            continue
        spans=loc[pid].runs
        vals=[ET.fromstring(b'<t>'+old[x:y]+b'</t>').text or '' for x,y in spans]
        if compact(''.join(vals))!=compact(current) or not any(vals):
            report.append({'para_id':pid,'genre':genre,'status':'rejected','failures':[{'kind':'complex_text_runs'}],'warnings':warnings})
            continue
        first=next(i for i,v in enumerate(vals) if v)
        for i,(x,y) in enumerate(spans):
            target=new_text if i==first else ''
            if vals[i]!=target:changes.append((x,y,escape(target).encode('utf-8')))
        expected[pid]=new_text
        report.append({'para_id':pid,'genre':genre,'status':'accepted_for_temp_apply','failures':[],'warnings':warnings})

    rejected=[x for x in report if x['status']=='rejected']
    result={'status':'rejected' if rejected else 'verified','source':str(a.source),'output':str(a.output),
            'patch_count':len(records),'accepted':len(expected),'rejected':len(rejected),'records':report,
            'policy':'temporary authorial iteration only; no source replacement'}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    if rejected:
        print(json.dumps({k:result[k] for k in ('status','patch_count','accepted','rejected')},ensure_ascii=False))
        raise SystemExit(2)

    new=splice(old,changes)
    rr,ps=pars(new)
    assert list(ps)==list(prior)
    assert all(plain(ps[k])==v for k,v in expected.items())
    for tag in (M+'oMath',M+'oMathPara',W+'footnoteReference',W+'bookmarkStart',W+'bookmarkEnd',W+'sectPr',W+'fldChar',W+'instrText'):
        assert [ET.tostring(x) for x in root.iter(tag)]==[ET.tostring(x) for x in rr.iter(tag)],tag

    a.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(a.source) as z,ZipFile(a.output,'w') as out:
        out.comment=z.comment
        for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
    with ZipFile(a.source) as z,ZipFile(a.output) as out:
        assert out.testzip() is None
        assert all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
    print(json.dumps({k:result[k] for k in ('status','patch_count','accepted','rejected')},ensure_ascii=False))

if __name__=='__main__':
    main()
