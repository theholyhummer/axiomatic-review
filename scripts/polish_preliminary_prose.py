#!/usr/bin/env python3
"""Apply individually reviewed lexical edits within the preliminaries."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
import json,re,unicodedata
from normalize_book_layout import W,M,parse,serial,pid,text
ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'
PAIRS=json.loads((ROOT/'review/preliminary-prose-edits.json').read_text(encoding='utf-8'))
SPACE='{http://www.w3.org/XML/1998/namespace}space'
def canonical(s):
    for old,new in PAIRS:s=s.replace(old,new)
    return s
def equivalent(actual,expected):
    return actual==expected or actual==canonical(expected)
def replace(p,old,new):
    ts=list(p.iter(W+'t'));full=text(p);i=full.find(old)
    if i<0:return False
    if full.count(old)!=1:return False
    j=i+len(old);at=0;affected=[]
    for x in ts:
        b=at+len(x.text or '')
        if at<j and b>i:affected.append((x,at,b))
        at=b
    order={x:k for k,x in enumerate(p.iter())}
    lo=order[affected[0][0]];hi=order[affected[-1][0]]
    blockers={M+'oMath',M+'oMathPara',W+'fldChar',W+'instrText',W+'footnoteReference',W+'endnoteReference',W+'tab',W+'br',W+'drawing'}
    if any(lo<k<hi and x.tag in blockers for x,k in order.items()):return False
    for k,(x,a,b) in enumerate(affected):
        s=x.text or ''
        x.text=s[:max(0,i-a)]+(new if k==0 else '')+s[max(0,j-a):]
        if x.text and (x.text[0].isspace() or x.text[-1].isspace()):x.set(SPACE,'preserve')
    assert text(p)==full[:i]+new+full[j:]
    return True
def document(raw):
    root=parse(raw);nodes=list(root.find(W+'body'))
    a=next(i for i,p in enumerate(nodes) if pid(p)=='72E7700E');b=next(i for i,p in enumerate(nodes) if pid(p)=='2533AD67')
    assert a<b
    scope=[p for p in nodes[a:b] if p.tag==W+'p'];records=[];blocked=[];remaining=[]
    for p in scope:
        original=text(p);s=original
        for old,new in PAIRS:
            if old in s:
                if replace(p,old,new):s=text(p)
                else:blocked.append({'id':pid(p),'phrase':old})
        if s!=original:records.append({'id':pid(p),'old':original,'new':s})
        plain=''.join(c for c in unicodedata.normalize('NFKD',s) if not unicodedata.combining(c))
        if re.search(r'بمجرد|(?:^|[\s،؛])(?:و?لا)\s+[^.!؟]{0,85}\s+ولا\s+',plain):
            remaining.append({'id':pid(p),'text':s})
    return serial(root),{'scope_paragraphs':len(scope),'revised':records,'blocked':blocked,'remaining_for_manual_review':remaining}
def patch(path):
    path=Path(path);tmp=path.with_suffix('.preliminary-prose.tmp')
    with ZipFile(path) as z:
        raw=z.read(DOC);after,report=document(raw)
        second,second_report=document(after)
        assert not second_report['revised'],('lexical pass not idempotent',second_report['revised'])
        a=parse(raw);b=parse(after)
        def structure(r):
            return [(x.tag,tuple(sorted((k,v) for k,v in x.attrib.items() if not(x.tag==W+'t' and k==SPACE))),None if x.tag==W+'t' else x.text) for x in r.iter()]
        assert structure(a)==structure(b),'non-text structure modified'
        ids={x['id'] for x in report['revised']}
        assert all(text(x)==text(y) for x,y in zip(a.iter(W+'p'),b.iter(W+'p')) if pid(x) not in ids)
        if report['revised']:
            with ZipFile(tmp,'w') as out:
                out.comment=z.comment
                for member in z.infolist():out.writestr(copy(member),after if member.filename==DOC else z.read(member.filename))
            with ZipFile(tmp) as out:assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
    if report['revised']:tmp.replace(path)
    audit=ROOT/'review/preliminary-prose-verification.json'
    if audit.exists():
        prev=json.loads(audit.read_text(encoding='utf-8'))
        by={r['id']:r for r in prev.get('revised',[])}
        for r in report['revised']:
            if r['id'] in by:r['old']=by[r['id']]['old']
            by[r['id']]=r
        report['revised']=list(by.values())
    audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Preliminary prose: scoped',report['scope_paragraphs'],'revised',len(report['revised']),'blocked',len(report['blocked']),'remaining flagged',len(report['remaining_for_manual_review']))
