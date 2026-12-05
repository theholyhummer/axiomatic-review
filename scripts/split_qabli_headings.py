#!/usr/bin/env python3
"""Split combined numbered original-unit captions into two native Heading3 paragraphs."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy,deepcopy
import re
from lxml import etree as E
from normalize_book_layout import W,W14,PORDER,RORDER,prop,props,parse,serial,text,pid,style,plain_label,normalized
DOC='word/document.xml'
CAP=re.compile(r'^(?P<kind>قبلي|(?:ال)?قضية|(?:ال)?وصل|(?:ال)?إلزام|(?:ال)?الزام|(?:ال)?فصل|(?:ال)?تناقض)\s+(?P<sign>ناقص\s*|[-−–]\s*)?(?P<num>[0-9٠-٩۰-۹]+(?:[.,٫][0-9٠-٩۰-۹]+)*)\s*[—–\-:：]+\s*(?P<title>\S.*)$')
TRANS=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
def set_text(p,t):
    assert all(x.tag in {W+y for y in ('pPr','r','bookmarkStart','bookmarkEnd','proofErr')} for x in p),pid(p)
    runs=p.findall(W+'r')
    assert runs and all(all(c.tag in (W+'rPr',W+'t') for c in r) for r in runs),pid(p)
    r=deepcopy(runs[0])
    for x in list(r):
        if x.tag!=W+'rPr':r.remove(x)
    rp=props(r,'rPr')
    for k in ('highlight','shd','bdr'):
        for x in rp.findall(W+k):rp.remove(x)
    for k,v in [('b','1'),('bCs','1'),('rtl','1'),('sz','36'),('szCs','36'),('color','000000')]:prop(rp,k,RORDER,val=v)
    E.SubElement(r,W+'t').text=t
    i=list(p).index(runs[0])
    for x in runs:p.remove(x)
    p.insert(i,r)
def heading(p,num=False):
    plain_label(p,True)
    pp=props(p,'pPr')
    prop(pp,'jc',PORDER,val='center')
    for k in ('shd','pBdr'):
        for x in pp.findall(W+k):pp.remove(x)
    prop(pp,'spacing',PORDER,before='100' if num else '0',after='0' if num else '80',line='280',lineRule='auto')
def document(raw):
    root=parse(raw);body=root.find(W+'body');ids={pid(p) for p in root.iter(W+'p')};changes=[]
    for p in list(body):
        if p.tag!=W+'p' or (style(p)!='Heading3' and pid(p)!='77A20001'):continue
        m=CAP.fullmatch(' '.join(text(p).split()))
        if not m:continue
        number=m['kind']+' '+('-' if m['sign'] else '')+m['num'].translate(TRANS)
        title=m['title'].strip()
        k=0x76E50000
        while f'{k:08X}' in ids:k+=1
        k=f'{k:08X}';ids.add(k)
        q=deepcopy(p);q.set(W14+'paraId',k);q.set(W14+'textId','77777777')
        for x in list(q):
            if x.tag not in (W+'pPr',W+'r'):q.remove(x)
        pp=props(q,'pPr')
        assert pp.find(W+'sectPr') is None
        for tag in ('pageBreakBefore','numPr'):
            for x in pp.findall(W+tag):pp.remove(x)
        set_text(p,number);set_text(q,title);heading(p,True);heading(q)
        body.insert(body.index(p)+1,q);changes.append((pid(p),k,number,title))
    qs=[p for p in body if p.tag==W+'p' and normalized(text(p))=='اسبقية امتناع التناقض في اقامة الدليل']
    assert len(qs)==1,'reported Qabli title not found'
    q=qs[0];p=q.getprevious()
    assert text(p)=='قبلي -2' and style(p)==style(q)=='Heading3'
    assert not any(CAP.fullmatch(' '.join(text(p).split())) for p in body if p.tag==W+'p' and style(p)=='Heading3')
    return serial(root),changes
def patch(path):
    path=Path(path);tmp=path.with_suffix('.qabli.tmp')
    with ZipFile(path) as z:
        before=z.read(DOC);after,changes=document(before)
        assert document(after)[0]==after
        a=parse(before);b=parse(after)
        old={pid(p):p for p in a.iter(W+'p') if pid(p)}
        new={pid(p):p for p in b.iter(W+'p') if pid(p)}
        changed={x[0] for x in changes};added={x[1] for x in changes}
        assert set(new)==set(old)|added
        assert all(E.tostring(p)==E.tostring(new[k]) for k,p in old.items() if k not in changed)
        with ZipFile(tmp,'w') as out:
            out.comment=z.comment
            for item in z.infolist():out.writestr(copy(item),after if item.filename==DOC else z.read(item.filename))
        with ZipFile(tmp) as out:assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified numbered original-unit headings: number and title each Heading3, consecutive, no decorative separator:',changes)
)
TRANS=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
def set_text(p,t):
    assert all(x.tag in {W+y for y in ('pPr','r','bookmarkStart','bookmarkEnd','proofErr')} for x in p),pid(p)
    runs=p.findall(W+'r')
    assert runs and all(all(c.tag in (W+'rPr',W+'t') for c in r) for r in runs),pid(p)
    r=deepcopy(runs[0])
    for x in list(r):
        if x.tag!=W+'rPr':r.remove(x)
    rp=props(r,'rPr')
    for k in ('highlight','shd','bdr'):
        for x in rp.findall(W+k):rp.remove(x)
    for k,v in [('b','1'),('bCs','1'),('rtl','1'),('sz','36'),('szCs','36'),('color','000000')]:prop(rp,k,RORDER,val=v)
    E.SubElement(r,W+'t').text=t
    i=list(p).index(runs[0])
    for x in runs:p.remove(x)
    p.insert(i,r)
def heading(p,num=False):
    plain_label(p,True)
    pp=props(p,'pPr')
    for k in ('shd','pBdr'):
        for x in pp.findall(W+k):pp.remove(x)
    prop(pp,'spacing',PORDER,before='100' if num else '0',after='0' if num else '80',line='280',lineRule='auto')
def document(raw):
    root=parse(raw);body=root.find(W+'body');ids={pid(p) for p in root.iter(W+'p')};changes=[]
    for p in list(body):
        if p.tag!=W+'p' or (style(p)!='Heading3' and pid(p)!='77A20001'):continue
        m=CAP.fullmatch(' '.join(text(p).split()))
        if not m:continue
        number='قبلي '+('-' if m['sign'] else '')+m['num'].translate(TRANS)
        title=m['title'].strip()
        k=0x76E50000
        while f'{k:08X}' in ids:k+=1
        k=f'{k:08X}';ids.add(k)
        q=deepcopy(p);q.set(W14+'paraId',k);q.set(W14+'textId','77777777')
        for x in list(q):
            if x.tag not in (W+'pPr',W+'r'):q.remove(x)
        pp=props(q,'pPr')
        assert pp.find(W+'sectPr') is None
        for tag in ('pageBreakBefore','numPr'):
            for x in pp.findall(W+tag):pp.remove(x)
        set_text(p,number);set_text(q,title);heading(p,True);heading(q)
        body.insert(body.index(p)+1,q);changes.append((pid(p),k,number,title))
    qs=[p for p in body if p.tag==W+'p' and normalized(text(p))=='اسبقية امتناع التناقض في اقامة الدليل']
    assert len(qs)==1,'reported Qabli title not found'
    q=qs[0];p=q.getprevious()
    assert text(p)=='قبلي -2' and style(p)==style(q)=='Heading3'
    assert not any(CAP.fullmatch(' '.join(text(p).split())) for p in body if p.tag==W+'p' and style(p)=='Heading3')
    return serial(root),changes
def patch(path):
    path=Path(path);tmp=path.with_suffix('.qabli.tmp')
    with ZipFile(path) as z:
        before=z.read(DOC);after,changes=document(before)
        assert document(after)[0]==after
        a=parse(before);b=parse(after)
        old={pid(p):p for p in a.iter(W+'p') if pid(p)}
        new={pid(p):p for p in b.iter(W+'p') if pid(p)}
        changed={x[0] for x in changes};added={x[1] for x in changes}
        assert set(new)==set(old)|added
        assert all(E.tostring(p)==E.tostring(new[k]) for k,p in old.items() if k not in changed)
        with ZipFile(tmp,'w') as out:
            out.comment=z.comment
            for item in z.infolist():out.writestr(copy(item),after if item.filename==DOC else z.read(item.filename))
        with ZipFile(tmp) as out:assert out.testzip() is None and all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified numbered original-unit headings: number and title each Heading3, consecutive, no decorative separator:',changes)
