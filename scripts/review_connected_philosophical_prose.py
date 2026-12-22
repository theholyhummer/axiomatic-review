"""Author's connected philosophical prose overlay; exact and reversible.

Only the registered expository text nodes are changed. No run, proof step,
claim, reference, heading, footnote or paragraph moves.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from lxml import etree as E
from io import BytesIO
import json,re
ROOT=Path(__file__).resolve().parents[1]
SOURCE=ROOT/'review/connected-philosophical-prose.json'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'

def manifest(source=SOURCE):
    if not source.exists():return []
    rows=json.loads(source.read_text(encoding='utf-8'))['rows']
    assert len(rows)==len({r['paraId'] for r in rows})
    for r in rows:
        o,n=r['old_slots'],r['new_slots']
        assert o!=n and len(o)==len(n)
        assert [i for i,t in enumerate(o) if t]==[i for i,t in enumerate(n) if t]
        assert all('؟' not in t and '?' not in t for t in n)
    return rows

def apply(root,reverse=False,source=SOURCE,ban=False):
    rows=manifest(source); by={r['paraId']:r for r in rows}; seen=set();edited=0;old_state=0;new_state=0
    for p in root.iter(W+'p'):
        k=p.get(A)
        if k not in by:continue
        assert k not in seen
        seen.add(k);r=by[k]
        ts=list(p.iter(W+'t'));act=[n.text or '' for n in ts]
        old,new=r['old_slots'],r['new_slots']
        if act==old:old_state+=1
        elif act==new:new_state+=1
        elif reverse:
            # A pre-cover source contains earlier approved prose but not this
            # final overlay; it is normalized only if every registered new
            # slot matches. Reject a partially deployed overlay below.
            continue
        else:raise AssertionError((k,'connected prose exact predecessor mismatch',act))
        if reverse:
            if act==old:continue
            target=old
        else:
            if act==new:continue
            target=new
        assert [x.get(W+'id') for x in p.iter(W+'footnoteReference')]==r['footnote_ids'],(k,'note drift')
        assert not list(p.iter(W+'fldChar')) and not list(p.iter(W+'instrText'))
        for n,v in zip(ts,target,strict=True):
            if n.text:n.text=v
        edited+=1
    if not reverse or new_state:
        assert seen==set(by),(set(by)-seen)
        assert old_state+new_state==len(rows)
        assert old_state==0 or new_state==0, 'partial connected prose overlay'
    if not reverse and rows and ban:
        hits=[p.get(A) for p in root.iter(W+'p') if re.search(r'من\s+هنا',''.join(t.text or '' for t in p.iter(W+'t')))]
        assert not hits,('author phrase explicitly prohibited',hits)
    return edited

def convert(src,reverse=False,source=SOURCE,ban=False):
    with ZipFile(src) as z:
        root=E.fromstring(z.read(DOC)); original=E.tostring(root,method='c14n')
        count=apply(root,reverse,source,ban)
        if not count:return None
        changed=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        assert apply(root,not reverse,source,ban)==count
        assert E.tostring(root,method='c14n')==original
        result=BytesIO()
        with ZipFile(result,'w') as out:
            out.comment=z.comment
            for it in z.infolist():out.writestr(copy(it),changed if it.filename==DOC else z.read(it.filename))
        result.seek(0)
        return result
