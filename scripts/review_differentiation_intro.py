"""Exact author-requested introduction insertion and reciprocal W7 clarification."""
import json
from copy import deepcopy
from pathlib import Path
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
A=W14+'paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/differentiation-intro-return.json'

def load():return json.loads(SOURCE.read_text(encoding='utf-8'))

def unique(root,k):
    ps=[p for p in root.iter(W+'p') if p.get(A)==k]
    assert len(ps)==1,(k,len(ps))
    return ps[0]

def expected_intro(root,record):
    template=unique(root,record['template'])
    note=deepcopy(template)
    note.set(A,record['para_id']);note.set(W14+'textId',record['text_id'])
    assert not any(list(note.iter(W+t)) for t in ('bookmarkStart','bookmarkEnd','fldChar','footnoteReference','drawing'))
    nodes=list(note.iter(W+'t'));filled=[n for n in nodes if n.text]
    assert len(filled)==1
    filled[0].text=record['text']
    return note

def apply_intro(root,*,reverse=False):
    d=load()['intro'];body=root.find(W+'body')
    before=unique(root,d['before']);after=unique(root,d['after'])
    assert before.getparent() is body and after.getparent() is body
    found=[p for p in root.iter(W+'p') if p.get(A)==d['para_id']]
    if found:
        assert len(found)==1
        note=found[0];assert note.getparent() is body and note.getprevious() is after and note.getnext() is before
        expected=expected_intro(root,d)
        assert E.tostring(note,method='c14n',exclusive=True)==E.tostring(expected,method='c14n',exclusive=True),('intro exact native paragraph differs',d['para_id'])
        if reverse:body.remove(note);return 1
        return 0
    assert after.getnext() is before
    if reverse:return 0
    body.insert(body.index(before),expected_intro(root,d));return 1

def apply_reciprocal(root,*,reverse=False):
    d=load()['reciprocal'];p=unique(root,d['para_id'])
    assert p.getparent() is root.find(W+'body')
    assert p.getprevious().get(A)==d['after'] and p.getnext().get(A)==d['before']
    nodes=list(p.iter(W+'t'));actual=[n.text or '' for n in nodes]
    old,new=d['old_slots'],d['new_slots']
    if reverse:old,new=new,old
    if actual==new:return 0
    assert actual==old,('unknown exact W7 reciprocal input',actual)
    assert len(old)==len(new) and [i for i,t in enumerate(old) if t]==[i for i,t in enumerate(new) if t]
    assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
    for n,v in zip(nodes,new):
        if n.text:n.text=v
    return 1
