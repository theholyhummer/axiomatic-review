"""Exact native insertion of the author's critique in the introduction."""
import json
from pathlib import Path
from lxml import etree as E
from review_differentiation_intro import W,A,unique,expected_intro
SOURCE=Path(__file__).resolve().parents[1]/'review/intro-jabri-critique.json'
def load():return json.loads(SOURCE.read_text(encoding='utf-8'))
def apply(root,*,reverse=False):
    d=load();body=root.find(W+'body');rows=d['paragraphs']
    ids={r['para_id'] for r in rows};assert len(ids)==len(rows)==1
    found=[p for p in root.iter(W+'p') if p.get(A) in ids]
    if reverse and not found:return 0
    a,b=unique(root,d['after']),unique(root,d['before'])
    assert a.getparent() is body and b.getparent() is body
    expected=[expected_intro(root,r) for r in rows]
    if found:
        assert len(found)==len(rows) and all(p.getparent() is body for p in found)
        assert list(body)[body.index(a)+1:body.index(b)]==found
        assert [p.get(A) for p in found]==[r['para_id'] for r in rows]
        for p,q in zip(found,expected,strict=True):
            actual=E.tostring(p,method='c14n',exclusive=True)
            recognized=[E.tostring(q,method='c14n',exclusive=True)]
            row=next(r for r in rows if r['para_id']==p.get(A))
            if reverse and row.get('prior_text') is not None:
                prior=expected_intro(root,{**row,'text':row['prior_text']})
                recognized.append(E.tostring(prior,method='c14n',exclusive=True))
            assert actual in recognized,(p.get(A),'intro exact native paragraph differs')
        if reverse:
            for p in found:body.remove(p)
            return len(found)
        return 0
    assert a.getnext() is b
    if reverse:return 0
    for p in expected:body.insert(body.index(b),p)
    return len(expected)
