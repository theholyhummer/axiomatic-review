"""Guarded style-only author review: no change to premises, quantification or claim."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/author-style-safe17.json'
def load():
    rows=[r for source in (SOURCE,SOURCE.with_name('author-style-safe21.json'),SOURCE.with_name('author-style-safe26.json')) for r in json.loads(source.read_text(encoding='utf-8'))['rows']]
    d={r['paraId']:r for r in rows};assert len(d)==len(rows)==64
    return d
def apply(root,*,reverse=False,strict=False):
    d=load();assert len(d)==64
    seen=set();changed=[]
    for p in root.iter(W+'p'):
        k=p.get(A)
        if k not in d:continue
        assert k not in seen;seen.add(k)
        row=d[k];old,new=row['old_slots'],row['new_slots']
        assert ''.join(old)==row['old_text'] and ''.join(new)==row['new_text']
        assert len(old)==len(new) and [i for i,s in enumerate(old) if s]==[i for i,s in enumerate(new) if s]
        if reverse:old,new=new,old
        nodes=list(p.iter(W+'t'));actual=[t.text or '' for t in nodes]
        if actual==new:continue
        if reverse and not strict and actual!=old:continue
        assert actual==old,(k,'unknown exact author style input')
        assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
        for t,s in zip(nodes,new):
            if t.text:t.text=s
        changed.append(k)
    # Some note wrappers are omitted in the early reverse stage before source replay.
    if not reverse or strict:assert seen==set(d),(set(d)-seen)
    return changed
