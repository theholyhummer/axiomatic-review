"""Exact reversible native body review of Q13–Q15."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/q13-q15-round3-review.json'


def native_pair(row):
    before=row['native_slots']
    old,new=row['old_slots'],row['new_slots']
    assert [s for s in before if s]==old and len(old)==len(new) and all(new)
    assert ''.join(old)==row['old'] and ''.join(new)==row['new']
    it=iter(new)
    after=[next(it) if s else '' for s in before]
    assert next(it,None) is None
    return before,after


def apply_round3(root,*,reverse=False):
    rows=json.loads(SOURCE.read_text(encoding='utf-8'))['changed']
    assert len(rows)==45 and all(v['scope']=='body' for v in rows.values())
    seen=set();changed=[]
    for p in root.iter(W+'p'):
        k=p.get(A)
        if k not in rows:continue
        assert k not in seen;seen.add(k)
        old,new=native_pair(rows[k])
        if reverse:old,new=new,old
        nodes=list(p.iter(W+'t'))
        actual=[n.text or '' for n in nodes]
        if actual==new:continue
        if actual!=old:raise ValueError(('unknown exact round3 input',k,actual))
        assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
        for n,value in zip(nodes,new):
            if n.text:n.text=value
        changed.append(k)
    assert seen==set(rows),('missing round3 anchors',sorted(set(rows)-seen))
    return changed
