"""Exact reversible native body review of Q16/Q17 and late Qabli VI."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/q16-q17-qabli6-round6-review.json'


def native_pair(row):
    before=row.get('native_slots',row['old_slots'])
    after=row.get('new_native_slots',row['new_slots'])
    assert len(before)==len(after)
    assert ''.join(before)==row['old'] and ''.join(after)==row['new']
    assert row['old']!=row['new']
    assert [i for i,s in enumerate(before) if s]==[i for i,s in enumerate(after) if s]
    assert [s for s in before if s]==[s for s in row['old_slots'] if s]
    assert [s for s in after if s]==[s for s in row['new_slots'] if s]
    return before,after


def apply_round6(root,*,reverse=False):
    rows=json.loads(SOURCE.read_text(encoding='utf-8'))['changed']
    assert len(rows)==32 and all(v['scope']=='body' for v in rows.values())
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
        if actual!=old:raise ValueError(('unknown exact round6 input',k,actual))
        assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
        for n,value in zip(nodes,new):
            if n.text:n.text=value
        changed.append(k)
    assert seen==set(rows),('missing round6 anchors',sorted(set(rows)-seen))
    return changed
