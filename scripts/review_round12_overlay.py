"""Exact reversible body and proof-explanation review; preserve native slots."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/q28-q29-round12-review.json'

def native_pair(row):
    before=row['native_slots'];after=row['native_new_slots']
    assert len(before)==len(after)
    assert ''.join(before)==row['old'] and ''.join(after)==row['new'] and row['old']!=row['new']
    assert [i for i,s in enumerate(before) if s]==[i for i,s in enumerate(after) if s]
    assert [s for s in before if s]==[s for s in row['old_slots'] if s]
    assert [s for s in after if s]==[s for s in row['new_slots'] if s]
    return before,after

def apply_round12(root,scope,*,reverse=False):
    rows=json.loads(SOURCE.read_text(encoding='utf-8'))['changed']
    ids={k for k,v in rows.items() if v['scope']==scope}
    assert len(rows)==51 and scope in ('body','proof-explanation') and len(ids)==(41 if scope=='body' else 10)
    seen=set();changed=[]
    for p in root.iter(W+'p'):
        k=p.get(A)
        if k not in ids:continue
        assert k not in seen;seen.add(k)
        old,new=native_pair(rows[k])
        if reverse:old,new=new,old
        nodes=list(p.iter(W+'t'));actual=[n.text or '' for n in nodes]
        if actual==new:continue
        predecessor=rows[k].get('published_predecessor_slots')
        if predecessor is not None:
            assert k=='7AE8A5BE' and len(predecessor)==len(old)==len(new)
            if actual==predecessor:old=predecessor
        if actual!=old:raise ValueError(('unknown exact round12 input',k,actual))
        assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
        for node,value in zip(nodes,new):
            if node.text:node.text=value
        changed.append(k)
    assert seen==ids,('missing round12 anchors',sorted(ids-seen))
    return changed
