"""Exact reversible late review of the Q13–Q15 proof explanations."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/q13-q15-round5-signals-review.json'

def apply_round5(root,scope,*,reverse=False):
    """Preserve native run structure; reject every unrecorded input."""
    rows=json.loads(SOURCE.read_text(encoding='utf-8'))['changed']
    ids={k for k,v in rows.items() if v['scope']==scope}
    assert len(rows)==18 and scope=="proof-explanation" and len(ids)==18
    seen=set();changed=[]
    for p in root.iter(W+'p'):
        k=p.get(A)
        if k not in ids:continue
        assert k not in seen;seen.add(k)
        row=rows[k]
        source,dest=('new','old') if reverse else ('old','new')
        old=row[source+'_slots'];new=row[dest+'_slots']
        assert len(old)==len(new) and ''.join(old)==row[source] and ''.join(new)==row[dest]
        nodes=[n for n in p.iter(W+'t') if n.text]
        values=[n.text for n in nodes]
        if values==new:continue
        if values!=old:raise ValueError(('unknown exact round5 input',k,values))
        assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
        for node,value in zip(nodes,new):node.text=value
        changed.append(k)
    assert seen==ids,('missing round5 anchors',sorted(ids-seen))
    return changed
