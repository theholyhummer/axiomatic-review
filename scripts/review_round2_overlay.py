"""Exact reversible late review of the Q12 materials, replies and preliminary proof prose."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/q12-qabli-round2-review.json'

def apply_round2(root,scope,*,reverse=False,canonical_entry=False):
    """Preserve native run structure; reject every unrecorded input."""
    rows=json.loads(SOURCE.read_text(encoding='utf-8'))['changed']
    ids={k for k,v in rows.items() if v['scope']==scope}
    assert len(rows)==27 and len(ids)==(20 if scope=='body' else 7)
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
        if reverse and canonical_entry and k=="76E30046":
            native=json.loads(SOURCE.with_name("qabli-one-ordered-native-review.json").read_text(encoding="utf-8"))["paragraphs"][k]
            assert native["after"]==["","",row["old"]] and row["old_slots"]==[row["old"]]
            # This precise historical source is consumed by the existing
            # Qabli IV M5 repair later in the canonical pass. Every other
            # text or run layout is still rejected.
            if [n.text or "" for n in p.iter(W+'t')]==native["before"]:
                continue
        if values!=old:raise ValueError(('unknown exact round2 input',k,values))
        assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
        for node,value in zip(nodes,new):node.text=value
        changed.append(k)
    assert seen==ids,('missing round2 anchors',sorted(ids-seen))
    return changed
