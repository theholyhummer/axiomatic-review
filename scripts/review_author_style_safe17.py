"""Guarded style-only author review: no change to premises, quantification or claim."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/author-style-safe17.json'
def load():
    rows=[r for source in (SOURCE,SOURCE.with_name('author-style-safe21.json'),SOURCE.with_name('author-style-safe26.json'),SOURCE.with_name('author-style-manual-later31.json'),SOURCE.with_name('author-style-manual-intro35.json'),SOURCE.with_name('author-style-manual-prior7.json'),SOURCE.with_name('author-style-manual-intro-footnotes3.json'),SOURCE.with_name('author-style-manual-later-signals33.json'),SOURCE.with_name('author-style-manual-third-footnotes22.json'),SOURCE.with_name('author-style-manual-intro-batch2-44.json'),SOURCE.with_name('author-style-manual-prior-q28.json')) for r in json.loads(source.read_text(encoding='utf-8'))['rows']]
    d={r['paraId']:r for r in rows};assert len(d)==len(rows)==263
    return d
def apply(root,*,reverse=False,strict=False):
    d=load();assert len(d)==263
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
        if reverse and row.get("prior_new_slots") is not None and actual==row["prior_new_slots"]:
            assert ''.join(row["prior_new_slots"])==row["prior_new_text"]
            assert len(row["prior_new_slots"])==len(old)
            old=actual
        if reverse and not strict and actual!=old:continue
        assert actual==old,(k,'unknown exact author style input')
        assert [n.get(W+'id') for n in p.iter(W+'footnoteReference')]==row.get('expected_footnote_ids',[]) and not list(p.iter(W+'fldChar'))
        for t,s in zip(nodes,new):
            if t.text:t.text=s
        changed.append(k)
    # Some note wrappers are omitted in the early reverse stage before source replay.
    if not reverse or strict:assert seen==set(d),(set(d)-seen)
    return changed
