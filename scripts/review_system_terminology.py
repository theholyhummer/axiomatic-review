"""Author's exact reversible lexical normalization, not a proof change."""
from pathlib import Path
import json,re
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/system-terminology-author-review.json'
PATTERN=re.compile(r'ن[\u064b-\u065f]*س[\u064b-\u065f]*ق')
def load():
    d=json.loads(SOURCE.read_text(encoding='utf-8'))
    assert d['spelling']=='سيستم'
    rows={x['para_id']:x for x in d['rows']}
    assert len(rows)==len(d['rows'])
    for r in rows.values():
        assert [PATTERN.sub(d['spelling'],s) for s in r['old_slots']]==r['new_slots']
        assert sum(len(PATTERN.findall(s)) for s in r['old_slots'])==r['count']
        assert len(r['old_slots'])==len(r['new_slots'])
    return rows
def apply(root,*,reverse=False):
    rows=load(); ps={};changed=0
    for p in root.iter(W+'p'):
        k=p.get(A)
        if k in rows:
            assert k not in ps;ps[k]=p
    assert set(ps)==set(rows),('terminology anchors',set(rows)-set(ps))
    for k,p in ps.items():
        r=rows[k];ts=list(p.iter(W+'t'));actual=[t.text or '' for t in ts]
        old,new=(r['new_slots'],r['old_slots']) if reverse else (r['old_slots'],r['new_slots'])
        if actual==new:continue
        assert actual==old,(k,'unknown lexical predecessor',actual[:2])
        for t,v in zip(ts,new,strict=True):
            if t.text:t.text=v
        changed+=r['count']
    if not reverse:
        leftover=[p.get(A) for p in root.iter(W+'p') if PATTERN.search(''.join(t.text or '' for t in p.iter(W+'t')))]
        assert not leftover,('unreviewed terminology',leftover[:20])
    return changed

def deployed(root):
    # Presence means the exact author-approved spelling overlay was installed,
    # not merely that the book already used the word in an unrelated paragraph.
    r=load()['700B5012']
    ps=[p for p in root.iter(W+'p') if p.get(A)=='700B5012']
    assert len(ps)==1
    actual=[t.text or '' for t in ps[0].iter(W+'t')]
    return actual==r['new_slots']
