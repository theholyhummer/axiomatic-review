"""Exact author-requested substantive comparisons in the existing introduction insertion."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/differentiation-leibniz-descartes.json'
def load():
    d=json.loads(SOURCE.read_text(encoding='utf-8'))
    from review_differentiation_intro import load as prior
    p=prior()['intro']
    assert d['para_id']==p['para_id'] and d['old']==p['text'] and d['refs']==p['refs']
    s=d['old']
    for entry in d['insertions']:
        assert s.count(entry['anchor'])==1 and entry['text'].startswith(' (') and entry['text'].endswith(').')
        s=s.replace(entry['anchor'],entry['anchor']+entry['text'],1)
    assert s==d['new'] and d['old_slots']==[d['old'],'','',''] and d['new_slots']==[d['new'],'','','']
    return d
def apply_comparison(root,*,reverse=False):
    d=load();ps=[p for p in root.iter(W+'p') if p.get(A)==d['para_id']]
    if not ps and reverse:return 0
    assert len(ps)==1
    nodes=list(ps[0].iter(W+'t'));assert not list(ps[0].iter(W+'fldChar')) and not list(ps[0].iter(W+'footnoteReference'))
    actual=[n.text or '' for n in nodes];old,new=d['old_slots'],d['new_slots']
    if reverse:old,new=new,old
    if actual==new:return 0
    assert actual==old,('unknown author comparison predecessor',actual)
    nodes[0].text=new[0];return 1
