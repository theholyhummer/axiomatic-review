"""Clarify introduction's scope without changing either author's Q34 claim or proof."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/q34-intro-author-voice.json'
def load():return json.loads(SOURCE.read_text(encoding='utf-8'))
def apply(root,*,reverse=False,strict=False):
    d=load();p=[p for p in root.iter(W+'p') if p.get(A)==d['para_id']]
    assert len(p)==1
    nodes=list(p[0].iter(W+'t'));actual=[t.text or '' for t in nodes]
    old,new=d['old_slots'],d['new_slots']
    if reverse:old,new=new,old
    if actual==new:return 0
    if reverse and not strict and actual!=old:return 0
    assert actual==old,('unknown introduction state',d['para_id'])
    assert len(nodes)==1
    nodes[0].text=new[0]
    return 1
