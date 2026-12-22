"""Exact four-paragraph rewrite requested by author; native boundaries preserved."""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/qabli-section-one-prelude-final-review.json'
def load():return json.loads(SOURCE.read_text(encoding='utf-8'))
def apply_prelude(root,*,reverse=False,canonical_entry=False):
    d=load();body=root.find(W+'body');rows=d['changed']
    ids=list(rows);assert ids==['6C0E0202','6C0E0203','6C0E0204','6C0E0205']
    found=[p for p in body if p.get(A)==d['heading']]
    assert len(found)==1
    i=body.index(found[0]);assert body[i-1].get(A)==d['before'] and body[i+5].get(A)==d['after']
    assert [p.get(A) for p in body[i+1:i+5]]==ids
    changed=[]
    for p,k in zip(body[i+1:i+5],ids):
        r=rows[k];old,new=r['old_slots'],r['new_slots']
        assert old==[r['old']] and new==[r['new']] and old!=new
        if reverse:old,new=new,old
        nodes=list(p.iter(W+'t'));actual=[n.text or '' for n in nodes]
        if actual==new:continue
        if reverse and canonical_entry and k in d["canonical_entry_predecessors"]:
            prior=d["canonical_entry_predecessors"][k]
            from json import loads
            ledger=loads(SOURCE.with_name("intro-qabli-paragraphs.json").read_text(encoding="utf-8"))
            assert prior==[ledger[k]["before"]] and [r["old"]]==[ledger[k]["after"]]
            if actual==prior:continue
        assert actual==old,('unknown first section prelude predecessor',k,actual)
        assert not list(p.iter(W+'fldChar')) and not list(p.iter(W+'footnoteReference'))
        nodes[0].text=new[0];changed.append(k)
    return changed
