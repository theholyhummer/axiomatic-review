"""Recover exact authorial conclusions after independent proof/source audit.

No blank or future-status prose, no new premises; the TOC literal tracks its
original bookmark without disturbing the PAGEREF field.
"""
import json
from pathlib import Path
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
SOURCE=Path(__file__).resolve().parents[1]/'review/authorial-scope-recovery-first3.json'
def load_full():
    first=json.loads(SOURCE.read_text(encoding='utf-8'))
    nxt=json.loads(SOURCE.with_name('authorial-scope-recovery-next5.json').read_text(encoding='utf-8'))
    return {'records':first['records']+nxt['records'],'toc_companions':[first['toc_companion'],*nxt['toc_companions']]}
def load():return {r['para_id']:r for r in load_full()['records']}
def pair(row,reverse):return (row['native_new_slots'],row['native_slots']) if reverse else (row['native_slots'],row['native_new_slots'])
def update(nodes,row,reverse,strict):
    old,new=pair(row,reverse);actual=[n.text or '' for n in nodes]
    assert len(old)==len(new)
    assert [i for i,s in enumerate(old) if s]==[i for i,s in enumerate(new) if s]
    if actual==new:return 0
    if reverse and not strict and actual!=old:return 0
    assert actual==old,('unrecognized scope recovery input',row.get('para_id'),actual)
    for n,s in zip(nodes,new):
        if n.text:n.text=s
    return 1
def apply(root,*,reverse=False,strict=False):
    d=load();assert set(d)=={'5EC41675','7A8B0D2E','06A75DD1','04CDA4D3','5DC75121','4791103C','081C24BF','07665986'}
    seen=set();changed=[]
    for p in root.iter(W+'p'):
        key=p.get(A)
        if key not in d:continue
        assert key not in seen;seen.add(key)
        assert not list(p.iter(W+'footnoteReference')) and not list(p.iter(W+'fldChar'))
        if update(list(p.iter(W+'t')),d[key],reverse,strict):changed.append(key)
    if not reverse or strict:assert seen==set(d)
    for toc in load_full()['toc_companions']:
        loc=toc['locator']
        links=[n for n in root.iter(W+'hyperlink') if n.get(W+'anchor')==loc['hyperlink_anchor']]
        if reverse and not strict and not links:continue
        assert len(links)==1
        row=links[0].getparent()
        assert row.tag==W+'p' and row.find(W+'pPr/'+W+'pStyle').get(W+'val')==loc['style']
        assert [(n.text or '') for n in row.iter(W+'instrText')]==[loc['field_instruction']]
        if update(list(row.iter(W+'t')),toc,reverse,strict):changed.append('TOC/'+loc['hyperlink_anchor'])
    return changed
