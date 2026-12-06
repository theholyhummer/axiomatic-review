#!/usr/bin/env python3
"""Make chapter 2.5 proof-parallel tables borderless without changing their content or geometry."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.etree import ElementTree as ET
import json

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
BORDERS=('top','left','bottom','right','insideH','insideV','start','end')

def target_ids():
    out=set()
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line: continue
        o=json.loads(line)
        if 12848<=o['index']<=15424 and o.get('chapter')=='2.5' and not o.get('dialectical'):
            if any('/w:tbl[' in x for x in (o.get('containers') or [])):
                out.add(o['para_id'])
    return out

def child(parent,tag):
    x=parent.find(tag)
    if x is None:
        x=ET.SubElement(parent,tag)
    return x

def clear_borders(parent,kind):
    borders=child(parent,W+kind)
    for x in list(borders):
        if x.tag in {W+n for n in BORDERS}: borders.remove(x)
    for n in BORDERS:
        e=ET.SubElement(borders,W+n)
        e.set(W+'val','nil')
        e.set(W+'sz','0')
        e.set(W+'space','0')

def patch(path):
    path=Path(path); ids=target_ids()
    with ZipFile(path) as z: old=z.read(DOC)
    root=ET.fromstring(old)
    targets=[]
    for tbl in root.iter(W+'tbl'):
        pids={p.get(W14+'paraId') for p in tbl.iter(W+'p') if p.get(W14+'paraId')}
        if pids & ids:
            targets.append(tbl)
    assert targets, 'no chapter 2.5 tables found'
    before_text=[''.join(t.text or '' for t in tbl.iter(W+'t')) for tbl in targets]
    for tbl in targets:
        tblPr=child(tbl,W+'tblPr')
        clear_borders(tblPr,'tblBorders')
        for tc in tbl.iter(W+'tc'):
            tcPr=child(tc,W+'tcPr')
            clear_borders(tcPr,'tcBorders')
    new=ET.tostring(root,encoding='utf-8',xml_declaration=True)
    rr=ET.fromstring(new)
    after=[]
    checked=0
    for tbl in rr.iter(W+'tbl'):
        pids={p.get(W14+'paraId') for p in tbl.iter(W+'p') if p.get(W14+'paraId')}
        if not (pids & ids): continue
        after.append(''.join(t.text or '' for t in tbl.iter(W+'t')))
        tb=tbl.find(W+'tblPr/'+W+'tblBorders'); assert tb is not None
        assert all(x.get(W+'val')=='nil' for x in tb), 'table border survived'
        for tc in tbl.iter(W+'tc'):
            cb=tc.find(W+'tcPr/'+W+'tcBorders'); assert cb is not None
            assert all(x.get(W+'val')=='nil' for x in cb), 'cell border survived'
        checked+=1
    assert before_text==after, 'table text changed'
    assert checked==len(targets)
    tmp=path.with_suffix('.chapter25-borderless.tmp')
    with ZipFile(path) as zin,ZipFile(tmp,'w') as zout:
        zout.comment=zin.comment
        for item in zin.infolist():
            zout.writestr(copy(item),new if item.filename==DOC else zin.read(item.filename))
    with ZipFile(path) as a,ZipFile(tmp) as b:
        assert b.testzip() is None and a.namelist()==b.namelist()
        assert all(a.read(k)==b.read(k) for k in a.namelist() if k!=DOC)
    tmp.replace(path)
    report={'target_tables':len(targets),'target_paragraph_ids':len(ids),'all_borders':'nil','text_preserved':True}
    (ROOT/'review/chapter25-borderless-verification.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print('Verified chapter 2.5 borderless parallel tables:',len(targets),'tables;',len(ids),'table paragraphs.')

if __name__=='__main__':
    import sys
    patch(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
