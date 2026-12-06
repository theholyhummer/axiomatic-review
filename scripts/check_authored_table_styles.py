#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json
ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
EDGES=('top','left','bottom','right','insideH','insideV')
def pid(p): return p.get(W14+'paraId')
def style(p):
    x=p.find(W+'pPr/'+W+'pStyle')
    return x.get(W+'val') if x is not None else ''
def check(path=ROOT/'edits/r2-reviewed.docx'):
    src={}
    for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
        o=json.loads(line)
        if o.get('part')=='word/document.xml' and o.get('para_id'): src[o['para_id']]=o
    with ZipFile(path) as z: root=E.fromstring(z.read(DOC))
    ordinary=borderless=skipped=0
    for tbl in root.iter(W+'tbl'):
        ps=list(tbl.iter(W+'p'))
        mapped=[src[pid(p)] for p in ps if pid(p) in src]
        if not mapped:
            skipped+=1;continue
        if any(style(p).lower().startswith('toc') for p in ps):
            skipped+=1;continue
        maxcols=max((len(tr.findall(W+'tc')) for tr in tbl.findall(W+'tr')),default=0)
        if maxcols<2:
            skipped+=1;continue
        ids=[o['index'] for o in mapped]
        chapter25=all(12848<=i<=15424 for i in ids)
        pr=tbl.find(W+'tblPr');assert pr is not None
        borders=pr.find(W+'tblBorders');assert borders is not None,(min(ids),max(ids),'missing borders')
        vals={}
        for edge in EDGES:
            e=borders.find(W+edge);assert e is not None,(min(ids),edge)
            vals[edge]=e.get(W+'val')
        if chapter25:
            assert set(vals.values())=={'nil'},(min(ids),max(ids),vals)
            for tc in tbl.iter(W+'tc'):
                cb=tc.find(W+'tcPr/'+W+'tcBorders');assert cb is not None,(min(ids),'missing tcBorders')
                cvals={E.QName(x).localname:x.get(W+'val') for x in cb if E.QName(x).localname in ('top','left','bottom','right','insideH','insideV','start','end')}
                assert cvals and all(v=='nil' for v in cvals.values()),(min(ids),cvals)
            borderless+=1
        else:
            assert set(vals.values())=={'single'},(min(ids),max(ids),vals)
            for tc in tbl.iter(W+'tc'):
                cb=tc.find(W+'tcPr/'+W+'tcBorders');assert cb is not None,(min(ids),'missing tcBorders')
                cvals={E.QName(x).localname:x.get(W+'val') for x in cb if E.QName(x).localname in ('top','left','bottom','right')}
                assert set(cvals)=={'top','left','bottom','right'} and set(cvals.values())=={'single'},(min(ids),cvals)
            ordinary+=1
    assert borderless==6,('expected six chapter 2.5 parallel tables',borderless)
    assert ordinary>0
    print('Verified authored table styles:',ordinary,'ordinary full-grid tables;',borderless,'chapter 2.5 borderless parallel tables;',skipped,'layout/non-content tables skipped.')
if __name__=='__main__':
    import sys
    check(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
