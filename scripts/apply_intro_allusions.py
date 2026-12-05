#!/usr/bin/env python3
"""Insert the requested short philosophical allusions in the introduction only."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from apply_explanatory_sections import pars, plain, paragraph, DOC, W, W14, splice
from apply_verified_edits import source_paragraphs
from xml.etree import ElementTree as ET
import json

ROOT=Path(__file__).resolve().parents[1]
def patch(path):
    path=Path(path)
    entries=json.loads((ROOT/'review/intro-allusions.json').read_text(encoding='utf-8'))
    with ZipFile(path) as z:old=z.read(DOC)
    root,prior=pars(old)
    anchors={x['before'] for x in entries}
    assert anchors<=prior.keys()
    loc=source_paragraphs(old,anchors)
    patches=[];added=set()
    for x in entries:
        k=x['id']
        if k in prior:
            assert plain(prior[k])==x['text'],k
        else:
            p=loc[x['before']].start
            patches.append((p,p,paragraph(k,x['text'])))
            added.add(k)
    new=splice(old,patches)
    rr,ps=pars(new)
    assert set(ps)==set(prior)|added
    assert all(ET.tostring(p)==ET.tostring(ps[k]) for k,p in prior.items())
    body=list(rr.find(W+'body'))
    for x in entries:
        p=ps[x['id']]
        assert plain(p)==x['text'] and p.find(W+'pPr/'+W+'pStyle').get(W+'val')=='Normal'
        i=body.index(p)
        assert body[i+1].get(W14+'paraId')==x['before']
    if not added:
        print('Verified four introductory allusions already present.')
        return
    tmp=path.with_suffix('.intro.tmp')
    with ZipFile(path) as z,ZipFile(tmp,'w') as out:
        out.comment=z.comment
        for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
    with ZipFile(path) as z,ZipFile(tmp) as out:
        assert out.testzip() is None and z.namelist()==out.namelist()
        assert all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified four short introductory allusions at their anchors; exact text, Normal style; all previous paragraphs and other package parts preserved.')
