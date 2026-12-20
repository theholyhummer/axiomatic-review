#!/usr/bin/env python3
"""Apply the authorized introduction additions and their exact-text revisions."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from apply_explanatory_sections import pars, plain, paragraph, DOC, W, W14, splice
from apply_verified_edits import source_paragraphs
from xml.etree import ElementTree as ET
import json,re
from xml.sax.saxutils import escape

ROOT=Path(__file__).resolve().parents[1]
def patch(path):
    path=Path(path)
    entries=json.loads((ROOT/'review/intro-allusions.json').read_text(encoding='utf-8'))
    with ZipFile(path) as z:old=z.read(DOC)
    root,prior=pars(old)
    anchors={x['before'] for x in entries}
    assert anchors<=prior.keys()
    loc=source_paragraphs(old,anchors)
    patches=[];added=set();updated=set()
    existing={x['id'] for x in entries if x['id'] in prior}
    existing_loc=source_paragraphs(old,existing) if existing else {}
    for x in entries:
        k=x['id']
        if k in prior:
            # These paraIds are reserved to intro-allusions.json; the stable
            # paragraph identity is the ownership guard. Later prose passes
            # may alter wording, so regenerate the canonical target here
            # instead of comparing against a historical wording whitelist.
            if plain(prior[k])!=x['text']:
                p=existing_loc[k]
                if k=='76E60004' and prior[k].find(W+'pPr/'+W+'sectPr') is not None:
                    # The last introductory paragraph now carries its closing section.
                    # Keep its actual properties, section, and all nontext nodes.
                    raw=old[p.start:p.stop]
                    one=re.compile(rb'(<w:t(?:\s+[^<>]*?)?>)([^<>]+)(</w:t>)',re.DOTALL)
                    assert len(list(one.finditer(raw)))==1, 'unexpected ending paragraph run shape'
                    patch=one.sub(lambda m:m[1]+escape(x['text']).encode('utf-8')+m[3],raw)
                    patches.append((p.start,p.stop,patch))
                else:
                    patches.append((p.start,p.stop,paragraph(k,x['text'])))
                updated.add(k)
        else:
            p=loc[x['before']].start
            patches.append((p,p,paragraph(k,x['text'])))
            added.add(k)
    new=splice(old,patches)
    rr,ps=pars(new)
    assert set(ps)==set(prior)|added
    assert all(ET.tostring(p)==ET.tostring(ps[k]) for k,p in prior.items() if k not in updated)
    body=list(rr.find(W+'body'))
    for x in entries:
        p=ps[x['id']]
        assert plain(p)==x['text'] and p.find(W+'pPr/'+W+'pStyle').get(W+'val')=='Normal'
        if x['id']=='76E60004' and x['id'] in prior and prior[x['id']].find(W+'pPr/'+W+'sectPr') is not None:
            assert ET.tostring(p.find(W+'pPr'))==ET.tostring(prior[x['id']].find(W+'pPr'))
        if x.get('required_phrase'):
            assert x['required_phrase'] in plain(p),(x['id'],'required allusion missing')
        i=body.index(p)
        assert body[i+1].get(W14+'paraId')==x['before']
    if not added and not updated:
        print('Verified introductory additions already present.')
        return
    tmp=path.with_suffix('.intro.tmp')
    with ZipFile(path) as z,ZipFile(tmp,'w') as out:
        out.comment=z.comment
        for item in z.infolist():out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
    with ZipFile(path) as z,ZipFile(tmp) as out:
        assert out.testzip() is None and z.namelist()==out.namelist()
        assert all(z.read(k)==out.read(k) for k in z.namelist() if k!=DOC)
    tmp.replace(path)
    print('Verified introductory additions at their anchors; exact text, Normal style; all unrelated paragraphs and package parts preserved.')
