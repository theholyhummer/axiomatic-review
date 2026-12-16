#!/usr/bin/env python3
from __future__ import annotations
import argparse,json
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET

from apply_verified_edits import source_paragraphs
from apply_explanatory_sections import paragraph,pars,plain,splice,DOC,W,W14,M

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/cases-missing-signals.json'

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(a.source) as z:
        old=z.read(DOC)
    root,prior=pars(old)

    expected={}
    sections=[]
    for i,s in enumerate(data['sections']):
        head=f'{0x78E10001+i*0x10:08X}'
        ids=[head]
        expected[head]=s['title']
        for j,t in enumerate(s['paras'],1):
            pid=f'{0x78E10001+i*0x10+j:08X}'
            ids.append(pid); expected[pid]=t
        sections.append((s,ids))

    present=set(expected)&set(prior)
    if present:
        assert present==set(expected),'partial signal application detected'
        for pid,t in expected.items(): assert plain(prior[pid])==t,(pid,plain(prior[pid]),t)
        a.output.write_bytes(a.source.read_bytes())
        report={'status':'already_applied','sections':len(sections),'new_paragraphs':len(expected)}
        a.report.parent.mkdir(parents=True,exist_ok=True)
        a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
        print(json.dumps(report,ensure_ascii=False)); return

    anchors={s['before'] for s,_ in sections}
    loc=source_paragraphs(old,anchors)
    assert set(loc)==anchors,anchors-set(loc)
    patches=[]
    for s,ids in sections:
        pieces=[paragraph(ids[0],s['title'],heading=True)]
        for pid,t in zip(ids[1:],s['paras']):
            pieces.append(paragraph(pid,t,heading=False))
        pos=loc[s['before']].start
        patches.append((pos,pos,b''.join(pieces)))
    new=splice(old,patches)
    nr,after=pars(new)

    assert not set(expected)&set(prior)
    assert set(after)==set(prior)|set(expected)
    for pid,p in prior.items():
        assert ET.tostring(p)==ET.tostring(after[pid]),pid
    for pid,t in expected.items():
        assert plain(after[pid])==t,(pid,plain(after[pid]),t)
    assert [ET.tostring(x) for x in root.iter(M+'oMath')]==[ET.tostring(x) for x in nr.iter(M+'oMath')]
    assert [ET.tostring(x) for x in root.iter(W+'sectPr')]==[ET.tostring(x) for x in nr.iter(W+'sectPr')]
    assert [x.get(W+'id') for x in root.iter(W+'footnoteReference')]==[x.get(W+'id') for x in nr.iter(W+'footnoteReference')]

    body=list(nr.find(W+'body'))
    bodyids=[p.get(W14+'paraId') for p in body]
    for s,ids in sections:
        k=bodyids.index(s['before'])
        assert bodyids[k-len(ids):k]==ids,(s['case_para_id'],ids)
        assert after[ids[0]].find(W+'pPr/'+W+'pStyle').get(W+'val')=='Heading3'

    a.output.parent.mkdir(parents=True,exist_ok=True)
    tmp=a.output.with_suffix('.tmp.docx')
    with ZipFile(a.source) as src,ZipFile(tmp,'w') as dst:
        dst.comment=src.comment
        for member in src.infolist():
            dst.writestr(copy(member),new if member.filename==DOC else src.read(member))
    with ZipFile(a.source) as src,ZipFile(tmp) as dst:
        assert dst.testzip() is None
        assert src.namelist()==dst.namelist()
        assert all(src.read(n)==dst.read(n) for n in src.namelist() if n!=DOC)
    tmp.replace(a.output)

    report={'status':'verified','sections':len(sections),'new_paragraphs':len(expected),
            'case_para_ids':[s['case_para_id'] for s,_ in sections],
            'inserted_para_ids':list(expected)}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(report,ensure_ascii=False))

if __name__=='__main__':
    main()
