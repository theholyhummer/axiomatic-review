#!/usr/bin/env python3
"""Replace already-inserted explanatory section text from the canonical manifest."""
from __future__ import annotations
import argparse,json
from copy import copy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/explanatory-sections.json'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
XML='{http://www.w3.org/XML/1998/namespace}'

def text_of(p):
    return ''.join(t.text or '' for t in p.iter(W+'t'))

def replace_text(p,new):
    assert not list(p.iter(W+'fldChar')) and not list(p.iter(W+'instrText'))
    ts=list(p.iter(W+'t'))
    assert ts,'paragraph has no text runs'
    for i,t in enumerate(ts):
        t.text=new if i==0 else ''
        if i==0 and (new[:1].isspace() or new[-1:].isspace()):
            t.set(XML+'space','preserve')
        elif XML+'space' in t.attrib:
            del t.attrib[XML+'space']

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    a=ap.parse_args()
    data=json.loads(MANIFEST.read_text(encoding='utf-8'))
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True))
        by={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
        changed=[];verified=[]
        for i,s in enumerate(data['sections']):
            title=f'{0x76E00001+i*16:08X}'
            assert title in by,(i,title)
            assert text_of(by[title]).strip()==s['title'],(title,text_of(by[title]),s['title'])
            for j,t in enumerate(s['paras'],1):
                pid=f'{0x76E00001+i*16+j:08X}'
                assert pid in by,(i,j,pid)
                old=text_of(by[pid])
                if old!=t:
                    replace_text(by[pid],t);changed.append({'para_id':pid,'old':old,'new':t,'anchor':s['before']})
                verified.append(pid)
        new=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        a.output.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for item in z.infolist():
                out.writestr(copy(item),new if item.filename==DOC else z.read(item.filename))
    with ZipFile(a.output) as z: assert z.testzip() is None
    report={'status':'verified','changed':len(changed),'verified':len(verified),'records':changed}
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:report[k] for k in ('status','changed','verified')},ensure_ascii=False))

if __name__=='__main__':
    main()
