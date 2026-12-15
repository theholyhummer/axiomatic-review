#!/usr/bin/env python3
from __future__ import annotations
import argparse,hashlib,json
from copy import copy
from pathlib import Path
from zipfile import ZipFile,ZIP_DEFLATED
from lxml import etree as E
ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'review/paradox-originality-verbality-signal.json'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
XML='{http://www.w3.org/XML/1998/namespace}'
FONT='Lotus Light'
def text_of(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def by_pid(root,pid):
    xs=[p for p in root.iter(W+'p') if p.get(W14+'paraId')==pid]
    assert len(xs)<=1,(pid,len(xs))
    return xs[0] if xs else None
def top(body,node):
    x=node
    while x.getparent() is not body:
        x=x.getparent();assert x is not None
    return x
def run(text,bold=False):
    r=E.Element(W+'r');rp=E.SubElement(r,W+'rPr');rf=E.SubElement(rp,W+'rFonts')
    for k in ('ascii','hAnsi','cs','eastAsia'):rf.set(W+k,FONT)
    for tag in ('sz','szCs'):
        x=E.SubElement(rp,W+tag);x.set(W+'val','28')
    rtl=E.SubElement(rp,W+'rtl');rtl.set(W+'val','1')
    if bold:
        for tag in ('b','bCs'):
            x=E.SubElement(rp,W+tag);x.set(W+'val','1')
    t=E.SubElement(r,W+'t')
    if text[:1].isspace() or text[-1:].isspace():t.set(XML+'space','preserve')
    t.text=text;return r
def para(d):
    p=E.Element(W+'p');p.set(W14+'paraId',d['para_id']);p.set(W14+'textId','77777777')
    pp=E.SubElement(p,W+'pPr');ps=E.SubElement(pp,W+'pStyle');ps.set(W+'val','Normal')
    bidi=E.SubElement(pp,W+'bidi');bidi.set(W+'val','1')
    jc=E.SubElement(pp,W+'jc');jc.set(W+'val','center')
    sp=E.SubElement(pp,W+'spacing');sp.set(W+'after','80');sp.set(W+'line','285');sp.set(W+'lineRule','auto')
    p.append(run(d['title']+': ',True));p.append(run(d['text']));return p
def verify(root,d):
    p=by_pid(root,d['para_id']);assert p is not None,d['para_id']
    assert text_of(p)==d['title']+': '+d['text'],text_of(p)
    body=root.find(W+'body');anchor=by_pid(root,d['before']);assert anchor is not None,d['before']
    assert body.index(top(body,p))<body.index(top(body,anchor))
    # It must be the last visible paragraph before the first proof section.
    pos=body.index(top(body,anchor));prior=[]
    for x in body[max(0,pos-4):pos]:
        prior.extend(q for q in x.iter(W+'p') if text_of(q))
    assert prior and prior[-1].get(W14+'paraId')==d['para_id'],[(q.get(W14+'paraId'),text_of(q)[:50]) for q in prior]
    return {'status':'verified','para_id':d['para_id'],'before':d['before'],'text':d['text']}
def patch(inp,out,report):
    d=json.loads(DATA.read_text(encoding='utf-8'))
    with ZipFile(inp) as zin:
        root=E.fromstring(zin.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True));body=root.find(W+'body')
        old=by_pid(root,d['para_id'])
        if old is not None:body.remove(top(body,old))
        anchor=by_pid(root,d['before']);assert anchor is not None,d['before'];at=body.index(top(body,anchor));body.insert(at,para(d))
        result=verify(root,d);xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(out,'w',ZIP_DEFLATED) as zout:
            for info in zin.infolist():zout.writestr(copy(info),xml if info.filename==DOC else zin.read(info.filename))
    with ZipFile(out) as z:assert z.testzip() is None
    result['sha256']=hashlib.sha256(out.read_bytes()).hexdigest();report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
def main():
    p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--report',type=Path,required=True);a=p.parse_args();patch(a.input,a.output,a.report)
if __name__=='__main__':main()
