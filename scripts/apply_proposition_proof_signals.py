#!/usr/bin/env python3
from __future__ import annotations
import argparse, hashlib, json
from copy import copy
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as E
from apply_chapter_one_sections import pid as section_pid, plan as section_plan

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/proposition-proof-signals-0-9.json'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/officeDocument/2006/wordml}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
XML='{http://www.w3.org/XML/1998/namespace}'
BODY_FONT='Lotus Light'
TITLE_FONT='A Jannat LT'
BASE=0x77E90000

def text_of(node): return ''.join(t.text or '' for t in node.iter(W+'t')).strip()
def setv(parent,tag,val):
    x=parent.find(W+tag)
    if x is None: x=E.SubElement(parent,W+tag)
    x.set(W+'val',str(val)); return x
def run(text,font,size,bold=False):
    r=E.Element(W+'r');rp=E.SubElement(r,W+'rPr');rf=E.SubElement(rp,W+'rFonts')
    for k in ('ascii','hAnsi','cs','eastAsia'):rf.set(W+k,font)
    setv(rp,'sz',size);setv(rp,'szCs',size);setv(rp,'rtl',1)
    if bold:setv(rp,'b',1);setv(rp,'bCs',1)
    lang=E.SubElement(rp,W+'lang');lang.set(W+'val','ar-SA');lang.set(W+'bidi','ar-SA')
    t=E.SubElement(r,W+'t')
    if text[:1].isspace() or text[-1:].isspace():t.set(XML+'space','preserve')
    t.text=text;return r
def paragraph(pid,text,heading=False):
    p=E.Element(W+'p');p.set(W14+'paraId',pid);p.set(W14+'textId','77777777');pp=E.SubElement(p,W+'pPr')
    ps=E.SubElement(pp,W+'pStyle');ps.set(W+'val','Heading3' if heading else 'Normal')
    if heading:setv(pp,'keepNext',1);setv(pp,'keepLines',1)
    setv(pp,'bidi',1);setv(pp,'snapToGrid',0);setv(pp,'jc','center')
    sp=E.SubElement(pp,W+'spacing');sp.set(W+'before','120' if heading else '0');sp.set(W+'after','55' if heading else '80');sp.set(W+'line','285');sp.set(W+'lineRule','auto')
    if not heading:setv(pp,'outlineLvl',9)
    p.append(run(text,TITLE_FONT if heading else BODY_FONT,30 if heading else 28,heading));return p
def index_by_pid(root):
    out={}
    for p in root.iter(W+'p'):
        k=p.get(W14+'paraId')
        if k:assert k not in out,k;out[k]=p
    return out
def body_child(body,node):
    x=node
    while x.getparent() is not body:
        x=x.getparent()
        if x is None:raise AssertionError('anchor outside body')
    return x
def signal_ids(i,n):
    b=BASE+i*0x20
    return [f'{b:08X}']+[f'{b+j:08X}' for j in range(1,n+1)]
def section_starts():
    return {s['anchor']:section_pid(0x200+i*0x20) for i,s in enumerate(section_plan()['sections'])}
def boundary(by,anchor,starts):
    return by.get(starts.get(anchor),by[anchor])
def managed_ids(i):
    b=BASE+i*0x20
    return {f'{b+j:08X}' for j in range(0,0x20)}
def verify(root,data):
    body=root.find(W+'body');by=index_by_pid(root);starts=section_starts()
    assert [s['number'] for s in data['sections']]==list(range(10))
    for i,s in enumerate(data['sections']):
        pids=signal_ids(i,len(s['paras']));expected=[data['title'],*s['paras']]
        for k,t in zip(pids,expected):
            assert k in by,(i,k);assert text_of(by[k])==t,(i,k)
        top=body_child(body,boundary(by,s['before'],starts));pos=body.index(top);seen=[]
        for x in body[max(0,pos-len(pids)):pos]:
            seen.extend(p.get(W14+'paraId') for p in x.iter(W+'p') if p.get(W14+'paraId'))
        assert seen[-len(pids):]==pids,(s['number'],s['before'],seen[-len(pids):],pids)
def patch(inp,out,report):
    data=json.loads(MANIFEST.read_text(encoding='utf-8'));starts=section_starts();out.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(inp) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True));body=root.find(W+'body');by=index_by_pid(root)
        math_before=[E.tostring(x) for x in root.iter(M+'oMath')]
        inserted=replaced=0
        for i,s in enumerate(data['sections']):
            assert s['before'] in by,(i,s['before'])
            stale=[]
            mids=managed_ids(i)
            for child in list(body):
                cp=[p.get(W14+'paraId') for p in child.iter(W+'p') if p.get(W14+'paraId')]
                if cp and any(k in mids for k in cp):
                    assert all(k in mids for k in cp),(i,cp);stale.append(child)
            had=bool(stale)
            for child in stale:body.remove(child)
            by=index_by_pid(root);pids=signal_ids(i,len(s['paras']))
            assert not set(pids)&set(by)
            top=body_child(body,boundary(by,s['before'],starts));pos=body.index(top)
            block=[paragraph(pids[0],data['title'],True)]+[paragraph(k,t) for k,t in zip(pids[1:],s['paras'])]
            for p in block:body.insert(pos,p);pos+=1
            inserted+=int(not had);replaced+=int(had);by=index_by_pid(root)
        verify(root,data)
        assert math_before==[E.tostring(x) for x in root.iter(M+'oMath')]
        new=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(out,'w',ZIP_DEFLATED) as w:
            for info in z.infolist():w.writestr(copy(info),new if info.filename==DOC else z.read(info.filename))
    with ZipFile(out) as z:assert z.testzip() is None
    result={'status':'verified','range':'propositions-0-9','signals':len(data['sections']),'inserted':inserted,'replaced':replaced,'anchors':[s['before'] for s in data['sections']],'paragraph_ids':[signal_ids(i,len(s['paras'])) for i,s in enumerate(data['sections'])],'math_preserved':True,'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}
    report.parent.mkdir(parents=True,exist_ok=True);report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args();patch(a.input,a.output,a.report)
if __name__=='__main__':main()
