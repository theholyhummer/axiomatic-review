#!/usr/bin/env python3
from __future__ import annotations
import argparse, hashlib, json
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as E

from apply_chapter_zero_sections import pid as section_pid, plan as section_plan

ROOT=Path(__file__).resolve().parents[1]
MANIFEST=ROOT/'review/preliminaries-proof-signals.json'
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
XML='{http://www.w3.org/XML/1998/namespace}'
BODY_FONT='Lotus Light'
TITLE_FONT='A Jannat LT'

def text_of(node): return ''.join(t.text or '' for t in node.iter(W+'t')).strip()
def setv(parent,tag,val):
    x=parent.find(W+tag)
    if x is None: x=E.SubElement(parent,W+tag)
    x.set(W+'val',str(val)); return x
def run(text,font,size,bold=False):
    r=E.Element(W+'r'); rp=E.SubElement(r,W+'rPr'); rf=E.SubElement(rp,W+'rFonts')
    for k in ('ascii','hAnsi','cs','eastAsia'): rf.set(W+k,font)
    setv(rp,'sz',size); setv(rp,'szCs',size); setv(rp,'rtl',1)
    if bold: setv(rp,'b',1); setv(rp,'bCs',1)
    lang=E.SubElement(rp,W+'lang'); lang.set(W+'val','ar-SA'); lang.set(W+'bidi','ar-SA')
    t=E.SubElement(r,W+'t')
    if text[:1].isspace() or text[-1:].isspace(): t.set(XML+'space','preserve')
    t.text=text; return r
def paragraph(pid,text,heading=False):
    p=E.Element(W+'p'); p.set(W14+'paraId',pid); p.set(W14+'textId','77777777'); pp=E.SubElement(p,W+'pPr')
    ps=E.SubElement(pp,W+'pStyle'); ps.set(W+'val','Heading3' if heading else 'Normal')
    if heading:
        setv(pp,'keepNext',1); setv(pp,'keepLines',1)
    setv(pp,'bidi',1); setv(pp,'snapToGrid',0)
    sp=E.SubElement(pp,W+'spacing'); sp.set(W+'before','120' if heading else '0'); sp.set(W+'after','55' if heading else '80'); sp.set(W+'line','285'); sp.set(W+'lineRule','auto')
    setv(pp,'jc','center')
    if not heading: setv(pp,'outlineLvl',9)
    p.append(run(text,TITLE_FONT if heading else BODY_FONT,30 if heading else 28,heading)); return p
def body_child(body,node):
    x=node
    while x.getparent() is not body:
        x=x.getparent()
        if x is None: raise AssertionError('anchor is outside body')
    return x
def index_by_pid(root):
    out={}
    for p in root.iter(W+'p'):
        pid=p.get(W14+'paraId')
        if pid: assert pid not in out,pid; out[pid]=p
    return out
def signal_ids(i,nparas):
    base=0x76EB0000+i*0x20
    return [f'{base:08X}']+[f'{base+j:08X}' for j in range(1,nparas+1)]
def row_ids(): return [f'{0x76EBF000+i:08X}' for i in range(4)]
def replace_cell_paragraph(cell,pid,text):
    ps=list(cell.iter(W+'p')); assert ps,'table cell without paragraph'; p=ps[0]
    p.set(W14+'paraId',pid); p.set(W14+'textId','77777777'); pp=p.find(W+'pPr')
    for child in list(p):
        if child is not pp: p.remove(child)
    p.append(run(text,BODY_FONT,28,True))
    for extra in ps[1:]:
        parent=extra.getparent()
        if parent is not None: parent.remove(extra)
def ensure_front_row(root,data):
    wanted=data['front_row']; signal=[]; template=None
    for tr in root.iter(W+'tr'):
        cells=tr.findall(W+'tc')
        if len(cells) not in (4,5): continue
        vals=[text_of(c) for c in cells]
        if vals and vals[0]=='إشارة - برهان': signal.append(tr)
        if vals and vals[0]=='إشارة - توضيح': template=tr
    assert len(signal)<=1,len(signal)
    if signal:
        cells=signal[0].findall(W+'tc')
        if len(cells)==5: cells=cells[:3]+cells[4:]
        for cell,pid,val in zip(cells,row_ids(),wanted): replace_cell_paragraph(cell,pid,val)
        return False
    assert template is not None,'front terminology row for إشارة - توضيح not found'
    new=deepcopy(template)
    for cell,pid,val in zip(new.findall(W+'tc'),row_ids(),wanted): replace_cell_paragraph(cell,pid,val)
    parent=template.getparent(); parent.insert(parent.index(template)+1,new); return True
def section_starts():
    return {section['anchor']: section_pid(0x200 + i * 0x20)
            for i, section in enumerate(section_plan()['sections'])}


def signal_boundary(by, anchor, starts):
    # At a section break the heading and prelude belong to the next unit.
    # Use the first of those paragraphs when the layout has already added it.
    return by.get(starts.get(anchor), by[anchor])


def verify_signal_block(root,data):
    body=root.find(W+'body'); by=index_by_pid(root); starts=section_starts()
    for i,s in enumerate(data['sections']):
        pids=signal_ids(i,len(s['paras'])); expected=[data['title'],*s['paras']]
        for pid,t in zip(pids,expected): assert pid in by,(i,pid); assert text_of(by[pid])==t,(i,pid)
        top=body_child(body,signal_boundary(by,s['before'],starts)); pos=body.index(top); seen=[]
        for x in body[max(0,pos-len(pids)):pos]:
            seen.extend(p.get(W14+'paraId') for p in x.iter(W+'p') if p.get(W14+'paraId'))
        assert seen[-len(pids):]==pids,(s['before'],seen[-len(pids):],pids)
def patch(inp,out,report):
    data=json.loads(MANIFEST.read_text(encoding='utf-8')); starts=section_starts(); out.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(inp) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True)); body=root.find(W+'body'); by=index_by_pid(root)
        row_added=ensure_front_row(root,data); by=index_by_pid(root); inserted=0; replaced=0
        for i,s in enumerate(data['sections']):
            pids=signal_ids(i,len(s['paras']))
            base=0x76EB0000+i*0x20
            managed={f'{base+j:08X}' for j in range(0,0x20)}
            assert s['before'] in by,s['before']
            stale=[]
            for child in list(body):
                child_pids=[p.get(W14+'paraId') for p in child.iter(W+'p') if p.get(W14+'paraId')]
                if child_pids and any(pid in managed for pid in child_pids):
                    assert all(pid in managed for pid in child_pids),(i,child_pids)
                    stale.append(child)
            had=bool(stale)
            for child in stale: body.remove(child)
            by=index_by_pid(root)
            assert not set(pids)&set(by)
            top=body_child(body,signal_boundary(by,s['before'],starts)); pos=body.index(top)
            block=[paragraph(pids[0],data['title'],True)]+[paragraph(pid,t) for pid,t in zip(pids[1:],s['paras'])]
            for p in block: body.insert(pos,p); pos+=1
            replaced+=int(had); inserted+=int(not had); by=index_by_pid(root)
        verify_signal_block(root,data)
        matches=[]
        for tr in root.iter(W+'tr'):
            cells=tr.findall(W+'tc')
            if len(cells)==5: cells=cells[:3]+cells[4:]
            if len(cells)==4 and [text_of(c) for c in cells]==data['front_row']: matches.append(tr)
        assert len(matches)==1,len(matches)
        new=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(out,'w',ZIP_DEFLATED) as w:
            for info in z.infolist(): w.writestr(info,new if info.filename==DOC else z.read(info.filename))
    with ZipFile(out) as z: assert z.testzip() is None
    result={'status':'verified','sections':len(data['sections']),'inserted_sections':inserted,'replaced_sections':replaced,'front_row_added':row_added,'front_row':data['front_row'],'anchors':[s['before'] for s in data['sections']],'paragraph_ids':[signal_ids(i,len(s['paras'])) for i,s in enumerate(data['sections'])],'sha256':hashlib.sha256(out.read_bytes()).hexdigest()}
    report.parent.mkdir(parents=True,exist_ok=True); report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8'); print(json.dumps(result,ensure_ascii=False))
def main():
    ap=argparse.ArgumentParser(); ap.add_argument('input',type=Path); ap.add_argument('output',type=Path); ap.add_argument('--report',type=Path,required=True); a=ap.parse_args(); patch(a.input,a.output,a.report)
if __name__=='__main__': main()
