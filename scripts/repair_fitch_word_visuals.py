#!/usr/bin/env python3
from __future__ import annotations
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as ET
from copy import copy
from pathlib import Path
import argparse, hashlib, json

W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
M='http://schemas.openxmlformats.org/officeDocument/2006/math'
NS={'w':W,'m':M}
q=lambda ns,t:f'{{{ns}}}{t}'
qw=lambda t:q(W,t)

def text_of(x):
    return ''.join((e.text or '') for e in x.iter() if e.tag in (qw('t'),q(M,'t')))

def tcpr(tc):
    p=tc.find(qw('tcPr'))
    if p is None:p=ET.SubElement(tc,qw('tcPr'))
    return p

def border_set(tc):
    p=tcpr(tc)
    b=p.find(qw('tcBorders'))
    if b is None:b=ET.SubElement(p,qw('tcBorders'))
    return b

def remove_side(tc,side):
    b=border_set(tc)
    e=b.find(qw(side))
    if e is not None:b.remove(e)

def set_side(tc,side,val='single',sz='10',color='000000'):
    b=border_set(tc)
    e=b.find(qw(side))
    if e is not None:b.remove(e)
    e=ET.SubElement(b,qw(side))
    e.set(qw('val'),val);e.set(qw('sz'),sz);e.set(qw('color'),color)

def set_align_bidi(p,align):
    pr=p.find(qw('pPr'))
    if pr is None:
        pr=ET.Element(qw('pPr'));p.insert(0,pr)
    if pr.find(qw('bidi')) is None:ET.SubElement(pr,qw('bidi'))
    jc=pr.find(qw('jc'))
    if jc is None:jc=ET.SubElement(pr,qw('jc'))
    jc.set(qw('val'),align)

def is_fitch(tbl):
    cap=tbl.find('./w:tblPr/w:tblCaption',NS)
    return cap is not None and 'Fitch' in (cap.get(qw('val')) or '')

def normalize_table(tbl):
    tpr=tbl.find(qw('tblPr'))
    if tpr is None:
        tpr=ET.Element(qw('tblPr'));tbl.insert(0,tpr)
    if tpr.find(qw('bidiVisual')) is None:ET.SubElement(tpr,qw('bidiVisual'))
    jc=tpr.find(qw('jc'))
    if jc is None:jc=ET.SubElement(tpr,qw('jc'))
    jc.set(qw('val'),'center')

    tb=tpr.find(qw('tblBorders'))
    if tb is None:tb=ET.SubElement(tpr,qw('tblBorders'))
    for side in ('top','bottom','left','right','insideH','insideV'):
        old=tb.find(qw(side))
        if old is not None:tb.remove(old)
        e=ET.SubElement(tb,qw(side));e.set(qw('val'),'nil')

    rows=tbl.findall(qw('tr'))
    original=[text_of(tr) for tr in rows]
    for tr in rows:
        cells=tr.findall(qw('tc'))
        if len(cells)<2:continue
        num,stmt=cells[0],cells[-1]

        # Under bidiVisual this is the visible separator between the
        # rightmost line-number column and the Fitch proof body.
        remove_side(num,'right')
        set_side(num,'left','single','10','000000')

        # Never put a vertical border on the statement cell. In RTL it
        # mirrors to the far-left edge and creates the spurious line.
        remove_side(stmt,'left')
        remove_side(stmt,'right')

        # Intermediate narrow cells are the only temporary-scope rails.
        for tc in cells[1:-1]:
            remove_side(tc,'left')

        for p in num.iter(qw('p')):set_align_bidi(p,'center')
        for tc in cells[1:-1]:
            for p in tc.iter(qw('p')):set_align_bidi(p,'center')
        # Arabic proof statements must sit against the logical right edge
        # of their current Fitch scope, not float in the middle of the page.
        for p in stmt.iter(qw('p')):set_align_bidi(p,'right')

    if [text_of(tr) for tr in rows] != original:
        raise ValueError('visible text changed in Fitch table')
    return len(rows)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--audit',type=Path)
    args=ap.parse_args()
    if args.input.resolve()==args.output.resolve():raise SystemExit('input and output must differ')

    with ZipFile(args.input) as zin:root=ET.fromstring(zin.read('word/document.xml'))

    tables=rows=0
    before_text=[]
    for tbl in root.iter(qw('tbl')):
        if is_fitch(tbl):
            before_text.extend(text_of(tr) for tr in tbl.findall(qw('tr')))
            rows+=normalize_table(tbl)
            tables+=1

    after_text=[]
    bad_statement_vertical=0
    bad_alignment=0
    bad_table_borders=0
    for tbl in root.iter(qw('tbl')):
        if not is_fitch(tbl):continue
        tpr=tbl.find(qw('tblPr'))
        tb=tpr.find(qw('tblBorders')) if tpr is not None else None
        if tb is not None:
            for side in ('top','bottom','left','right','insideH','insideV'):
                e=tb.find(qw(side))
                if e is not None and e.get(qw('val')) not in ('nil','none'):
                    bad_table_borders+=1
        for tr in tbl.findall(qw('tr')):
            after_text.append(text_of(tr))
            cells=tr.findall(qw('tc'))
            if len(cells)<2:continue
            stmt=cells[-1]
            bs=stmt.find('./w:tcPr/w:tcBorders',NS)
            if bs is not None:
                for side in ('left','right'):
                    e=bs.find(qw(side))
                    if e is not None and e.get(qw('val')) not in ('nil','none'):
                        bad_statement_vertical+=1
            for p in stmt.iter(qw('p')):
                pr=p.find(qw('pPr'))
                jc=pr.find(qw('jc')) if pr is not None else None
                if jc is None or jc.get(qw('val'))!='right':bad_alignment+=1

    if after_text!=before_text:raise ValueError('Fitch text sequence changed')
    if bad_statement_vertical or bad_alignment or bad_table_borders:
        raise ValueError((bad_statement_vertical,bad_alignment,bad_table_borders))

    xml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(args.input) as zin,ZipFile(args.output,'w',ZIP_DEFLATED) as zout:
        for info in zin.infolist():
            zout.writestr(copy(info),xml if info.filename=='word/document.xml' else zin.read(info.filename))

    with ZipFile(args.input) as a,ZipFile(args.output) as b:
        if a.namelist()!=b.namelist():raise ValueError('DOCX package membership changed')
        for name in a.namelist():
            if name!='word/document.xml' and a.read(name)!=b.read(name):
                raise ValueError(f'unexpected package change {name}')

    audit={
      'input_sha256':hashlib.sha256(args.input.read_bytes()).hexdigest(),
      'output_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),
      'fitch_tables':tables,
      'fitch_rows':rows,
      'visible_text_preserved':True,
      'statement_vertical_borders':0,
      'statement_alignment':'right',
      'table_outer_borders':0,
      'root_rail':'left border of number cell under bidiVisual',
    }
    if args.audit:
        args.audit.parent.mkdir(parents=True,exist_ok=True)
        args.audit.write_text(json.dumps(audit,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(audit,ensure_ascii=False))

if __name__=='__main__':main()
