#!/usr/bin/env python3
from __future__ import annotations
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as ET
import argparse, hashlib, json

W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
W14='http://schemas.microsoft.com/office/word/2010/wordml'
M='http://schemas.openxmlformats.org/officeDocument/2006/math'
XML='http://www.w3.org/XML/1998/namespace'
NS={'w':W,'w14':W14,'m':M}
q=lambda ns,t:f'{{{ns}}}{t}'
qw=lambda t:q(W,t)

QABLI_START='18849105'   # document:00374
QABLI_CENTRAL='003577AF' # document:00604

FIRST_FIVE={
 '1D3B2888':1,  # القضية صفر 1
 '49F5241E':1,  # القضية صفر 2
 '2D4BCF92':2,  # القضية صفر 3
 '23C81157':1,  # القضية صفر 4
 '42580145':2,  # القضية صفر 5
}

AXIOM1_BODY='2CA1352B'
AXIOM1_JUSTIFICATION=[
 '3F817409','644D46B3','039E1B2C','638507CD','018932BF','076C72C0',
 '667AED6A','14F2F3A9','477A44A7','38A8A597','38E5736A','29CE1762'
]
AXIOM1_CITATION=' (بالاستناد إلى قبلي ناقص 1 ت1 وت2).'

def text_of(x):
    return ''.join((e.text or '') for e in x.iter() if e.tag in (qw('t'),q(M,'t')))

def pid(p):
    return p.get(q(W14,'paraId'))

def get_body(root):
    return root.find(qw('body'))

def find_top_child_by_pid(body, wanted):
    for i,x in enumerate(body):
        for p in x.iter(qw('p')):
            if pid(p)==wanted:
                return i,x
    raise ValueError(f'paragraph id not found: {wanted}')

def table_for_anchor(root,anchor):
    pp=root.xpath(f'//w:p[@w14:paraId="{anchor}"]',namespaces=NS)
    if len(pp)!=1:
        raise ValueError(f'anchor {anchor}: {len(pp)} paragraphs')
    x=pp[0]
    while x is not None and x.tag!=qw('tbl'):
        x=x.getparent()
    if x is None:
        raise ValueError(f'anchor {anchor} is not in a table')
    return x

def is_qabli_fitch(tbl):
    cap=tbl.find('./w:tblPr/w:tblCaption',NS)
    return cap is not None and cap.get(qw('val'))=='QabliFitch'

def ensure_caption(tbl):
    pr=tbl.find(qw('tblPr'))
    if pr is None:
        pr=ET.Element(qw('tblPr'));tbl.insert(0,pr)
    cap=pr.find(qw('tblCaption'))
    if cap is None:
        cap=ET.SubElement(pr,qw('tblCaption'));cap.set(qw('val'),'QabliFitch')
    return cap

def set_border(tc,side,val='single',sz='12',color='000000'):
    pr=tc.find(qw('tcPr'))
    if pr is None:
        pr=ET.SubElement(tc,qw('tcPr'))
    bs=pr.find(qw('tcBorders'))
    if bs is None:
        bs=ET.SubElement(pr,qw('tcBorders'))
    old=bs.find(qw(side))
    if old is not None:
        bs.remove(old)
    e=ET.SubElement(bs,qw(side))
    e.set(qw('val'),val);e.set(qw('sz'),sz);e.set(qw('color'),color)

def remove_border(tc,side):
    pr=tc.find(qw('tcPr'))
    if pr is None:return
    bs=pr.find(qw('tcBorders'))
    if bs is None:return
    old=bs.find(qw(side))
    if old is not None:bs.remove(old)

def ensure_rtl_font(p):
    pr=p.find(qw('pPr'))
    if pr is None:
        pr=ET.Element(qw('pPr'));p.insert(0,pr)
    if pr.find(qw('bidi')) is None:
        ET.SubElement(pr,qw('bidi'))
    jc=pr.find(qw('jc'))
    if jc is None:
        jc=ET.SubElement(pr,qw('jc'))
    jc.set(qw('val'),'right')
    for r in p.iter(qw('r')):
        if not list(r.iter(qw('t'))):continue
        rp=r.find(qw('rPr'))
        if rp is None:
            rp=ET.Element(qw('rPr'));r.insert(0,rp)
        rf=rp.find(qw('rFonts'))
        if rf is None:
            rf=ET.Element(qw('rFonts'));rp.insert(0,rf)
        for k in ('ascii','hAnsi','eastAsia','cs'):rf.set(qw(k),'Traditional Arabic')
        if rp.find(qw('rtl')) is None:ET.SubElement(rp,qw('rtl'))

def apply_visible_root_fitch(tbl, separator_row=1, label=''):
    if not is_qabli_fitch(tbl):
        raise ValueError('target table is not QabliFitch')
    rows=tbl.findall(qw('tr'))
    if not rows:return
    originals=[''.join(text_of(tc) for tc in tr.findall(qw('tc'))) for tr in rows]

    for tr in rows:
        cells=tr.findall(qw('tc'))
        if len(cells)<2:
            raise ValueError('Fitch row lacks text cell')
        statement=cells[-1]
        # Root Fitch spine: visible even when there is no temporary subproof.
        set_border(statement,'right','single','12','000000')
        # Existing horizontal separators are rebuilt only at the chosen setup line.
        remove_border(statement,'bottom')
        for p in tr.iter(qw('p')):ensure_rtl_font(p)

    sep=rows[max(0,min(separator_row,len(rows))-1)]
    set_border(sep.findall(qw('tc'))[-1],'bottom','single','12','000000')

    cap=ensure_caption(tbl)
    cap.set(qw('descr'),f'Visible root Fitch rail; separator after line {separator_row}; {label}')

    now=[''.join(text_of(tc) for tc in tr.findall(qw('tc'))) for tr in rows]
    if now!=originals:
        raise ValueError('visible proof text changed while formatting')

def definition_proof_tables(root):
    body=get_body(root)
    start,_=find_top_child_by_pid(body,QABLI_START)
    end,_=find_top_child_by_pid(body,QABLI_CENTRAL)
    targets=[]
    awaiting=False
    last_heading=''
    for x in list(body)[start:end]:
        if x.tag==qw('p'):
            t=text_of(x).strip()
            if t.startswith('التعريف') or t.startswith('تعريف '):
                awaiting=True
                last_heading=t
            elif t.startswith('القضية') or t.startswith('قبلي '):
                awaiting=False
            elif awaiting and (t.startswith('اعتراض') or t.startswith('تنويه') or t.startswith('ملحوظة')) and not t.startswith('إثبات'):
                # Commentary after a completed definition means there is no
                # numbered proof table still waiting for this heading.
                pass
        elif x.tag==qw('tbl') and awaiting:
            if is_qabli_fitch(x):
                targets.append((x,last_heading))
            awaiting=False
    return targets

def append_text_to_paragraph(p, text):
    if text in text_of(p):
        return
    runs=p.findall(qw('r'))
    r=ET.Element(qw('r'))
    if runs and runs[-1].find(qw('rPr')) is not None:
        r.append(deepcopy(runs[-1].find(qw('rPr'))))
    t=ET.SubElement(r,qw('t'));t.text=text;t.set(q(XML,'space'),'preserve')
    p.append(r)

def relink_axiom1(root):
    pp=root.xpath(f'//w:p[@w14:paraId="{AXIOM1_BODY}"]',namespaces=NS)
    if len(pp)!=1:raise ValueError('axiom 1 body missing')
    append_text_to_paragraph(pp[0],AXIOM1_CITATION)
    removed=[]
    for anchor in AXIOM1_JUSTIFICATION:
        xs=root.xpath(f'//w:p[@w14:paraId="{anchor}"]',namespaces=NS)
        if not xs:
            continue
        if len(xs)!=1:raise ValueError(f'duplicate axiom justification anchor {anchor}')
        p=xs[0];parent=p.getparent()
        # These paragraphs are top-level in the source; refuse to delete hidden table content.
        if parent.tag!=qw('body'):
            raise ValueError(f'axiom justification {anchor} is unexpectedly nested')
        parent.remove(p);removed.append(anchor)
    return removed

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    ap.add_argument('--audit',type=Path)
    args=ap.parse_args()
    if args.input.resolve()==args.output.resolve():
        raise SystemExit('input and output must differ')

    with ZipFile(args.input) as zin:
        root=ET.fromstring(zin.read('word/document.xml'))

    first_five_count=0
    for anchor,sep in FIRST_FIVE.items():
        tbl=table_for_anchor(root,anchor)
        apply_visible_root_fitch(tbl,sep,f'first-five anchor {anchor}')
        first_five_count+=1

    defs=definition_proof_tables(root)
    seen=set()
    for tbl,heading in defs:
        ident=id(tbl)
        if ident in seen:continue
        seen.add(ident)
        # Definition proofs in this section begin from their source/material line.
        apply_visible_root_fitch(tbl,1,f'definition proof {heading}')

    removed=relink_axiom1(root)

    xml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(args.input) as zin, ZipFile(args.output,'w',ZIP_DEFLATED) as zout:
        for info in zin.infolist():
            zout.writestr(copy(info),xml if info.filename=='word/document.xml' else zin.read(info.filename))

    with ZipFile(args.input) as a, ZipFile(args.output) as b:
        if a.namelist()!=b.namelist():raise ValueError('DOCX package membership changed')
        for name in a.namelist():
            if name!='word/document.xml' and a.read(name)!=b.read(name):
                raise ValueError(f'unexpected package change {name}')

    result={
      'input_sha256':hashlib.sha256(args.input.read_bytes()).hexdigest(),
      'output_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),
      'first_five_visible_fitch_tables':first_five_count,
      'definition_fitch_tables':len(defs),
      'axiom1_reference':'قبلي ناقص 1 ت1 وت2',
      'axiom1_removed_justification_paragraphs':removed,
    }
    if args.audit:
        args.audit.parent.mkdir(parents=True,exist_ok=True)
        args.audit.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))

if __name__=='__main__':
    main()
