#!/usr/bin/env python3
from __future__ import annotations
from copy import copy
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as ET
import argparse, hashlib

W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
W14='http://schemas.microsoft.com/office/word/2010/wordml'
M='http://schemas.openxmlformats.org/officeDocument/2006/math'
NS={'w':W,'w14':W14,'m':M}
q=lambda ns,t:f'{{{ns}}}{t}'
qw=lambda t:q(W,t)

# First five propositions of Qabli -1.
# Value = last setup/premise line before the direct derivation.
TARGETS={
 '1D3B2888':1,   # القضية صفر 1
 '49F5241E':1,   # القضية صفر 2
 '2D4BCF92':2,   # القضية صفر 3
 '23C81157':1,   # القضية صفر 4
 '42580145':2,   # القضية صفر 5
 # definitions occurring inside the same early block
 '00E808DE':1,   # التعريف صفر ش
 '1CCB29BC':1,   # التعريف 1*
 '23D6429E':1,   # التعريف 2*
 '1CDC889C':4,   # التعريف 3*
}

AXIOM_PID='655A7DD2'
AXIOM_OLD='المسلّمات: م١ امتناع اجتماع الحكم ورفعه القاطع في عين الجهة، من جهة إعمال النفي في متعلّقه المتحقّق (قبلي ناقص ٢، المتقدّم رتبةً).'
AXIOM_NEW='المسلّمات: م١ امتناع اجتماع الحكم ورفعه القاطع في عين الجهة (قبلي ناقص ٢).'

def text_of(x):
    return ''.join((e.text or '') for e in x.iter() if e.tag in (qw('t'),q(M,'t')))

def pid(p):
    return p.get(q(W14,'paraId'))

def table_for_anchor(root,anchor):
    pp=root.xpath(f'//w:p[@w14:paraId="{anchor}"]',namespaces=NS)
    if len(pp)!=1:
        raise ValueError(f'anchor {anchor}: {len(pp)} paragraphs')
    x=pp[0]
    while x is not None and x.tag!=qw('tbl'):
        x=x.getparent()
    if x is None:
        raise ValueError(f'anchor {anchor} is not in a Fitch table')
    return x

def set_border(tc,side,val='single',sz='10',color='000000'):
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

def replace_paragraph_prefix(root,para_id,old,new):
    pp=root.xpath(f'//w:p[@w14:paraId="{para_id}"]',namespaces=NS)
    if len(pp)!=1:
        raise ValueError(f'paragraph {para_id}: {len(pp)}')
    p=pp[0]
    texts=list(p.iter(qw('t')))
    full=''.join(t.text or '' for t in texts)
    if not full.startswith(old):
        raise ValueError(f'expected axiom prefix not found: {full!r}')
    updated=new+full[len(old):]
    if not texts:
        raise ValueError('axiom paragraph has no text nodes')
    texts[0].text=updated
    for t in texts[1:]:
        t.text=''
    return full,updated

def clear_cell_borders(tc):
    pr=tc.find(qw('tcPr'))
    if pr is None:
        return
    bs=pr.find(qw('tcBorders'))
    if bs is None:
        return
    for e in list(bs):
        bs.remove(e)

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
        if not list(r.iter(qw('t'))):
            continue
        rp=r.find(qw('rPr'))
        if rp is None:
            rp=ET.Element(qw('rPr'));r.insert(0,rp)
        rf=rp.find(qw('rFonts'))
        if rf is None:
            rf=ET.Element(qw('rFonts'));rp.insert(0,rf)
        for k in ('ascii','hAnsi','eastAsia','cs'):
            rf.set(qw(k),'Traditional Arabic')
        if rp.find(qw('rtl')) is None:
            ET.SubElement(rp,qw('rtl'))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    if args.input.resolve()==args.output.resolve():
        raise SystemExit('input and output must differ')

    with ZipFile(args.input) as zin:
        root=ET.fromstring(zin.read('word/document.xml'))

    axiom_before,axiom_after=replace_paragraph_prefix(root,AXIOM_PID,AXIOM_OLD,AXIOM_NEW)

    original={}
    for anchor,premise_end in TARGETS.items():
        tbl=table_for_anchor(root,anchor)
        cap=tbl.find('./w:tblPr/w:tblCaption',NS)
        if cap is None or cap.get(qw('val'))!='QabliFitch':
            raise ValueError(f'{anchor} is not a QabliFitch table')
        rows=tbl.findall(qw('tr'))
        original[anchor]=[''.join(text_of(tc) for tc in tr.findall(qw('tc'))) for tr in rows]

        # These five are direct proofs. Remove any scope rails previously inferred.
        for tr in rows:
            for tc in tr.findall(qw('tc')):
                clear_cell_borders(tc)
            for p in tr.iter(qw('p')):
                ensure_rtl_font(p)

        # Standard direct Fitch layout: root premises/setup above a separator,
        # direct derivation below. No fake vertical subproof rail.
        tr=rows[premise_end-1]
        cells=tr.findall(qw('tc'))
        if len(cells)<2:
            raise ValueError(f'{anchor} lacks a statement cell')
        for tc in cells[1:]:
            set_border(tc,'bottom','single','14','000000')
        cap.set(qw('descr'),f'Direct Fitch premises through line {premise_end}; no temporary subproof')

    # Axiom 1 now cites its prior proof only; its local explanatory justification is removed.
    if AXIOM_OLD in axiom_after or '(قبلي ناقص ٢، المتقدّم رتبةً)' in axiom_after:
        raise ValueError('axiom 1 justification was not removed')
    if '(قبلي ناقص ٢).' not in axiom_after:
        raise ValueError('axiom 1 lost its prior reference')

    # Character-for-character visible row text must remain identical.
    for anchor in TARGETS:
        tbl=table_for_anchor(root,anchor)
        now=[''.join(text_of(tc) for tc in tr.findall(qw('tc'))) for tr in tbl.findall(qw('tr'))]
        if now!=original[anchor]:
            raise ValueError(f'visible text changed in {anchor}')

    xml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(args.input) as zin, ZipFile(args.output,'w',ZIP_DEFLATED) as zout:
        for info in zin.infolist():
            zout.writestr(copy(info),xml if info.filename=='word/document.xml' else zin.read(info.filename))

    with ZipFile(args.input) as a, ZipFile(args.output) as b:
        if a.namelist()!=b.namelist():
            raise ValueError('DOCX package membership changed')
        for name in a.namelist():
            if name!='word/document.xml' and a.read(name)!=b.read(name):
                raise ValueError(f'unexpected package change: {name}')

    print('input_sha256',hashlib.sha256(args.input.read_bytes()).hexdigest())
    print('output_sha256',hashlib.sha256(args.output.read_bytes()).hexdigest())

if __name__=='__main__':
    main()
