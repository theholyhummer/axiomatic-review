#!/usr/bin/env python3
from __future__ import annotations
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as ET
import argparse, hashlib, importlib.util, json, re

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("qf",HERE/"apply_qabli_fitch_format.py")
qf=importlib.util.module_from_spec(spec);spec.loader.exec_module(qf)

W=qf.W; W14=qf.W14; M=qf.M; NS=qf.NS
q=qf.q; qw=qf.qw

# Chapter prelude plus the first five actual propositions in chapter order.
CHAPTER_START="2533AD67"
FIRST_FIVE_END="6A83B5B5"  # heading of القضية 2; exclusive
SECTIONS=[
 ("القضية -2","2BAF6E24","463A885C"),
 ("القضية -1","463A885C","4AFFBD32"),
 ("القضية 0","4AFFBD32","2908C105"),
 ("القضية 0.5","2908C105","04D21B42"),
 ("القضية 1","04D21B42","6A83B5B5"),
]

AXIOM1_BODY="2CA1352B"
AXIOM1_OLD_JUST=[
 "3F817409","644D46B3","039E1B2C","638507CD","018932BF","076C72C0",
 "667AED6A","14F2F3A9","477A44A7","38A8A597","38E5736A","29CE1762"
]
AXIOM1_NEW_REF=" (بالاستناد إلى قبلي ناقص 2 بند 1)."

# Hand-read scope in definition 11: line 3 is the first branch under the division at 2;
# line 17 states a self-contained reductio assumption and contradiction in one line.
qf.MANUAL['66718BF8']=[(3,17),(17,18)]
qf.MANUAL_AUTHORITATIVE.add('66718BF8')

def text_of(x):
    return ''.join((e.text or '') for e in x.iter() if e.tag in (qw('t'),q(M,'t')))

def pid(p): return p.get(q(W14,'paraId'))

def top_index(body, anchor):
    for i,x in enumerate(body):
        for p in x.iter(qw('p')):
            if pid(p)==anchor:return i
    raise ValueError(f"anchor not found {anchor}")

def is_numbered_paragraph(p):
    return p.tag==qw('p') and qf.step_num(text_of(p)) is not None

def collect_plain_step_groups(body,start,end):
    groups=[];g=[]
    for x in list(body)[start:end]:
        if is_numbered_paragraph(x):
            n=qf.step_num(text_of(x))
            if g and n!=qf.step_num(text_of(g[-1]))+1:
                groups.append(g);g=[]
            g.append(x)
        else:
            if g:groups.append(g);g=[]
    if g:groups.append(g)
    return groups

def add_root_rail(tbl):
    rows=tbl.findall(qw('tr'))
    for tr in rows:
        cells=tr.findall(qw('tc'))
        if not cells:continue
        # Statement cell is final visual text cell in the RTL Fitch table.
        statement=cells[-1]
        qf.set_border(statement,'right','single','12','000000')
    cap=tbl.find('./w:tblPr/w:tblCaption',NS)
    if cap is not None:
        cap.set(qw('val'),'ChapterFitch')

def nearest_section_label(index, bounds):
    label="تعريفات وتمهيدات الباب الأول"
    for title,start,end in bounds:
        if start<=index<end:
            return title
    return label

def table_looks_numbered(tbl):
    rows=tbl.findall(qw('tr'))
    if len(rows)<2:return False
    hits=0
    for tr in rows[:min(6,len(rows))]:
        cells=tr.findall(qw('tc'))
        if not cells:continue
        first=text_of(cells[0]).strip()
        if re.search(r'[0-9٠-٩]',first):hits+=1
    return hits>=2

def replace_groups(root):
    body=root.find(qw('body'))
    width=qf.page_width(root)
    audit=[]
    converted=[]
    section_bounds=[(title,top_index(body,a),top_index(body,b)) for title,a,b in SECTIONS]
    start=top_index(body,CHAPTER_START)
    end=top_index(body,FIRST_FIVE_END)

    # First ensure already-tabulated numbered proof blocks in the range visibly carry the root Fitch rail.
    for i,x in enumerate(list(body)[start:end],start):
        if x.tag==qw('tbl') and table_looks_numbered(x):
            add_root_rail(x)
            cap=x.find('./w:tblPr/w:tblCaption',NS)
            if cap is None:
                pr=x.find(qw('tblPr'))
                if pr is None:pr=ET.Element(qw('tblPr'));x.insert(0,pr)
                cap=ET.SubElement(pr,qw('tblCaption'))
            cap.set(qw('val'),'ChapterFitch')
            cap.set(qw('descr'),f'Visible Fitch root rail; {nearest_section_label(i,section_bounds)} existing table')

    # Convert every remaining plain numbered proof block from the start of chapter through proposition 1.
    groups=collect_plain_step_groups(body,start,end)
    for group in reversed(groups):
        parent=group[0].getparent()
        if parent is not body:continue
        idx=[parent.index(p) for p in group]
        if idx!=list(range(idx[0],idx[0]+len(group))):continue
        label=nearest_section_label(idx[0],section_bounds)
        before=[text_of(p) for p in group]
        at=idx[0]
        for p in group:parent.remove(p)
        local=[]
        tbl=qf.make_table(group,width,local)
        add_root_rail(tbl)
        parent.insert(at,tbl)
        if len(local)!=1:raise ValueError("unexpected audit group count")
        after=[]
        for tr in tbl.findall(qw('tr')):
            cells=tr.findall(qw('tc'))
            if not cells:continue
            after.append(''.join(text_of(tc) for tc in cells))
        if after!=before:
            raise ValueError(f"text changed in {label} group {pid(group[0])}")
        rec=local[0];rec['chapter_section']=label
        audit.append(rec);converted.append((label,pid(group[0]),len(group)))
    audit.reverse();converted.reverse()
    return audit,converted

def set_cell_width(tc,w):
    pr=tc.find(qw('tcPr'))
    if pr is None:pr=ET.SubElement(tc,qw('tcPr'))
    x=pr.find(qw('tcW'))
    if x is None:x=ET.SubElement(pr,qw('tcW'))
    x.set(qw('w'),str(w));x.set(qw('type'),'dxa')

def wrap_definition_paragraph(body,p,width,label):
    original=text_of(p)
    parent=p.getparent()
    if parent is not body:return False
    at=parent.index(p);parent.remove(p)
    tbl=ET.Element(qw('tbl'))
    pr=ET.SubElement(tbl,qw('tblPr'))
    cap=ET.SubElement(pr,qw('tblCaption'));cap.set(qw('val'),'ChapterDefinitionFitch');cap.set(qw('descr'),label)
    ET.SubElement(pr,qw('bidiVisual'))
    tw=ET.SubElement(pr,qw('tblW'));tw.set(qw('w'),str(width));tw.set(qw('type'),'dxa')
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'center')
    lay=ET.SubElement(pr,qw('tblLayout'));lay.set(qw('type'),'fixed')
    bs=ET.SubElement(pr,qw('tblBorders'))
    for side in ('top','left','bottom','right','insideH','insideV'):
        z=ET.SubElement(bs,qw(side));z.set(qw('val'),'nil')
    grid=ET.SubElement(tbl,qw('tblGrid'))
    rail=ET.SubElement(grid,qw('gridCol'));rail.set(qw('w'),'190')
    txt=ET.SubElement(grid,qw('gridCol'));txt.set(qw('w'),str(max(4000,width-190)))
    tr=ET.SubElement(tbl,qw('tr'));trpr=ET.SubElement(tr,qw('trPr'));ET.SubElement(trpr,qw('cantSplit'))
    railtc=ET.SubElement(tr,qw('tc'));set_cell_width(railtc,190);qf.set_border(railtc,'right','single','12','000000');railtc.append(qf.empty_p())
    tc=ET.SubElement(tr,qw('tc'));set_cell_width(tc,max(4000,width-190));qf.set_border(tc,'right','single','12','000000')
    qf.ensure_p_format(p,'right');qf.apply_font(p);tc.append(p)
    parent.insert(at,tbl)
    if text_of(tbl)!=original:raise ValueError(f"definition text changed {label}")
    return True

def wrap_definition_proofs(root):
    body=root.find(qw('body'));width=qf.page_width(root)
    wrapped=[]
    start=top_index(body,CHAPTER_START);end=top_index(body,FIRST_FIVE_END)
    for x in list(body)[start:end]:
        if x.tag!=qw('p'):continue
        t=text_of(x).strip()
        # Inline definition proofs are not numbered blocks, so give them a visible Fitch spine as a unit.
        is_definition=(t.startswith("ت") or t.startswith("تعريف ") or t.startswith("التعريف "))
        has_proof=("إثباته:" in t or "اثباته:" in qf.norm(t) or "وبرهانه" in t or "لنفرض" in t)
        if is_definition and has_proof:
            anchor=pid(x)
            if wrap_definition_paragraph(body,x,width,f"chapter definition proof {anchor}"):
                wrapped.append((anchor,t[:120]))
    return wrapped

def replace_paragraph_text_exact(p,new_text):
    # Replace visible text while preserving paragraph and paragraph properties.
    for child in list(p):
        if child.tag!=qw('pPr'):
            p.remove(child)
    r=ET.SubElement(p,qw('r'));rp=ET.SubElement(r,qw('rPr'))
    rf=ET.SubElement(rp,qw('rFonts'))
    for k in ('ascii','hAnsi','eastAsia','cs'):rf.set(qw(k),'Traditional Arabic')
    ET.SubElement(rp,qw('rtl'))
    t=ET.SubElement(r,qw('t'));t.text=new_text
    qf.ensure_p_format(p,'right')

def fix_axiom1(root):
    pp=root.xpath(f'//w:p[@w14:paraId="{AXIOM1_BODY}"]',namespaces=NS)
    if len(pp)!=1:raise ValueError("axiom 1 paragraph missing")
    p=pp[0];cur=text_of(p)
    # Remove any prior wrong direct reference inserted by earlier attempts.
    cur=re.sub(r'\s*\(بالاستناد إلى قبلي ناقص 1 ت1 وت2\)\.?','',cur)
    cur=re.sub(r'\s*\(بالاستناد إلى قبلي ناقص 2[^)]*\)\.?','',cur)
    replace_paragraph_text_exact(p,cur.rstrip()+AXIOM1_NEW_REF)
    removed=[]
    for anchor in AXIOM1_OLD_JUST:
        xs=root.xpath(f'//w:p[@w14:paraId="{anchor}"]',namespaces=NS)
        if not xs:continue
        for x in xs:
            par=x.getparent()
            if par is not None:
                par.remove(x);removed.append(anchor)
    return removed,text_of(p)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--audit',type=Path,required=True)
    args=ap.parse_args()
    with ZipFile(args.input) as z:raw=z.read('word/document.xml')
    root=ET.fromstring(raw)
    defs=wrap_definition_proofs(root)
    groups,audit_groups=(),()
    # wrapping definitions changes top-level indices but anchors remain stable.
    audit,groups=replace_groups(root)
    removed,axiom=fix_axiom1(root)

    unresolved=sum(len(x.get('scope_meta',{}).get('unresolved',[])) for x in audit)
    crossing=sum(len(x.get('scope_meta',{}).get('crossing',[])) for x in audit)
    outxml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(args.input) as zin,ZipFile(args.output,'w',ZIP_DEFLATED) as zout:
        for info in zin.infolist():
            zout.writestr(copy(info),outxml if info.filename=='word/document.xml' else zin.read(info.filename))
    with ZipFile(args.input) as a,ZipFile(args.output) as b:
        if a.namelist()!=b.namelist():raise ValueError("package membership changed")
        for n in a.namelist():
            if n!='word/document.xml' and a.read(n)!=b.read(n):
                raise ValueError(f"unexpected package change {n}")
    report={
      'input_sha256':hashlib.sha256(args.input.read_bytes()).hexdigest(),
      'output_sha256':hashlib.sha256(args.output.read_bytes()).hexdigest(),
      'sections':[x[0] for x in SECTIONS],
      'converted_step_groups':groups,
      'definition_proofs_wrapped':defs,
      'temporary_scope_unresolved':unresolved,
      'temporary_scope_crossing':crossing,
      'axiom1_removed_old_justification_count':len(removed),
      'axiom1_text':axiom,
      'groups':audit,
    }
    args.audit.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k!='groups'},ensure_ascii=False))

if __name__=='__main__':main()
