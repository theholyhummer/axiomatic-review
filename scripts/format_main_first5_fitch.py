#!/usr/bin/env python3
from zipfile import ZipFile, ZIP_DEFLATED
from lxml import etree as ET
from copy import copy
from pathlib import Path
import re, hashlib, argparse

W='http://schemas.openxmlformats.org/wordprocessingml/2006/main'
W14='http://schemas.microsoft.com/office/word/2010/wordml'
M='http://schemas.openxmlformats.org/officeDocument/2006/math'
NS={'w':W,'w14':W14,'m':M}
q=lambda ns,t:f'{{{ns}}}{t}'
qw=lambda t:q(W,t)
TRANS=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')

def text(x):
    return ''.join((e.text or '') for e in x.iter() if e.tag in (qw('t'),q(M,'t')))

def parse_num(t):
    m=re.match(r'^\s*([0-9٠-٩]+)\s+(.*)$',t,re.S)
    return (int(m.group(1).translate(TRANS)),m.group(1),m.group(2)) if m else None

def p_text(p):
    return text(p).strip()

def strip_leading_number(p):
    full=text(p)
    m=re.match(r'^(\s*[0-9٠-٩]+\s+)',full)
    if not m:
        raise ValueError('number prefix missing')
    rem=len(m.group(1))
    for t in p.iter(qw('t')):
        s=t.text or ''
        if rem<=0:
            break
        if len(s)<=rem:
            rem-=len(s)
            t.text=''
        else:
            t.text=s[rem:]
            rem=0
    if rem:
        raise ValueError('number prefix strip failed')

def tc(width,border_right=False,border_bottom=False,nowrap=False):
    x=ET.Element(qw('tc'))
    pr=ET.SubElement(x,qw('tcPr'))
    w=ET.SubElement(pr,qw('tcW'));w.set(qw('w'),str(width));w.set(qw('type'),'dxa')
    va=ET.SubElement(pr,qw('vAlign'));va.set(qw('val'),'top')
    mar=ET.SubElement(pr,qw('tcMar'))
    for side,val in [('top','0'),('bottom','0'),('left','35'),('right','35')]:
        e=ET.SubElement(mar,qw(side));e.set(qw('w'),val);e.set(qw('type'),'dxa')
    if nowrap:
        ET.SubElement(pr,qw('noWrap'))
    if border_right or border_bottom:
        bs=ET.SubElement(pr,qw('tcBorders'))
        if border_right:
            e=ET.SubElement(bs,qw('right'));e.set(qw('val'),'single');e.set(qw('sz'),'12');e.set(qw('color'),'000000')
        if border_bottom:
            e=ET.SubElement(bs,qw('bottom'));e.set(qw('val'),'single');e.set(qw('sz'),'12');e.set(qw('color'),'000000')
    return x

def number_para(numtxt):
    p=ET.Element(qw('p'))
    pr=ET.SubElement(p,qw('pPr'));ET.SubElement(pr,qw('bidi'))
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'right')
    sp=ET.SubElement(pr,qw('spacing'));sp.set(qw('before'),'0');sp.set(qw('after'),'0')
    r=ET.SubElement(p,qw('r'));rp=ET.SubElement(r,qw('rPr'))
    fonts=ET.SubElement(rp,qw('rFonts'))
    for k in ('ascii','hAnsi','eastAsia','cs'):
        fonts.set(qw(k),'Traditional Arabic')
    ET.SubElement(rp,qw('rtl'))
    t=ET.SubElement(r,qw('t'));t.text=numtxt+' ';t.set('{http://www.w3.org/XML/1998/namespace}space','preserve')
    return p

def empty_para():
    p=ET.Element(qw('p'))
    pr=ET.SubElement(p,qw('pPr'));ET.SubElement(pr,qw('bidi'))
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'right')
    return p

def ensure_para(p):
    pr=p.find(qw('pPr'))
    if pr is None:
        pr=ET.Element(qw('pPr'));p.insert(0,pr)
    if pr.find(qw('bidi')) is None:
        ET.SubElement(pr,qw('bidi'))
    jc=pr.find(qw('jc'))
    if jc is None:
        jc=ET.SubElement(pr,qw('jc'))
    jc.set(qw('val'),'right')
    sp=pr.find(qw('spacing'))
    if sp is None:
        sp=ET.SubElement(pr,qw('spacing'))
    sp.set(qw('before'),'0');sp.set(qw('after'),'0')

def mk_table(rows,intervals,label):
    max_extra=max([sum(1 for a,b in intervals if a<=n<b) for n,_,_ in rows] or [0])
    rail_cols=1+max_extra
    tbl=ET.Element(qw('tbl'))
    pr=ET.SubElement(tbl,qw('tblPr'))
    cap=ET.SubElement(pr,qw('tblCaption'));cap.set(qw('val'),'MainFitch');cap.set(qw('descr'),label)
    ET.SubElement(pr,qw('bidiVisual'))
    tw=ET.SubElement(pr,qw('tblW'));tw.set(qw('w'),'10466');tw.set(qw('type'),'dxa')
    jc=ET.SubElement(pr,qw('jc'));jc.set(qw('val'),'center')
    lay=ET.SubElement(pr,qw('tblLayout'));lay.set(qw('type'),'fixed')
    bs=ET.SubElement(pr,qw('tblBorders'))
    for side in ('top','left','bottom','right','insideH','insideV'):
        e=ET.SubElement(bs,qw(side));e.set(qw('val'),'nil')
    grid=ET.SubElement(tbl,qw('tblGrid'))
    ET.SubElement(grid,qw('gridCol')).set(qw('w'),'650')
    for _ in range(rail_cols):
        ET.SubElement(grid,qw('gridCol')).set(qw('w'),'220')
    ET.SubElement(grid,qw('gridCol')).set(qw('w'),str(10466-650-220*rail_cols))
    starts={a for a,b in intervals}
    originals=[]
    for n,numtxt,p in rows:
        originals.append(numtxt+' '+parse_num(p_text(p))[2])
        active=sorted([(a,b) for a,b in intervals if a<=n<b],key=lambda z:(z[0],-z[1]))
        tr=ET.SubElement(tbl,qw('tr'))
        trpr=ET.SubElement(tr,qw('trPr'));ET.SubElement(trpr,qw('cantSplit'))
        cnum=tc(650,nowrap=True);cnum.append(number_para(numtxt));tr.append(cnum)
        cr=tc(220,border_right=True,border_bottom=(n==1));cr.append(empty_para());tr.append(cr)
        for depth in range(max_extra):
            on=depth<len(active)
            c=tc(220,border_right=on,border_bottom=(on and n==active[depth][0]))
            c.append(empty_para());tr.append(c)
        strip_leading_number(p);ensure_para(p)
        cbody=tc(10466-650-220*rail_cols,border_bottom=(n==1 or n in starts))
        cbody.append(p);tr.append(cbody)
    return tbl,originals

def find_proof(body,k):
    kids=list(body)
    hi=next(i for i,x in enumerate(kids) if x.tag==qw('p') and p_text(x)==f'القضية {k}')
    nxt=next((i for i in range(hi+1,len(kids)) if kids[i].tag==qw('p') and p_text(kids[i]).startswith('القضية ') and p_text(kids[i])!=f'القضية {k}'),len(kids))
    proof=[i for i in range(hi,nxt) if kids[i].tag==qw('p') and p_text(kids[i]).startswith('البرهان')]
    marker=proof[-1]
    rows=[]
    idx=marker+1
    while idx<nxt and kids[idx].tag==qw('p'):
        z=parse_num(p_text(kids[idx]))
        if not z:
            break
        rows.append((z[0],z[1],kids[idx]))
        idx+=1
    return rows

MANUAL={
0:[(2,16),(4,5),(6,11),(11,16),(17,18)],
1:[(4,15),(15,22),(17,19),(19,21),(22,29),(24,25),(25,28),(29,36),(31,33),(33,35),(36,45),(38,42),(42,44)],
2:[(9,18),(11,14),(14,17),(18,25),(20,22),(22,24),(25,32),(27,29),(29,31),(32,38),(38,45),(40,42),(42,44),(45,52),(47,49),(49,51)],
3:[(5,6),(9,14),(11,12),(12,13),(14,26),(16,17),(17,25),(26,31),(28,29),(29,30),(31,36),(33,34),(34,35),(36,41),(38,39),(39,40),(41,46),(43,44),(44,45),(46,51),(48,49),(49,50),(51,56),(53,54),(54,55),(56,61),(58,59),(59,60),(61,67),(63,64),(64,66),(67,72),(69,70),(70,71)],
4:[(6,7),(9,10),(10,12),(16,17),(19,20),(20,22),(26,27),(27,28),(28,29)],
}

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('input',type=Path)
    ap.add_argument('output',type=Path)
    args=ap.parse_args()
    with ZipFile(args.input) as z:
        root=ET.fromstring(z.read('word/document.xml'))
    body=root.find(qw('body'))
    for k in range(5):
        rows=find_proof(body,k)
        nums=[n for n,_,_ in rows]
        if nums!=list(range(1,max(nums)+1)):
            raise ValueError((k,nums))
        first=rows[0][2]
        parent=first.getparent()
        pos=parent.index(first)
        tbl,originals=mk_table(rows,MANUAL[k],f'Fitch proposition {k}')
        parent.insert(pos,tbl)
        for i,tr in enumerate(tbl.findall(qw('tr'))):
            cells=tr.findall(qw('tc'))
            visible=(text(cells[0])+text(cells[-1])).strip()
            if re.sub(r'\s+',' ',visible)!=re.sub(r'\s+',' ',originals[i]):
                raise ValueError(('text mismatch',k,i+1))
    xml=ET.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(args.input) as zin,ZipFile(args.output,'w',ZIP_DEFLATED) as zout:
        for info in zin.infolist():
            zout.writestr(copy(info),xml if info.filename=='word/document.xml' else zin.read(info.filename))
    with ZipFile(args.input) as a,ZipFile(args.output) as b:
        if a.namelist()!=b.namelist():
            raise ValueError('package members changed')
        for name in a.namelist():
            if name!='word/document.xml' and a.read(name)!=b.read(name):
                raise ValueError('unexpected part changed '+name)
    print('sha256',hashlib.sha256(args.output.read_bytes()).hexdigest())

if __name__=='__main__':
    main()
