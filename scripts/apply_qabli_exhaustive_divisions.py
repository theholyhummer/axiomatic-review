#!/usr/bin/env python3
import argparse, hashlib, json, re, unicodedata
from copy import copy, deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PID=W14+'paraId'
SIDES=('top','left','bottom','right','insideH','insideV')
ARABIC_DIGITS=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
FIRST_START=re.compile(r'^(?:في\s+(?:القسم|الشق|الوجه|الفرع)\s+الاول|القسم\s+الاول|الشق\s+الاول|الوجه\s+الاول|الفرع\s+الاول|اذا\b|ان\b|فاذا\b|فان\b)')
SECOND_START=re.compile(r'^(?:و?في\s+(?:القسم|الشق|الوجه|الفرع)\s+الثاني|القسم\s+الثاني|الشق\s+الثاني|الوجه\s+الثاني|الفرع\s+الثاني|واذا\b|وان\b)')
SYN_START=re.compile(r'^(?:فيسقط|فثبت|فثبتت|فيثبت|فينتج|فلا يلزم|فترد|فكلا|فالنتيجه|فالحاصل|اذن\b|وعليه\b)')
MIN_RECURSIVE_WIDTH=6500
# Author-audited binary branch boundaries for divisions whose logical branches
# are explicit in the prose but not recoverable from paragraph depth alone.
# Tuples are (first branch step, second branch step, first common step).
MANUAL_BINARY_BRANCHES={
    '261CB74A':(3,4,5),
    '1EFF0462':(4,6,11),
    '5ABAD025':(3,4,5),
    '28061346':(4,5,7),
    '6927A812':(5,7,11),
    '11E83ACA':(5,6,7),
    '0589E7A3':(3,4,8),
    '1AA9B888':(3,4,7),
    '2A0A1528':(3,4,7),
    '7E84D1D7':(6,7,9),
    '20D2DD7F':(3,4,6),
    '5D04DF6A':(3,4,7),
    '0742087A':(5,6,7),
    '16F8BEB3':(3,4,5),
    '68647706':(3,4,6),
    '4196E7F1':(3,4,6),
    '71E046F0':(3,4,6),
    '0A275BE0':(5,6,7),
    '6647BD1E':(3,4,7),
    '3645DB8E':(3,4,7),
    '6579401A':(3,4,6),
    '4ED701DB':(3,4,5),
    '125380F3':(3,4,5),
    '2E31D793':(3,4,5),
    '30532BF7':(3,4,5),
    '27806BFA':(3,5,6),
    '04298997':(3,4,6),
    '79A6CCE6':(4,5,6),
    '7F63155E':(3,4,5),
    '028EEB69':(3,4,5),
    '45E4BB26':(3,4,8),
    '3AD9E4DE':(3,4,6),
    '65349B7F':(3,4,7),
    '36890A1C':(3,4,7),
    '5961FA60':(3,4,6),
    '7AF79643':(3,4,6),
    '2AE9889F':(3,4,7),
    '3BC89B02':(3,5,8),
    '7562D035':(3,4,5),
    '315BFAE7':(3,5,6),
    '3C211297':(3,5,6),
    '1B0CF42A':(3,5,6),
    '7374961A':(5,6,9),
    '2FE0C158':(20,21,23),
    '11B0E4CD':(3,4,10),
    '13CB8F08':(4,5,9),
    '5ED48E28':(17,22,23),
    '28F207F7':(8,9,10),
    '5EC750E6':(14,15,19),
    '2863B0C6':(22,23,29),
    '18348950':(6,7,8),
    '51613837':(3,4,5),
    '0979ABA5':(5,6,8),
    '253B8ACC':(3,5,6),
    '4719B28D':(3,5,7),
    '7DDC5EB1':(7,10,12),
    '053A1D44':(6,7,8),
}

def sub(p,n,**a): return E.SubElement(p,W+n,{W+k:str(v) for k,v in a.items()})
def txt(x): return ''.join((n.text or '') for n in x.iter() if n.tag in (W+'t',M+'t'))
def cap(t):
    x=t.find(W+'tblPr/'+W+'tblCaption'); return x.get(W+'val','') if x is not None else ''
def norm(s):
    s=''.join(ch for ch in unicodedata.normalize('NFD',s) if unicodedata.category(ch)!='Mn')
    return s.translate(str.maketrans({'أ':'ا','إ':'ا','آ':'ا','ٱ':'ا','ى':'ي','ؤ':'و','ئ':'ي'}))
def edges(tc):
    b=tc.find(W+'tcPr/'+W+'tcBorders')
    return {E.QName(x).localname for x in b if x.get(W+'val')=='single'} if b is not None else set()
def ensure(x,n):
    e=x.find(W+n)
    if e is None: e=sub(x,n)
    return e
def borders(tc,active=(),color='555555',sz=5):
    pr=ensure(tc,'tcPr'); old=pr.find(W+'tcBorders')
    if old is not None: pr.remove(old)
    b=sub(pr,'tcBorders')
    for side in SIDES:
        e=sub(b,side,val='single' if side in active else 'nil')
        if side in active:
            e.set(W+'sz',str(sz));e.set(W+'color',color);e.set(W+'space','0')
def width_cell(tc,w,span=None):
    pr=ensure(tc,'tcPr'); x=pr.find(W+'tcW')
    if x is None: x=sub(pr,'tcW')
    x.set(W+'w',str(int(w)));x.set(W+'type','dxa')
    gs=pr.find(W+'gridSpan')
    if span and span>1:
        if gs is None: gs=sub(pr,'gridSpan')
        gs.set(W+'val',str(span))
    elif gs is not None: pr.remove(gs)
def tiny_p(tc,h=8):
    p=sub(tc,'p');pr=sub(p,'pPr');sub(pr,'spacing',before=0,after=0,line=h,lineRule='exact')
    r=sub(p,'r');rp=sub(r,'rPr');sub(rp,'sz',val=2);sub(rp,'szCs',val=2);sub(r,'t').text=''
def table(width,cols,caption=None,bidi=False):
    t=E.Element(W+'tbl');pr=sub(t,'tblPr')
    if bidi:sub(pr,'bidiVisual',val=1)
    sub(pr,'tblW',w=width,type='dxa');sub(pr,'jc',val='center');sub(pr,'tblCellSpacing',w=0,type='dxa');sub(pr,'tblInd',w=0,type='dxa')
    b=sub(pr,'tblBorders')
    for s in SIDES:sub(b,s,val='nil')
    sub(pr,'tblLayout',type='fixed');m=sub(pr,'tblCellMar')
    for s in ('top','left','bottom','right'):sub(m,s,w=0,type='dxa')
    sub(pr,'tblLook',val='0000',firstRow=0,lastRow=0,firstColumn=0,lastColumn=0,noHBand=1,noVBand=1)
    if caption:sub(pr,'tblCaption',val=caption)
    g=sub(t,'tblGrid')
    for w in cols:sub(g,'gridCol',w=int(w))
    return t

def connector(width,top=True):
    q=width//4;cols=[q,q,q,width-3*q];t=table(width,cols,'QabliDivisionConnector')
    configs=[('trunk',180),('split',180)] if top else [('merge',180),('trunk',180)]
    for kind,h in configs:
        tr=sub(t,'tr');rp=sub(tr,'trPr');sub(rp,'trHeight',val=h,hRule='exact')
        for i,w in enumerate(cols):
            tc=sub(tr,'tc');width_cell(tc,w);active=set()
            if kind=='trunk' and i==1:active.add('right')
            if kind=='split':
                if i in (1,2):active.add('top')
                if i in (0,2):active.add('right')
            if kind=='merge':
                if i in (1,2):active.add('bottom')
                if i in (0,2):active.add('right')
            borders(tc,active);tiny_p(tc)
    return t

def row_number(tr):
    cs=tr.findall(W+'tc')
    for c in cs:
        raw=txt(c).strip()
        if re.fullmatch(r'[0-9٠-٩۰-۹]+',raw):
            return int(raw.translate(ARABIC_DIGITS))
    return None
def row_text(tr):
    cs=tr.findall(W+'tc');return txt(cs[-1]).strip() if cs else ''
def row_pid(tr):
    cs=tr.findall(W+'tc')
    if not cs:return None
    for p in cs[-1].iter(W+'p'):
        if p.get(PID): return p.get(PID)
    return None
def rows(t):
    out=[]
    for tr in t.findall(W+'tr'):
        cs=tr.findall(W+'tc')
        if not cs:continue
        out.append({'tr':tr,'n':row_number(tr),'text':row_text(tr),'pid':row_pid(tr),'depth':max(0,len(cs)-2),'opening':'bottom' in edges(cs[-1])})
    return out

def explicit_partition(s,pid=None):
    if pid in MANUAL_BINARY_BRANCHES: return True
    n=norm(s)
    warrant=('حصر' in n or 'ينحصر' in n or 'تنحصر' in n or 'القسمة' in n)
    alt=((re.search(r'\b(?:اما|فاما|واما)\b',n) is not None) and re.search(r'\bاو\b',n) is not None) or (('ينحصر' in n or 'تنحصر' in n) and re.search(r'\bاو\b',n) is not None)
    return warrant and alt and 'خلف الحصر' not in n

def binary_text(s):
    n=' '+norm(s)+' '
    marks=len(re.findall(r'\b(?:واما|فاما)\b',n))
    if marks==1:return True
    if marks>1:return False
    if re.search(r'\bاما\b',n):return len(re.findall(r'\bاو\b',n))==1
    if 'ينحصر' in n or 'تنحصر' in n:return len(re.findall(r'\bاو\b',n))==1
    return False

def synthesis(s):
    n=norm(s).strip()
    if any(x in n for x in ('في القسمين','في الشقين','في الوجهين','في الفرعين','في الحالتين','القسمة مستوعبة','كلاهما')):return True
    if re.search(r'القسم\s+الاول.*القسم\s+الثاني',n):return True
    if re.search(r'(?:الشق|شق)\s+[^.،؛]+.*(?:الشق|شق)\s+',n):return True
    return SYN_START.search(n) is not None

def structure(rs,pi):
    p=rs[pi]
    d=p['depth'];end=len(rs)
    for j in range(pi+1,len(rs)):
        if rs[j]['depth']<d:end=j;break
    if p['pid'] in MANUAL_BINARY_BRANCHES:
        sa,sb,se=MANUAL_BINARY_BRANCHES[p['pid']]
        def after(step,start):
            return next((i for i in range(start+1,len(rs)) if rs[i]['n']==step),None)
        a=after(sa,pi)
        if a is None: return None
        b=after(sb,a)
        if b is None: return None
        e=after(se,b)
        if e is None or not (pi<a<b<e): return None
        if any(x['depth'] < d for x in rs[a:e]): return None
        return {'kind':'manual_verified','a':a,'b':b,'e':e}
    # Geometry alone cannot certify binarity for automatically detected cases.
    if not binary_text(p['text']): return None
    sib=[j for j in range(pi+1,end) if rs[j]['depth']==d+1 and rs[j]['opening']]
    if len(sib)==2 and sib[0]-pi<=5:
        a,b=sib;e=end
        for j in range(b+1,end):
            if rs[j]['depth']<=d:e=j;break
        if e<len(rs) and e>b:return {'kind':'scoped','a':a,'b':b,'e':e}
    nn=[norm(x['text']).strip() for x in rs]
    search_end=min(len(rs),end+1)
    a=None
    for j in range(pi+1,min(search_end,pi+5)):
        if FIRST_START.search(nn[j]):a=j;break
    if a is None:
        for j in range(pi+1,min(search_end,pi+5)):
            if nn[j].startswith('في شق '):a=j;break
    if a is None and pi+1<search_end:a=pi+1
    if a is None:return None
    b=None
    for j in range(a+1,min(search_end,a+5)):
        if SECOND_START.search(nn[j]) or (nn[j].startswith('وفي شق ') and nn[a].startswith('في شق ')):
            b=j;break
    if b is None and ('في الشق الاول' in nn[pi] and 'وفي الثاني' in nn[pi]) and a+1<search_end:
        b=a+1
    if b is None:return None
    e=None
    for j in range(b+1,min(search_end,b+9)):
        if synthesis(rs[j]['text']):e=j;break
    if e is None:return None
    return {'kind':'unscoped','a':a,'b':b,'e':e}

def resize_proof(t,width):
    rs=rows(t);maxd=max((r['depth'] for r in rs),default=0)
    num=max(420,min(620,width//7));rail=125
    if width-num-maxd*rail<1600:rail=max(70,(width-num-1600)//max(1,maxd))
    textw=width-num-maxd*rail
    g=t.find(W+'tblGrid')
    if g is not None:t.remove(g)
    g=E.Element(W+'tblGrid');insert=t.index(t.find(W+'tblPr'))+1;t.insert(insert,g)
    for w in [num]+[rail]*maxd+[textw]:sub(g,'gridCol',w=w)
    pr=t.find(W+'tblPr');tw=pr.find(W+'tblW');tw.set(W+'w',str(width));tw.set(W+'type','dxa')
    for r in rs:
        cs=r['tr'].findall(W+'tc');d=r['depth'];width_cell(cs[0],num)
        for i in range(d):width_cell(cs[1+i],rail)
        width_cell(cs[-1],width-num-d*rail,span=maxd-d+1)
    return maxd

def rebase(row_slice,parent_depth,width):
    t=table(width,[width],'QabliDivisionBranchProof',bidi=True)
    for r in row_slice:
        tr=deepcopy(r['tr']);cs=tr.findall(W+'tc')
        if len(cs)<2+parent_depth:raise ValueError('branch row shallower than parent')
        for _ in range(parent_depth):
            cs=tr.findall(W+'tc');tr.remove(cs[1])
        trpr=tr.find(W+'trPr')
        if trpr is not None:
            for x in trpr.findall(W+'cantSplit'):trpr.remove(x)
        t.append(tr)
    resize_proof(t,width)
    return t

def branch_row(t,rs,pi,st,width,report,level):
    d=rs[pi]['depth'];grid=[int(x.get(W+'w')) for x in t.find(W+'tblGrid')];maxd=len(grid)-2
    content=sum(grid[1+d:]);tr=E.Element(W+'tr')
    num=sub(tr,'tc');width_cell(num,grid[0]);borders(num);tiny_p(num)
    for k in range(d):
        tc=sub(tr,'tc');width_cell(tc,grid[1+k]);borders(tc,{'right'});tiny_p(tc)
    tc=sub(tr,'tc');width_cell(tc,content,span=maxd-d+1);borders(tc)
    tc.append(connector(content,True))
    half=content//2;bt=table(content,[half,content-half],'QabliExhaustiveDivision',bidi=True);br=sub(bt,'tr')
    slices=[rs[st['a']:st['b']],rs[st['b']:st['e']]]
    for sl,w in zip(slices,[half,content-half]):
        c=sub(br,'tc');width_cell(c,w);borders(c)
        pr=ensure(c,'tcPr');old=pr.find(W+'tcMar')
        if old is not None:pr.remove(old)
        mar=sub(pr,'tcMar')
        for side,val in [('top',0),('bottom',0),('left',60),('right',60)]:sub(mar,side,w=val,type='dxa')
        pt=rebase(sl,d,w-120)
        if w-120>=MIN_RECURSIVE_WIDTH:transform(pt,w-120,report,level+1)
        c.append(pt);tiny_p(c)
    tc.append(bt);tc.append(connector(content,False));tiny_p(tc)
    return tr

def transform(t,width,report,level=0):
    cursor=0
    while True:
        rs=rows(t);found=None
        for pi in range(cursor,len(rs)):
            r=rs[pi]
            if r['n'] is None or not explicit_partition(r['text'],r['pid']):continue
            st=structure(rs,pi)
            if st is None:
                if level==0:report['skipped'].append({'pid':r['pid'],'step':r['n'],'reason':'no_verified_binary_branch_structure','text':r['text']})
                continue
            if not (st['a']<st['b']<st['e']<len(rs)):continue
            if any(x['n'] is None for x in rs[st['a']:st['e']]):continue
            found=(pi,st);break
        if found is None:break
        pi,st=found;r=rs[pi]
        special=branch_row(t,rs,pi,st,width,report,level)
        target=rs[st['a']]['tr'];xml_index=t.index(target)
        for x in rs[st['a']:st['e']]:t.remove(x['tr'])
        t.insert(xml_index,special)
        report['formatted'].append({'pid':r['pid'],'step':r['n'],'kind':st['kind'],'level':level,'branch1_first':rs[st['a']]['n'],'branch2_first':rs[st['b']]['n'],'synthesis_step':rs[st['e']]['n'],'text':r['text']})
        nrs=rows(t);special_idx=next(i for i,x in enumerate(nrs) if x['tr'] is special)
        cursor=special_idx+1


def restore_parent_rails(tr,parent_depth,parent_grid):
    for level in range(parent_depth):
        tc=E.Element(W+'tc')
        width_cell(tc,parent_grid[1+level] if 1+level<len(parent_grid) else 125)
        borders(tc,{'right'})
        tiny_p(tc)
        cells=tr.findall(W+'tc')
        tr.insert(tr.index(cells[0])+1+level,tc)
    return tr

def canonicalize_number_cells(root):
    moved=0
    for t in root.iter(W+'tbl'):
        if cap(t)!='QabliFitch': continue
        for tr in t.findall(W+'tr'):
            cs=tr.findall(W+'tc')
            if not cs: continue
            num=next((c for c in cs if re.fullmatch(r'[0-9٠-٩۰-۹]+',txt(c).strip())),None)
            if num is None or num is cs[0]: continue
            tr.remove(num)
            cells=tr.findall(W+'tc')
            insert_at=tr.index(cells[0]) if cells else len(tr)
            tr.insert(insert_at,num)
            moved+=1
    return moved

def strip_existing(root):
    restored=0
    for t in list(root.iter(W+'tbl')):
        if cap(t)!='QabliFitch': continue
        grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')]
        for tr in list(t.findall(W+'tr')):
            cs=tr.findall(W+'tc')
            if not cs: continue
            div=None
            for nt in cs[-1].iter(W+'tbl'):
                if cap(nt)=='QabliExhaustiveDivision':
                    div=nt;break
            if div is None: continue
            parent_depth=max(0,len(cs)-2)
            branch_row=div.find(W+'tr')
            if branch_row is None: raise ValueError('division row missing')
            branch_cells=branch_row.findall(W+'tc')
            if len(branch_cells)!=2: raise ValueError('binary division must contain two cells')
            rows_out=[]
            for bc in branch_cells:
                proof=None
                for nt in bc.iter(W+'tbl'):
                    if cap(nt)=='QabliDivisionBranchProof':
                        proof=nt;break
                if proof is None: raise ValueError('division branch proof missing')
                for br in proof.findall(W+'tr'):
                    rows_out.append(restore_parent_rails(deepcopy(br),parent_depth,grid))
            idx=t.index(tr)
            t.remove(tr)
            for off,br in enumerate(rows_out):
                t.insert(idx+off,br)
            restored+=1
    return restored

def close_reviewed_t2_branch_rails(root):
    # t2's division at step 5 has branches 6 and 7. At steps 8 and 9
    # both branches have been closed; the historical [7,10) rail must not
    # mark the shared case conclusion or the following methodological note.
    keys=('1AB303D7','60A71A8E')
    fixed=[]
    seen=set()
    for t in root.iter(W+'tbl'):
        if cap(t)!='QabliFitch':
            continue
        rs=rows(t)
        if not any(r['pid'] in keys for r in rs):
            continue
        assert [(r['n'],r['pid']) for r in rs]==list(enumerate((
            '5EEA4360','5C279AC2','7668D8FE','2F598448','18348950',
            '32847CA8','1FAF1485','1AB303D7','60A71A8E','05B2B66C'),1))
        grid=[int(c.get(W+'w')) for c in t.findall(W+'tblGrid/'+W+'gridCol')]
        assert len(grid)==3
        assert all(r['depth']==d for r,d in zip(rs[:7],[0,0,0,0,0,1,1],strict=True))
        assert rs[-1]['depth']==0
        for r in rs[7:9]:
            k=r['pid']
            assert k not in seen
            seen.add(k)
            tr=r['tr']; cs=tr.findall(W+'tc')
            if len(cs)==2:
                continue
            assert len(cs)==3 and edges(cs[1])=={'right'} and not txt(cs[1]).strip()
            assert not any(q.get(PID) for q in cs[1].iter(W+'p'))
            tr.remove(cs[1])
            width_cell(cs[-1],sum(grid[1:]),span=len(grid)-1)
            fixed.append(k)
    if seen: assert seen==set(keys)
    return fixed

def signature(root):
    return [(p.get(PID),txt(p)) for p in root.iter(W+'p') if p.get(PID) or txt(p)]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read('word/document.xml'));before=signature(root)
        restored=strip_existing(root)
        repaired_numbers=canonicalize_number_cells(root)
        closed_reviewed_rails=close_reviewed_t2_branch_rails(root)
        q=[t for t in root.iter(W+'tbl') if cap(t)=='QabliFitch']
        report={'qabli_tables':len(q),'existing_divisions_stripped':restored,'repaired_number_cells':repaired_numbers,'closed_reviewed_t2_rails':closed_reviewed_rails,'formatted':[],'skipped':[]}
        for t in q:
            pr=t.find(W+'tblPr');width=int(pr.find(W+'tblW').get(W+'w'))
            transform(t,width,report,0)
        after=signature(root)
        if before!=after:
            for i,(x,y) in enumerate(zip(before,after)):
                if x!=y:raise AssertionError(('visible text or paraId order changed',i,x,y))
            raise AssertionError(('visible text or paraId count changed',len(before),len(after)))
        xml=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        with ZipFile(a.output,'w') as out:
            out.comment=z.comment
            for info in z.infolist():out.writestr(copy(info),xml if info.filename=='word/document.xml' else z.read(info.filename))
    with ZipFile(a.output) as z:assert z.testzip() is None
    report['formatted_count']=len(report['formatted']);report['skipped_count']=len(report['skipped'])
    report['visible_text_and_paraids_preserved']=True
    report['output_sha256']=hashlib.sha256(a.output.read_bytes()).hexdigest()
    a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:v for k,v in report.items() if k not in ('formatted','skipped')},ensure_ascii=False))
if __name__=='__main__':main()
