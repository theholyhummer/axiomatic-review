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

def align_reviewed_qabli_t6_to_t8(root):
    # The publisher applies the ordered native proof rewrite before this
    # stage. An earlier layout-only document must keep its existing profile.
    anchors=('4719B28D','1EFF0462','48FD652C','4CDFBD4D')
    manifest=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    ledger=json.loads(manifest.read_text(encoding='utf-8'))['paragraphs']
    present=[k for k in anchors if k in ledger]
    if not present: return None
    assert present==list(anchors),present
    items={k:[n for n in root.iter(W+'p') if n.get(PID)==k] for k in anchors}
    assert all(len(v)==1 for v in items.values())
    def state(which):
        return all([n.text or '' for n in items[k][0].iter(W+'t')]==ledger[k][which] for k in anchors)
    if state('before'): return None
    assert state('after'), 'mixed reviewed t6–t8 proof inputs'

    # t6 is a single reductio with step 5 using step 4. t7's cases finish
    # at 5 and 6; the distinctions in steps 7–10 are common under step 2.
    # t8 retains the outer assumption for its two shared synthesis rows.
    assert MANUAL_BINARY_BRANCHES.pop('4719B28D')==(3,5,7)
    assert MANUAL_BINARY_BRANCHES['1EFF0462']==(4,6,11)
    MANUAL_BINARY_BRANCHES['1EFF0462']=(4,6,7)
    plans={
        '66620DDD':(
            ('66620DDD','5ABAD025','4BCFF4C1','03ED7DBD','48FD652C','3C1F1496','0F65A2E6','49271451'),
            (1,1,1,1,0,0,0,0),(1,1,1,1,1,1,0,0)),
    }
    seen=set(); changed=[]
    for t in root.iter(W+'tbl'):
        if cap(t)!='QabliFitch': continue
        rs=rows(t)
        if not rs or rs[0]['pid'] not in plans: continue
        first=rs[0]['pid']; assert first not in seen;seen.add(first)
        expected,before,after=plans[first]
        assert [x['n'] for x in rs]==list(range(1,len(expected)+1))
        assert tuple(x['pid'] for x in rs)==expected
        assert all(row['depth'] in (b,a) for row,b,a in zip(rs,before,after,strict=True))
        grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')]
        assert len(grid) in (3,4)
        for row,old,new in zip(rs,before,after,strict=True):
            if row['depth']==new: continue
            tr=row['tr']; cs=tr.findall(W+'tc')
            assert old==0 and new==1 and len(cs)==2
            restore_parent_rails(tr,1,grid)
            width_cell(cs[-1],sum(grid[1+new:]),span=len(grid)-1-new)
            changed.append(row['pid'])
    assert seen==set(plans)
    opening_rows=[]
    for t in root.iter(W+'tbl'):
        if cap(t)!='QabliFitch': continue
        rs=rows(t)
        if not rs or rs[0]['pid']!='739A8753': continue
        assert [x['pid'] for x in rs]==[
            '739A8753','0A466062','48EC525D','2D208D8E',
            '54E35D45','317E145B','4CDFBD4D','3E6E0F6F']
        assert [x['depth'] for x in rs]==[0,0,0,0,0,0,1,0]
        opening_rows.append(rs[6]['tr'])
    assert len(opening_rows)==1
    cs=opening_rows[0].findall(W+'tc')
    assert edges(cs[0])==set() and edges(cs[1]) in ({'right'},{'right','bottom'})
    assert edges(cs[2]) in (set(),{'bottom'}) and not txt(cs[1]).strip()
    assert not any(n.get(PID) for n in cs[1].iter(W+'p'))
    assert 'bottom' not in edges(cs[1]) or 'bottom' in edges(cs[2])
    if 'bottom' not in edges(cs[1]):
        borders(cs[1],{'right','bottom'})
        if 'bottom' not in edges(cs[2]):
            borders(cs[2],{'bottom'})
        changed.append('4CDFBD4D')
    return {'linear_reductio':'4719B28D','t7_first_common':'35A60E48','th3_opening':'4CDFBD4D','reconciled_rails':changed}

def align_reviewed_b68(root):
    ledger_path=Path(__file__).resolve().parents[1]/'review/qabli-one-ordered-native-review.json'
    ledger=json.loads(ledger_path.read_text(encoding='utf-8'))['paragraphs']
    plans={
        '269798EF': ('20D2DD7F','1697B508','5508B2D8'),
        '4B1E1B29': ('5D04DF6A','51F229F9','5241040E'),
        '41DB2E65': ('0742087A',None,'03C5DE26'),
    }
    watched=set(plans)|{d for d,_,_ in plans.values()}
    if not watched & ledger.keys():return None
    assert watched <= ledger.keys(), 'partial B68 word scope'
    by={}
    for p in root.iter(W+'p'):
        if p.get(PID) in watched:
            assert p.get(PID) not in by
            by[p.get(PID)]=p
    assert set(by)==watched
    def in_state(state):
        return all([n.text or '' for n in p.iter(W+'t')]==ledger[k][state] for k,p in by.items())
    if in_state('before'):return None
    assert in_state('after'), 'mixed B68 word inputs'
    out=[]
    for t in root.iter(W+'tbl'):
        if cap(t)!='QabliFitch':continue
        rs=rows(t)
        if not rs or rs[0]['pid'] not in plans:continue
        start=rs[0]['pid'];d,merge,discharge=plans[start]
        by_row={r['pid']:r for r in rs}
        assert d in by_row and discharge in by_row and by_row[discharge]['depth']==0
        cells=rs[0]['tr'].findall(W+'tc')
        assert rs[0]['depth']==1 and edges(cells[1]) in ({'right'},{'right','bottom'})
        rail=cells[1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom')
        body=cells[-1].find(W+'tcPr/'+W+'tcBorders/'+W+'bottom')
        assert 'bottom' in edges(cells[-1]) and rail is not None and body is not None and not txt(cells[1]).strip()
        rail.attrib.clear()
        rail.attrib.update(body.attrib)
        if merge:
            m=by_row[merge]; opening=by_row[d]
            cs=m['tr'].findall(W+'tc')
            assert opening['depth']==1 and m['depth'] in (0,1)
            if m['depth']==0:
                grid=[int(x.get(W+'w')) for x in t.findall(W+'tblGrid/'+W+'gridCol')]
                assert len(cs)==2 and len(grid) in (3,4)
                openrail=opening['tr'].findall(W+'tc')[1]
                assert edges(openrail)=={'right'}
                m['tr'].insert(m['tr'].index(cs[-1]),deepcopy(openrail))
                width_cell(cs[-1],sum(grid[2:]),span=len(grid)-2)
            else:
                assert edges(cs[1])=={'right'}
        out.append(start)
    assert set(out)==set(plans) and len(out)==3
    return {'opening_rail':out,'common_before_discharge':['1697B508','51F229F9']}

def keep_reviewed_b68_forks(root):
    # Let the native fork and convergence rows flow together without detaching
    # their connectors at a page boundary. Keep the M8/M9 rubrics with step 1.
    openings=('20D2DD7F','5D04DF6A','0742087A')
    with_next=(*openings,'54880E5A','21ECDAEF','1EFBD873','51CD7444',
               '49C1F87C','31669C18','487EFF8A','0B4BDA0F','77F92B97',
               '23457BAF','3BA69FF2','0252E9AC')
    wanted=set(with_next)
    by={}
    for p in root.iter(W+'p'):
        if p.get(PID) in wanted:
            assert p.get(PID) not in by
            by[p.get(PID)]=p
    assert set(by)==wanted
    changed=[]
    for pid in with_next:
        pr=by[pid].find(W+'pPr')
        assert pr is not None
        keeps=pr.findall(W+'keepNext')
        assert len(keeps)<=1
        if keeps:
            assert keeps[0].get(W+'val','1')=='1'
        else:
            idx=1 if len(pr) and pr[0].tag==W+'pStyle' else 0
            pr.insert(idx,E.Element(W+'keepNext',{W+'val':'1'}))
            changed.append(pid)
    for pid,branch_ids in zip(openings,
            (('54880E5A','029B7BE6','21ECDAEF'),
             ('1EFBD873','3EAB7FAE','544E1020','51CD7444'),
             ('0B4BDA0F','77F92B97')), strict=True):
        branch=next(by[pid].iterancestors(W+'tr')).getnext()
        assert branch is not None and branch.tag==W+'tr'
        assert tuple(p.get(PID) for p in branch.iter(W+'p') if p.get(PID))==branch_ids
        pr=branch.find(W+'trPr')
        if pr is None:
            pr=E.Element(W+'trPr')
            branch.insert(0,pr)
        assert pr.find(W+'cantSplit') is None
        E.SubElement(pr,W+'cantSplit')
    return {'keep_next_added':changed,'unsplittable_forks':list(openings)}

def signature(root):
    return [(p.get(PID),txt(p)) for p in root.iter(W+'p') if p.get(PID) or txt(p)]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.input) as z:
        root=E.fromstring(z.read('word/document.xml'));before=signature(root)
        restored=strip_existing(root)
        repaired_numbers=canonicalize_number_cells(root)
        closed_reviewed_rails=close_reviewed_t2_branch_rails(root)
        b58_profile=align_reviewed_qabli_t6_to_t8(root)
        b68_profile=align_reviewed_b68(root)
        from reviewed_nun_direct import flatten, ROWS as nun_rows
        nun=flatten(root, rows, cap)
        nun_profile,nun_numbers=nun if nun is not None else (None,{})
        q=[t for t in root.iter(W+'tbl') if cap(t)=='QabliFitch']
        report={'qabli_tables':len(q),'existing_divisions_stripped':restored,'repaired_number_cells':repaired_numbers,'closed_reviewed_t2_rails':closed_reviewed_rails,'formatted':[],'skipped':[]}
        if nun_profile is not None:
            report['reviewed_nun_direct']=nun_profile
        if b58_profile is not None:
            report['reviewed_t6_to_t8_scope']=b58_profile
        if b68_profile is not None:
            report['reviewed_b68_scope']=b68_profile
        for t in q:
            pr=t.find(W+'tblPr');width=int(pr.find(W+'tblW').get(W+'w'))
            transform(t,width,report,0)
        if b68_profile is not None:
            b68_profile.update(keep_reviewed_b68_forks(root))
        after=signature(root)
        if nun_profile is not None:
            prefixes={k:str(i)+' ' for i,k in enumerate(nun_rows,1)}
            assert all(v.startswith(prefixes[k]) for k,v in after if k in prefixes)
            after=[pair for k,v in after for pair in
                   ([(None,nun_numbers[k]),(k,v[len(prefixes[k]):])] if k in prefixes else [(k,v)])]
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
