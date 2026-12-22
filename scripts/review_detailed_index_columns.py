"""Reversible native two-column detailed index. No changes to source bookmarks."""
from collections import Counter
from copy import deepcopy
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
MARK='AuthorDetailedIndexColumns'
TOC='ClassicDetailedTOC'
OLD_TAB='10306'   # verified full-width, 105? original A4 content width 10466
COL_WIDTH=5233
CELL_PADDING=150
NEW_TAB=str(COL_WIDTH-2*CELL_PADDING-80)
OTHER_LABEL='التناقضات والإلزامات'

def attr(**kw):
    return {W+k:str(v) for k,v in kw.items()}
def child(parent,tag,**kw):
    return E.SubElement(parent,W+tag,attr(**kw))
def txt(p): return ''.join(n.text or '' for n in p.iter(W+'t')).strip()
def caption(p):
    h=p.find(W+'hyperlink')
    return txt(h) if h is not None else txt(p)
def content(root):
    b=root.find(W+'body')
    hits=[s for s in b.findall(W+'sdt') if (tag:=s.find(W+'sdtPr/'+W+'tag')) is not None and tag.get(W+'val')==TOC]
    assert len(hits)==1,('native detailed TOC',len(hits))
    c=hits[0].find(W+'sdtContent')
    assert c is not None
    return c
def mark(t):
    a=t.find(W+'tblPr/'+W+'tblCaption')
    return a is not None and a.get(W+'val')==MARK
def tables(c):
    t=[p for p in c.findall(W+'tbl') if mark(p)]
    assert len(t)<=1
    return t
def find_boundary(ps,check,description):
    ix=[i for i,p in enumerate(ps) if check(caption(p))]
    assert len(ix)==1,(description,ix)
    return ix[0]
def check_entry(p):
    assert p.tag==W+'p'
    assert len(p.findall(W+'hyperlink'))==1
    h=p.find(W+'hyperlink'); anchor=h.get(W+'anchor')
    assert anchor and anchor.startswith('DToc'),anchor
    field=[(t.text or '').split() for t in p.iter(W+'instrText')]
    assert field==[['PAGEREF',anchor,'\\h']],(anchor,field)
    return anchor,caption(p),tuple(t.text or '' for t in p.iter(W+'t')),tuple((x.text or '') for x in p.iter(W+'instrText'))
def signature(ps):
    return Counter(check_entry(p) for p in ps)
def set_column_para(p,reverse=False):
    pp=p.find(W+'pPr'); assert pp is not None
    tabs=pp.findall(W+'tabs/'+W+'tab')
    assert len(tabs)==1 and tabs[0].get(W+'leader')=='dot' and tabs[0].get(W+'val')=='right'
    jc=pp.find(W+'jc'); assert jc is not None
    old_pos,new_pos=(NEW_TAB,OLD_TAB) if reverse else (OLD_TAB,NEW_TAB)
    old_jc,new_jc=('right','center') if reverse else ('center','right')
    assert tabs[0].get(W+'pos')==old_pos,(caption(p),'tab',tabs[0].get(W+'pos'),old_pos)
    assert jc.get(W+'val')==old_jc,(caption(p),'jc',jc.get(W+'val'),old_jc)
    tabs[0].set(W+'pos',new_pos)
    jc.set(W+'val',new_jc)
def heading(label):
    p=E.Element(W+'p')
    pp=child(p,'pPr');child(pp,'pStyle',val='Normal');child(pp,'keepNext',val=0);child(pp,'keepLines',val=1)
    child(pp,'bidi',val=1);child(pp,'snapToGrid',val=0)
    child(pp,'spacing',before=90,after=130,line=300,lineRule='auto')
    child(pp,'ind',left=0,right=0,firstLine=0);child(pp,'jc',val='center')
    child(pp,'outlineLvl',val=9)
    r=child(p,'r');pr=child(r,'rPr')
    child(pr,'rFonts',ascii='Traditional Arabic',hAnsi='Traditional Arabic',cs='Traditional Arabic',eastAsia='Traditional Arabic')
    child(pr,'b',val=1);child(pr,'bCs',val=1);child(pr,'color',val='000000')
    child(pr,'sz',val=36);child(pr,'szCs',val=36);child(pr,'rtl',val=1)
    child(r,'t').text=label
    return p

def cell(row):
    c=child(row,'tc');pr=child(c,'tcPr');child(pr,'tcW',w=COL_WIDTH,type='dxa');child(pr,'vAlign',val='top')
    return c

def table(left,right):
    t=E.Element(W+'tbl');pr=child(t,'tblPr')
    # Explicit physical LTR cell order. The contents of each cell and heading
    # remain Arabic RTL. First cell is LEFT القضايا, second RIGHT الوصول.
    child(pr,'bidiVisual',val=0);child(pr,'tblW',w=2*COL_WIDTH,type='dxa')
    child(pr,'jc',val='center')
    br=child(pr,'tblBorders')
    for side in ('top','left','bottom','right','insideH','insideV'):
        if side in ('top','bottom','insideV'):
            child(br,side,val='single',sz=4,space=0,color='9A9A9A')
        else:child(br,side,val='nil')
    child(pr,'tblLayout',type='fixed')
    mar=child(pr,'tblCellMar')
    for side in ('top','left','bottom','right'):child(mar,side,w=(CELL_PADDING if side in ('left','right') else 60),type='dxa')
    child(pr,'tblCaption',val=MARK)
    grid=child(t,'tblGrid')
    for _ in range(2):child(grid,'gridCol',w=COL_WIDTH)
    head=child(t,'tr');trpr=child(head,'trPr');child(trpr,'cantSplit');child(trpr,'tblHeader')
    cell(head).append(heading('القضايا'));cell(head).append(heading('الوصول'))
    tr=child(t,'tr')
    # One flowing body row: both independent lists remain top-aligned and can
    # paginate independently. Native repeating header follows continuation.
    for rows in (left,right):
        c=cell(tr)
        for p in rows:
            set_column_para(p)
            c.append(p)
    return t

def read_table(t):
    assert mark(t)
    tr=t.findall(W+'tr');assert len(tr)==2
    hdr=tr[0].findall(W+'tc');cells=tr[1].findall(W+'tc')
    assert len(hdr)==len(cells)==2
    assert [txt(x) for x in hdr]==['القضايا','الوصول']
    assert t.find(W+'tblPr/'+W+'bidiVisual').get(W+'val')=='0'
    assert tr[0].find(W+'trPr/'+W+'tblHeader') is not None
    assert all(c.find(W+'tcPr/'+W+'tcW').get(W+'w')==str(COL_WIDTH) for c in hdr+cells)
    left,right=[list(c.findall(W+'p')) for c in cells]
    assert left and right
    assert all(check_entry(p) for p in left+right)
    return left,right

def apply(root,*,reverse=False):
    """Return change count; operation is idempotent; reverse on original is no-op."""
    c=content(root);ts=tables(c)
    if reverse:
        if not ts:return 0
        t=ts[0];left,right=read_table(t)
        ix=list(c).index(t)
        following=list(c)[ix+1:]
        assert following and txt(following[0])==OTHER_LABEL
        other=following[1:]
        assert other and all(p.tag==W+'p' and check_entry(p) for p in other)
        assert caption(other[0]).startswith('الباب الثالث'),caption(other[0])
        split=find_boundary(right,lambda s:s.startswith('القسم الثالث: الترجيح والوجوب'),'continuation of Chapter 2')
        sig=signature(left+right+other)
        for p in left+right:set_column_para(p,reverse=True)
        for p in list(c)[ix:]:c.remove(p)
        for p in left+right[:split]+other+right[split:]:c.append(p)
        assert signature(list(c)[ix:])==sig
        return 1
    if ts:
        verify(root)
        return 0
    ps=list(c)
    assert all(p.tag==W+'p' for p in ps)
    q=find_boundary(ps,lambda s:s=='الباب الأول','proposition chapter')
    w=find_boundary(ps,lambda s:s=='الباب الثاني','connection chapter')
    o=find_boundary(ps,lambda s:s.startswith('الباب الثالث:'),'causation chapter')
    continuation=find_boundary(ps,lambda s:s.startswith('القسم الثالث: الترجيح والوجوب'),'connection continuation')
    assert 0<q<w<o<continuation<len(ps)
    pre,left,right,other=ps[:q],ps[q:w],ps[w:o]+ps[continuation:],ps[o:continuation]
    assert any(caption(p)=='القبليات' for p in pre)
    sig=signature(ps[1:])
    # Move original paragraphs, never regenerate title content or PAGEREF.
    t=table(left,right)
    for p in other:c.remove(p)
    c.append(t)
    c.append(heading(OTHER_LABEL))
    for p in other:c.append(p)
    assert signature([*list(c)[:q][1:],*left,*right,*other])==sig
    verify(root)
    return 1

def verify(root):
    c=content(root);t=tables(c);assert len(t)==1
    left,right=read_table(t[0]);ps=list(c);i=ps.index(t[0])
    assert caption(left[0])=='الباب الأول' and caption(right[0])=='الباب الثاني'
    assert any(caption(p)=='القبليات' for p in ps[:i])
    assert txt(ps[i+1])==OTHER_LABEL
    other=ps[i+2:]
    assert other and caption(other[0]).startswith('الباب الثالث')
    entries=ps[1:i]+left+right+other
    ids=[check_entry(p)[0] for p in entries]
    assert len(ids)==len(set(ids)),('duplicated detailed-index anchors',len(ids))
    known={b.get(W+'name') for b in root.iter(W+'bookmarkStart')}
    assert set(ids)<=known,('unresolved detailed-index references',set(ids)-known)
    assert all(p.find(W+'pPr/'+W+'tabs/'+W+'tab').get(W+'pos')==NEW_TAB for p in left+right)
    return {'prelude_and_qabli_entries':i-1,'propositions_left_entries':len(left),'connections_right_entries':len(right),'other_entries':len(other),'total_native_links':len(ids)}
