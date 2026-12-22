"""Author-approved title notice and four reserved, live front-index destinations.

The reserved headings are not completed scholarly indexes and contain no invented
external link. Native front TOC and PAGEREF fields stay live; absent page cache
is represented by a neutral dash until an office layout engine refreshes fields.
"""
from copy import deepcopy
from lxml import etree as E

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
T='{http://schemas.microsoft.com/office/word/2010/wordml}textId'
SPACE='{http://www.w3.org/XML/1998/namespace}space'
NOTICE_ID='700B50F0'
NOTICE_LINES=('لفحص صحة الانتقالات البرهانية في نموذج Lean', 'ومتابعة التحديثات يُرجع إلى الرابط نفسه في الملحق الرقمي.')
NOTICE=' '.join(NOTICE_LINES)
TITLE_AFTER='700B5004'
FRONT_LAST='700C600B'
FRONT_END='700C600C'
TAIL='01AD3695'
ENTRIES=(
 ('700C61F0','700D60F0','People','فهرس الأعلام (الذكر والمناقشة)'),
 ('700C61F1','700D60F1','TechnicalTerms','فهرس المصطلحات'),
 ('700C61F2','700D60F2','ExplicitReferences','فهرس المراجع الصريحة'),
 ('700C61F3','700D60F3','DigitalAppendix','الملحق الرقمي'),
)
APPENDIX_TEXT_ID='700D60F4'
APPENDIX_TEXT='رابط نموذج Lean والتحديثات الخاصة به يُدرج عند اعتماد الملحق الرقمي.'
ADDED={NOTICE_ID,APPENDIX_TEXT_ID,*[x[0] for x in ENTRIES],*[x[1] for x in ENTRIES]}

def attrs(**v):return {W+k:str(x) for k,x in v.items()}
def tag(node,k,**kw):return E.SubElement(node,W+k,attrs(**kw))
def text(p):return ''.join(t.text or '' for t in p.iter(W+'t')).strip()
def unique(root,pid):
    found=[p for p in root.find(W+'body').findall(W+'p') if p.get(A)==pid]
    assert len(found)==1,(pid,len(found))
    return found[0]
def prop(p,size,font='Traditional Arabic',bold=True,rtl=True):
    r=tag(p,'r');rp=tag(r,'rPr')
    tag(rp,'rFonts',ascii=font,hAnsi=font,cs=font,eastAsia=font)
    tag(rp,'b',val=int(bold));tag(rp,'bCs',val=int(bold))
    tag(rp,'color',val='000000');tag(rp,'sz',val=size*2);tag(rp,'szCs',val=size*2)
    tag(rp,'rtl',val=int(rtl));return r
def paragraph(pid,txt,size=17,bold=True,first=False,space_after=80,space_before=0,keep=False,line=275):
    p=E.Element(W+'p',{A:pid,T:'77777777'})
    pr=tag(p,'pPr');tag(pr,'pStyle',val='Normal')
    tag(pr,'keepNext',val=int(keep));tag(pr,'keepLines',val='1')
    if first:tag(pr,'pageBreakBefore',val='1')
    tag(pr,'bidi',val='1');tag(pr,'snapToGrid',val='0')
    tag(pr,'spacing',before=space_before,after=space_after,line=line,lineRule='auto')
    tag(pr,'ind',left='0',right='0',firstLine='0');tag(pr,'jc',val='center')
    tag(pr,'outlineLvl',val='9')
    t=tag(prop(p,size,bold=bold),'t');t.set(SPACE,'preserve');t.text=txt
    return p

def field_end_run(p):
    assert len(p)>1
    r=p[-1]
    assert r.tag==W+'r'
    f=r.find(W+'fldChar');assert f is not None and f.get(W+'fldCharType')=='end'
    return r

def front_row(template,pid,key,label):
    """Clone only the established row geometry; migrate field closure separately."""
    p=deepcopy(template);p.set(A,pid)
    assert text(p).startswith('الفهرس التفصيلي')
    li=p.find(W+'hyperlink');assert li is not None
    assert li.get(W+'anchor')=='FrontIndexDetailed'
    li.set(W+'anchor','FrontIndex'+key)
    [lt]=list(li.iter(W+'t'));lt.text=label
    [i]=list(p.iter(W+'instrText'))
    assert (i.text or '').strip()=='PAGEREF FrontIndexDetailed \\h'
    i.text=' PAGEREF FrontIndex'+key+' \\h '
    fields=list(p.iter(W+'fldChar'));assert [f.get(W+'fldCharType') for f in fields]==['begin','separate','end','end']
    fields[0].set(W+'dirty','true')
    value=[t for t in p.iter(W+'t') if t is not lt];assert len(value)==1
    value[0].text='—' # never invent pagination
    p.remove(field_end_run(p))
    return p

def bookmark_heading(root,pid,key,label,bid,first=False):
    p=paragraph(pid,label,22,True,first=first,space_before=120,space_after=180)
    name='FrontIndex'+key
    begin=E.Element(W+'bookmarkStart',attrs(id=bid,name=name));p.insert(1,begin)
    f=tag(p,'r');tag(f,'fldChar',fldCharType='begin')
    i=tag(tag(p,'r'),'instrText');i.set(SPACE,'preserve');i.text=' TC "'+label+'" \\f F \\l 1 '
    f=tag(p,'r');tag(f,'fldChar',fldCharType='end')
    tag(p,'bookmarkEnd',id=bid)
    return p

def verify(root,required=False):
    body=root.find(W+'body')
    seen_rows=[p.get(A) for p in root.iter(W+'p') if p.get(A) in ADDED]
    seen=set(seen_rows)
    assert len(seen_rows)==len(seen),('duplicate author frontmatter anchors',seen_rows)
    if not seen:
        assert not required,'missing author frontmatter'
        return False
    assert seen==ADDED,('partial author frontmatter',ADDED-seen)
    n=unique(root,NOTICE_ID);assert n.getparent() is body and n.getprevious() is unique(root,TITLE_AFTER)
    assert text(n)==NOTICE
    assert all(p.get(W+'val') in ('1','true','on') for p in n.iter(W+'b'))
    assert all(p.get(W+'val') in ('1','true','on') for p in n.iter(W+'bCs'))
    assert list(n.iter(W+'b')) and list(n.iter(W+'bCs'))
    assert not list(n.iter(W+'drawing')) and not list(n.iter(W+'sectPr'))
    base=unique(root,FRONT_LAST);end=unique(root,FRONT_END);tail=unique(root,TAIL)
    rows=[unique(root,x[0]) for x in ENTRIES]
    headings=[unique(root,x[1]) for x in ENTRIES]
    assert all(p.getparent() is body for p in [base,end,*rows,*headings,tail])
    assert list(body)[body.index(base)+1:body.index(end)]==rows
    toc=headings[0].getprevious()
    assert toc.tag==W+'sdt'
    assert toc.find(W+'sdtPr/'+W+'tag').get(W+'val')=='ClassicDetailedTOC'
    extra=unique(root,APPENDIX_TEXT_ID)
    assert list(body)[body.index(toc)+1:body.index(tail)]==headings+[extra]
    assert text(extra)==APPENDIX_TEXT
    old_types=[f.get(W+'fldCharType') for f in base.iter(W+'fldChar')]
    assert old_types==['begin','separate','end']
    for i,(row,heading,(_,_,key,label)) in enumerate(zip(rows,headings,ENTRIES,strict=True)):
        li=row.find(W+'hyperlink')
        assert li is not None and li.get(W+'anchor')=='FrontIndex'+key and text(li)==label
        assert [x.text.strip() for x in row.iter(W+'instrText')]==['PAGEREF FrontIndex'+key+' \\h']
        assert [x.get(W+'fldCharType') for x in row.iter(W+'fldChar')]==['begin','separate','end']+(['end'] if i==len(rows)-1 else [])
        assert text(heading)==label
        named=[x for x in root.iter(W+'bookmarkStart') if x.get(W+'name')=='FrontIndex'+key]
        assert len(named)==1 and named[0].getparent() is heading
        bid=named[0].get(W+'id')
        assert [x.get(W+'id') for x in heading.iter(W+'bookmarkEnd')]==[bid]
        assert [x.text.strip() for x in heading.iter(W+'instrText')]==['TC "'+label+'" \\f F \\l 1']
    assert not any(list(p.iter(W+'sectPr')) for p in headings+rows+[extra])
    return True

def apply(root,*,reverse=False):
    if verify(root):
        if not reverse:return 0
        base=unique(root,FRONT_LAST)
        last=unique(root,ENTRIES[-1][0]);base.append(field_end_run(last))
        for pid in ADDED:
            p=unique(root,pid);p.getparent().remove(p)
        assert not verify(root)
        return len(ADDED)
    if reverse:return 0
    body=root.find(W+'body');title=unique(root,TITLE_AFTER)
    base=unique(root,FRONT_LAST);end=unique(root,FRONT_END);tail=unique(root,TAIL)
    assert title.getparent() is body and base.getparent() is body and end.getparent() is body and tail.getparent() is body
    assert base.getnext() is end
    toc=tail.getprevious();assert toc.tag==W+'sdt' and toc.find(W+'sdtPr/'+W+'tag').get(W+'val')=='ClassicDetailedTOC'
    # Notice uses an independent anchor. Existing title, quotation, and cover
    # nodes are unchanged.
    notice=paragraph(NOTICE_ID,NOTICE,15,True,space_after=30,line=340)
    notice.find(W+'pPr/'+W+'spacing').set(W+'lineRule','exact')
    r=notice.find(W+'r');t=r.find(W+'t');t.text=NOTICE_LINES[0]+' '
    tag(r,'br');tag(r,'t').text=NOTICE_LINES[1]
    title.addnext(notice)
    rows=[front_row(base,pid,key,label) for pid,_,key,label in ENTRIES]
    outer=field_end_run(base);rows[-1].append(outer)
    for p in rows:end.addprevious(p)
    ids={int(x.get(W+'id')) for x in root.iter(W+'bookmarkStart')}
    n=max(ids,default=0)+1
    for j,(_,pid,key,label) in enumerate(ENTRIES):
        tail.addprevious(bookmark_heading(root,pid,key,label,n+j,first=j==0))
    tail.addprevious(paragraph(APPENDIX_TEXT_ID,APPENDIX_TEXT,16,False,space_after=100))
    verify(root,required=True)
    return len(ADDED)
