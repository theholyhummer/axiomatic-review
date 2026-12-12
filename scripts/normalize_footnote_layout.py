#!/usr/bin/env python3
"""Native RTL footnotes and a reserved footer clearance, without editing content."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
import re, sys, json
from lxml import etree as E
from normalize_book_layout import W, PORDER, RORDER, prop, props, parse, serial, content_signature

DOC='word/document.xml'
FN='word/footnotes.xml'
ST='word/styles.xml'
ROOT=Path(__file__).resolve().parents[1]
R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
SORDER='headerReference footerReference footnotePr endnotePr type pgSz pgMar paperSrc pgBorders lnNumType pgNumType cols formProt vAlign noEndnote titlePg textDirection bidi rtlGutter docGrid printerSettings sectPrChange'.split()
FONT='Traditional Arabic'
GAP=900 # twips: reserve 45 pt between body/notes limit and footer edge
MIN_BOTTOM=1152 # 0.8 inch; never reduce a pre-existing bottom margin

def on(e):
    return e is not None and e.get(W+'val','1').lower() not in ('0','false','off')
def stylemap(root):
    return {s.get(W+'styleId'):s for s in root.findall(W+'style') if s.get(W+'type')=='paragraph'}
def direction(styles, sid, default=False, seen=None):
    if seen is None:seen=set()
    if sid in seen:return default
    seen=seen|{sid}
    s=styles.get(sid)
    if s is None:return default
    b=s.find(W+'pPr/'+W+'bidi')
    if b is not None:return on(b)
    base=s.find(W+'basedOn')
    return direction(styles,base.get(W+'val'),default,seen) if base is not None else default
def default_dir(root):
    return on(root.find(W+'docDefaults/'+W+'pPrDefault/'+W+'pPr/'+W+'bidi'))
def para_style(p):
    s=p.find(W+'pPr/'+W+'pStyle')
    return s.get(W+'val') if s is not None else 'Normal'
def body_sig(root):
    return content_signature(root)
def normalize_style(root):
    ss=stylemap(root); assert 'Normal' in ss
    default=default_dir(root)
    previous={sid:direction(ss,sid,default) for sid in ss}
    prop(props(ss['Normal'],'pPr'),'bidi',PORDER,val='1')
    # The default style is RTL for native separator placement. Restore inherited
    # directions in every unrelated named style so LTR equations, cover, TOC, etc.
    # keep their previous layout.
    for sid,s in ss.items():
        if sid not in ('Normal','FootnoteText') and direction(ss,sid,default)!=previous[sid]:
            prop(props(s,'pPr'),'bidi',PORDER,val=int(previous[sid]))
    if 'FootnoteText' in ss:
        note_para(props(ss['FootnoteText'],'pPr'),False,style=True)
        note_run(props(ss['FootnoteText'],'rPr'),False)
    for sid,s in ss.items():
        if sid not in ('Normal','FootnoteText'):
            assert direction(ss,sid,default)==previous[sid],sid
    for sid,s in ss.items():
        if sid in ('Normal','FootnoteText'):
            canonical_order(s,'name aliases basedOn next link autoRedefine hidden uiPriority semiHidden unhideWhenUsed qFormat locked personal personalCompose personalReply rsid pPr rPr tblPr trPr tcPr tblStylePr'.split())
    return previous['Normal']
def canonical_order(element, order):
    """Keep all existing properties; put them in schema order in one pass."""
    rank={W+tag:i for i,tag in enumerate(order)}
    children=list(element)
    sorted_children=sorted(children,key=lambda c:rank.get(c.tag,len(rank)))
    if children!=sorted_children:
        for child in children:element.remove(child)
        for child in sorted_children:element.append(child)

def note_run(rp,mark=False):
    prop(rp,'rFonts',RORDER,ascii=FONT,hAnsi=FONT,eastAsia=FONT,cs=FONT)
    prop(rp,'b',RORDER,val='0');prop(rp,'bCs',RORDER,val='0')
    prop(rp,'color',RORDER,val='000000')
    prop(rp,'sz',RORDER,val='24');prop(rp,'szCs',RORDER,val='24')
    prop(rp,'rtl',RORDER,val='1');prop(rp,'lang',RORDER,bidi='ar-SA')
    if mark:prop(rp,'vertAlign',RORDER,val='superscript')
    canonical_order(rp,RORDER)
def note_para(pp,separator,style=False):
    if not style:prop(pp,'pStyle',PORDER,val='Normal' if separator else 'FootnoteText')
    prop(pp,'bidi',PORDER,val='1')
    # Logical start means the physical right edge in an RTL paragraph.
    prop(pp,'jc',PORDER,val='start')
    prop(pp,'ind',PORDER,left='0',right='0',firstLine='0')
    prop(pp,'spacing',PORDER,before='0',after='100' if separator else '60',line='240',lineRule='auto')
    prop(pp,'keepNext',PORDER,val='0');prop(pp,'keepLines',PORDER,val='0')
    prop(pp,'snapToGrid',PORDER,val='0')
    note_run(props(pp,'rPr'),False)
    canonical_order(pp,PORDER)
def normalize_notes(root):
    # Retain both native separator marks and all original note texts and IDs.
    notes=root.findall(W+'footnote')
    for n in notes:
        nid=int(n.get(W+'id'))
        kind=n.get(W+'type','')
        separator=kind in ('separator','continuationSeparator') or nid in (-1,0)
        if separator:
            tag='continuationSeparator' if kind=='continuationSeparator' or n.find('.//'+W+'continuationSeparator') is not None else 'separator'
            n.set(W+'type',tag)
            assert len(list(n.iter(W+tag)))==1,(nid,tag)
        for p in n.iter(W+'p'):
            pp=props(p,'pPr')
            # Older generator could have inserted a second pPr on separators.
            for dup in p.findall(W+'pPr')[1:]:
                for child in list(dup):
                    if pp.find(child.tag) is None:pp.append(child)
                p.remove(dup)
            note_para(pp,separator)
            for r in p.findall(W+'r'):
                rp=props(r,'rPr')
                note_run(rp,r.find(W+'footnoteRef') is not None)
    for n in notes:
        for p in n.iter(W+'p'):
            assert len(p.findall(W+'pPr'))==1
            assert p.find(W+'pPr/'+W+'jc').get(W+'val')=='start'
            assert on(p.find(W+'pPr/'+W+'bidi'))
    return len([n for n in notes if int(n.get(W+'id'))>0])
def preserve_normal(root,previous):
    # Explicit direct direction on all pre-existing Normal paragraphs that
    # would otherwise change because the default style has changed.
    if previous:return 0
    count=0
    for p in root.iter(W+'p'):
        if para_style(p)=='Normal' and p.find(W+'pPr/'+W+'bidi') is None:
            prop(props(p,'pPr'),'bidi',PORDER,val='0');count+=1
    return count
def normalize_sections(root):
    rows=[]
    for s in root.iter(W+'sectPr'):
        # Normalize only interior running-text sections.  During intermediate
        # rebuild stages they may still reference the blank running footer;
        # classic running headers distinguish them from the inner title page.
        footer_ids={f.get(R+'id') for f in s.findall(W+'footerReference')}
        header_ids={h.get(R+'id') for h in s.findall(W+'headerReference')}
        interior=('rIdRunningFooterPage' in footer_ids or
                  any((rid or '').startswith('rIdClassicHeader') for rid in header_ids))
        if not interior:continue
        m=s.find(W+'pgMar');assert m is not None
        old=int(m.get(W+'bottom','720'));footer=int(m.get(W+'footer','288'))
        new=max(old,MIN_BOTTOM,footer+GAP)
        m.set(W+'bottom',str(new))
        prop(s,'bidi',SORDER,val='1')
        fp=s.find(W+'footnotePr')
        if fp is not None:
            pos=fp.find(W+'pos')
            if pos is not None:pos.set(W+'val','pageBottom')
        assert new-footer>=GAP
        rows.append({'bottom_before':old,'bottom_after':new,'footer':footer,'clearance':new-footer})
    return rows
def note_sig(root):
    return [(n.get(W+'id'),tuple(t.text or '' for t in n.iter(W+'t')),len(list(n.iter(W+'footnoteRef'))),len(list(n.iter(W+'separator'))),len(list(n.iter(W+'continuationSeparator')))) for n in root.findall(W+'footnote')]
def story(k):
    return k==DOC or bool(re.fullmatch(r'word/(?:header\d+|footer\d+|endnotes|comments)\.xml',k))
def normalize_page_footer(root):
    fields=[f for f in root.iter(W+'fldSimple') if f.get(W+'instr','').strip()=='PAGE']
    assert len(fields)==1
    p=fields[0].getparent()
    assert p.tag==W+'p'
    pp=props(p,'pPr')
    prop(pp,'bidi',PORDER,val='0')
    prop(pp,'jc',PORDER,val='center')
    prop(pp,'ind',PORDER,left='0',right='0',firstLine='0')
    prop(pp,'spacing',PORDER,before='0',after='0',line='240',lineRule='auto')
    prop(pp,'snapToGrid',PORDER,val='0')
    canonical_order(pp,PORDER)
    for run in fields[0].iter(W+'r'):
        prop(props(run,'rPr'),'rtl',RORDER,val='0')
        canonical_order(props(run,'rPr'),RORDER)

def transform(z):
    changes={}
    s=parse(z.read(ST));previous=normalize_style(s);changes[ST]=serial(s)
    if 'word/stylesWithEffects.xml' in z.namelist():
        e=parse(z.read('word/stylesWithEffects.xml'));normalize_style(e);changes['word/stylesWithEffects.xml']=serial(e)
    preserved=0;sections=[]
    for k in z.namelist():
        if not story(k):continue
        r=parse(z.read(k));sig=body_sig(r)
        c=preserve_normal(r,previous);preserved+=c
        if k==DOC:sections=normalize_sections(r)
        if k=='word/footer21.xml':normalize_page_footer(r)
        assert body_sig(r)==sig,('story content altered',k)
        if c or k in (DOC,'word/footer21.xml'):changes[k]=serial(r)
    f=parse(z.read(FN));sig=note_sig(f);count=normalize_notes(f)
    assert note_sig(f)==sig,'footnote material altered'
    changes[FN]=serial(f)
    d=parse(changes[DOC])
    refs=[x.get(W+'id') for x in d.iter(W+'footnoteReference')]
    ids=[n.get(W+'id') for n in f.findall(W+'footnote') if int(n.get(W+'id'))>0]
    assert sorted(refs)==sorted(ids) and len(refs)==len(set(refs))
    assert on(stylemap(parse(changes[ST]))['Normal'].find(W+'pPr/'+W+'bidi'))
    assert sections and all(x['clearance']>=GAP for x in sections)
    return changes,{'native_notes':count,'normal_paragraphs_preserved':preserved,'sections':sections,'separator_direction':'RTL','alignment':'start'}
def patch(path):
    path=Path(path);assert path.name!='r2.docx'
    tmp=path.with_name(path.name+'.footnotes-tmp')
    try:
        with ZipFile(path) as a:
            changes,report=transform(a)
            with ZipFile(tmp,'w') as b:
                b.comment=a.comment
                for item in a.infolist():b.writestr(copy(item),changes.get(item.filename,a.read(item.filename)))
            with ZipFile(tmp) as b:
                assert b.testzip() is None and a.namelist()==b.namelist()
                assert all(a.read(k)==b.read(k) for k in a.namelist() if k not in changes)
                second,_=transform(b)
                for k,v in second.items():
                    if b.read(k)!=v:
                        # XML attribute order and namespace serialization are immaterial.
                        x=parse(b.read(k)); y=parse(v)
                        def semantic(e):
                            return (e.tag,dict(e.attrib),e.text,e.tail,tuple(semantic(c) for c in e))
                        if semantic(x)!=semantic(y):
                            def difference(x,y,path=''):
                                path += '/'+str(x.tag).split('}')[-1]
                                if (x.tag,dict(x.attrib),x.text,x.tail)!=(y.tag,dict(y.attrib),y.text,y.tail):
                                    return path, E.tostring(x)[:350], E.tostring(y)[:350]
                                if len(x)!=len(y):return path, 'children', [c.tag for c in x], [c.tag for c in y]
                                for a,c in zip(x,y):
                                    if semantic(a)!=semantic(c):return difference(a,c,path)
                            raise AssertionError((k,difference(x,y)))
        tmp.replace(path)
    finally:tmp.unlink(missing_ok=True)
    print('Verified native RTL footnotes and separator, logical start alignment, reserved footer clearance, intact notes and automatic references.')
    print('FOOTNOTE_LAYOUT '+json.dumps(report,ensure_ascii=False))
    return report
if __name__=='__main__':
    patch(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
