#!/usr/bin/env python3
"""Book-wide final typographic pass. No inferential or textual change."""
from pathlib import Path
from copy import copy, deepcopy
from zipfile import ZipFile
import re, json, unicodedata, sys
from lxml import etree as E

ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
PORDER='pStyle keepNext keepLines pageBreakBefore framePr widowControl numPr suppressLineNumbers pBdr shd tabs suppressAutoHyphens kinsoku wordWrap overflowPunct topLinePunct autoSpaceDE autoSpaceDN bidi adjustRightInd snapToGrid spacing ind contextualSpacing mirrorIndents suppressOverlap jc textDirection textAlignment textboxTightWrap outlineLvl divId cnfStyle rPr sectPr pPrChange'.split()
RORDER='rStyle rFonts b bCs i iCs caps smallCaps strike dstrike outline shadow emboss imprint noProof snapToGrid vanish webHidden color spacing w kern position sz szCs highlight u effect bdr shd fitText vertAlign rtl cs em lang eastAsianLayout specVanish oMath rPrChange'.split()
TORDER='tblStyle tblpPr tblOverlap bidiVisual tblStyleRowBandSize tblStyleColBandSize tblW jc tblCellSpacing tblInd tblBorders shd tblLayout tblCellMar tblLook tblCaption tblDescription tblPrChange'.split()
CORDER='cnfStyle tcW gridSpan hMerge vMerge tcBorders shd noWrap tcMar textDirection tcFitText vAlign hideMark headers cellIns cellDel cellMerge tcPrChange'.split()
D=r'[0-9٠-٩۰-۹]'
def normalized(s):
    s=unicodedata.normalize('NFKC',s)
    s=''.join(c for c in s if not unicodedata.combining(c) and c!='ـ')
    return re.sub(r'\s+',' ',s).strip().replace('أ','ا').replace('إ','ا').replace('آ','ا')
def text(p): return ''.join(t.text or '' for t in p.iter(W+'t'))
def name(e): return E.QName(e).localname
def pid(p):return p.get(W14+'paraId','')
def style(p):
    x=p.find(W+'pPr/'+W+'pStyle')
    return x.get(W+'val','') if x is not None else ''
def prop(e,tag,order,**attrs):
    # Explicit direct formatting overrides the inherited style.
    for old in e.findall(W+tag):e.remove(old)
    n=E.Element(W+tag,{W+k:str(v) for k,v in attrs.items()})
    ranks={k:i for i,k in enumerate(order)}
    j=ranks.get(tag,len(order))
    for i,c in enumerate(e):
        if ranks.get(name(c),len(order))>j:
            e.insert(i,n);break
    else:e.append(n)
    return n
def props(e,tag):
    p=e.find(W+tag)
    if p is None:p=E.Element(W+tag);e.insert(0,p)
    return p
def label(t):
    if t in ('تمهيد','التمهيد','اشارة','اشارة - توضيح','اشارة – توضيح','القبليات','قبلي حجية المنطق','قبلي الانتقال','قبلي انتظام الانتقال البرهاني'):
        return True
    if len(t)>150:return False
    return bool(re.match(r'^(?:(?:ال)?قبلي|(?:ال)?قضي[ةه]|(?:ال)?وصل|(?:ال)?الزام|(?:ال)?تناقض)\s*(?:[/]\s*(?:ال)?مبرهنة\s*)?[-−–]?\s*'+D+r'+(?:[.,٫،]'+D+r'+)*(?:\s*$|\s*[(（/:—–-])',t)
        or re.match(r'^(?:ال)?فصل\s*(?:[/]\s*لازمة(?:\s*'+D+r'+)?\s*[:.-]*$|لازمة(?:\s*'+D+r'+)?\s*[:.-]*$|'+D+r'+\s*$)',t)
        or re.match(r'^(?:ال)?قبلي\s+(?:حجية المنطق|الانتقال)(?:\s*[:—-].*)?$',t))
def inside(t):
    if len(t)>180:return False
    return bool(re.match(r'^(?:(?:قسم\s+)?(?:ال)?(?:برهان|مسلمات|مسلمة|تعريفات|تعريف|مبرهنة|اعتراضات|اعتراض|تمهيدات(?: منطقية)?|مطلوب|ملحوظات|تنويهات|تنبيهات|نتيجة|نتائج|خطوات|فروع)|ملحق\s+(?:التقابل|الاعتراضات|التحقيق|البرهان)|(?:قسم\s+)?تنويه|تنبيه(?:\s|:|$)|ملحوظة(?:\s|:|$))(?:\s|[:：.]|$)',t))
def theorem_caption(p):
    """A proof-local numbered theorem is distinct from an original unit."""
    return bool(re.fullmatch(r'(?:ال)?مبرهنة\s*[-−–]?\s*'+D+r'+(?:[.,٫،]'+D+r'+)*\s*[:.]?',normalized(text(p))))
def theorem_title(p):
    if pid(p).startswith(('76E2','76E4')):
        return True
    previous=p.getprevious()
    return (previous is not None and previous.tag==W+'p' and
            theorem_caption(previous) and
            (style(p).lower().startswith('heading') or
             (style(p)=='Normal' and p.find(W+'pPr/'+W+'keepNext') is not None)))
def inline_objection(t):
    return bool(re.match(r'^(?:ال)?اعتراض\s+(?:[ابتثجحخدذرزسشصضطظعغفقكلمنهوي]|هـ|'+D+r'+)\s*[:：—–-]',t))
def plain_label(p,structural):
    pp=props(p,'pPr')
    prop(pp,'pStyle',PORDER,val='Heading3' if structural else 'Normal')
    prop(pp,'bidi',PORDER,val='1')
    prop(pp,'jc',PORDER,val='center')
    prop(pp,'ind',PORDER,left='0',right='0',firstLine='0')
    prop(pp,'outlineLvl',PORDER,val='2' if structural else '9')
    prop(pp,'keepNext',PORDER,val='1')
    prop(pp,'keepLines',PORDER,val='1')
    # Use the established 16-point book body size for labels demoted from headings.
    # Preserve the hierarchy and authored type size of genuine structural headings.
    for r in p.findall(W+'r'):
        if not text(r).strip() or r.find(W+'fldChar') is not None or r.find(W+'footnoteReference') is not None:continue
        rp=props(r,'rPr')
        if re.search(r'[\u0600-\u06ff]',text(r)):prop(rp,'rtl',RORDER,val='1')
        if not structural:
            prop(rp,'rFonts',RORDER,ascii='Traditional Arabic',hAnsi='Traditional Arabic',eastAsia='Traditional Arabic',cs='Traditional Arabic')
            prop(rp,'sz',RORDER,val='32');prop(rp,'szCs',RORDER,val='32')
            prop(rp,'b',RORDER,val='0');prop(rp,'bCs',RORDER,val='0')
            prop(rp,'color',RORDER,val='000000')
def regular_weight(p):
    for r in p.findall(W+'r'):
        if not text(r).strip() or r.find(W+'fldChar') is not None or r.find(W+'footnoteReference') is not None:continue
        rp=props(r,'rPr')
        prop(rp,'b',RORDER,val='0')
        prop(rp,'bCs',RORDER,val='0')
def align_original(p):
    pp=props(p,'pPr')
    prop(pp,'bidi',PORDER,val='1')
    prop(pp,'jc',PORDER,val='center')
    prop(pp,'ind',PORDER,left='0',right='0',firstLine='0')
    for r in p.findall(W+'r'):
        if re.search(r'[\u0600-\u06ff]',text(r)):
            prop(props(r,'rPr'),'rtl',RORDER,val='1')
def fix_table(t,term_table=False,borderless=False):
    tp=props(t,'tblPr')
    # Fitch geometry is maintained by its dedicated final renderer, never by table styling.
    caption=tp.find(W+'tblCaption')
    if caption is not None and caption.get(W+'val') in ('QabliFitch','MainFitchContinuous','WaslFitchContinuous','WaslFitchThroughTen','WaslFitchTenToTwenty','WaslFitchTwentyToThirtyFive','ChapterTwoHalfFitch','ChapterTwoHalfParallelFitch','ObligationFitch','ObligationParallelFitch','EarlyFitchContinuous','QabliExhaustiveDivision','QabliDivisionConnector','QabliDivisionBranchProof','PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof','ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof'):
        return
    prop(tp,'bidiVisual',TORDER,val='1')
    prop(tp,'jc',TORDER,val='center')
    prop(tp,'tblInd',TORDER,w='0',type='dxa')
    # Disable style-dependent banding, fills, and border effects.
    prop(tp,'tblLook',TORDER,val='0000',firstRow='0',lastRow='0',firstColumn='0',lastColumn='0',noHBand='1',noVBand='1')
    prop(tp,'shd',TORDER,val='clear',color='auto',fill='FFFFFF')
    borders=prop(tp,'tblBorders',TORDER)
    for edge in ('top','left','bottom','right','insideH','insideV'):
        if borderless:
            attrs={'val':'nil'}
        else:
            attrs={'val':'single','sz':'4','color':'000000','space':'0'}
        E.SubElement(borders,W+edge,{W+k:v for k,v in attrs.items()})
    mar=prop(tp,'tblCellMar',TORDER)
    for edge,w in [('top','65'),('left','90'),('bottom','65'),('right','90')]:
        E.SubElement(mar,W+edge,{W+'w':w,W+'type':'dxa'})
    for i,row in enumerate(t.findall(W+'tr')):
        trpr=row.find(W+'trPr')
        if i==0 and term_table:
            if trpr is None:trpr=props(row,'trPr')
            if trpr.find(W+'tblHeader') is None:E.SubElement(trpr,W+'tblHeader')
        for j,cell in enumerate(row.findall(W+'tc')):
            cp=props(cell,'tcPr')
            cb=prop(cp,'tcBorders',CORDER)
            for edge in ('top','left','bottom','right'):
                attrs={'val':'nil'} if borderless else {'val':'single','sz':'4','color':'000000','space':'0'}
                E.SubElement(cb,W+edge,{W+k:v for k,v in attrs.items()})
            prop(cp,'shd',CORDER,val='clear',color='auto',fill='FFFFFF')
            prop(cp,'vAlign',CORDER,val='top')
            for p in cell.findall(W+'p'):
                if not text(p).strip():continue
                pp=props(p,'pPr')
                prop(pp,'pStyle',PORDER,val='Normal')
                prop(pp,'outlineLvl',PORDER,val='9')
                prop(pp,'bidi',PORDER,val='1')
                prop(pp,'jc',PORDER,val='center')
                prop(pp,'ind',PORDER,left='0',right='0',firstLine='0')
                # Do not resize equations, numerical columns, or change any cell content.
                for r in p.findall(W+'r'):
                    if not text(r).strip():continue
                    rp=props(r,'rPr')
                    prop(rp,'color',RORDER,val='000000')
                    if term_table and j==0:
                        # The terminology column uses the same weight for all
                        # authored and newly inserted labels, including Arabic.
                        prop(rp,'b',RORDER,val='1')
                        prop(rp,'bCs',RORDER,val='1')
                    if re.search(r'[\u0600-\u06ff]',text(r)):prop(rp,'rtl',RORDER,val='1')
def serial(root):return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
def parse(raw):return E.fromstring(raw,E.XMLParser(remove_blank_text=False,huge_tree=True,resolve_entities=False))
def content_signature(root):
    # Compare every paragraph, text run, table cell, field, bookmark, equation,
    # drawing, footnote reference and section in the original order.
    keep={W+x for x in ['p','r','t','tbl','tr','tc','gridSpan','vMerge','hMerge','fldSimple','fldChar','instrText','bookmarkStart','bookmarkEnd','footnoteReference','endnoteReference','hyperlink','drawing','sectPr','numPr','br','tab']}
    return [(x.tag,tuple(sorted(x.attrib.items())),x.text or '') for x in root.iter() if x.tag in keep or (isinstance(x.tag,str) and x.tag.startswith(M))]
def originals():
    result={}
    path=ROOT/'data/paragraphs.jsonl'
    for l in path.open(encoding='utf-8'):
        p=json.loads(l)
        if p.get('part')=='word/document.xml' and p.get('para_id'):
            result[p['para_id']]=p
    return result
def document(raw,src):
    root=parse(raw); before=content_signature(root)
    body=root.find(W+'body')
    in_manuscript=False;in_terms=False;in_chapter25=False;ended=False
    promoted=[];demoted=[];aligned=[];tables=[]
    for p in body:
        if p.tag==W+'p':
            t=normalized(text(p));k=pid(p);st=style(p).lower()
            if t=='القبليات' or k=='72E7700E':in_manuscript=True
            if k=='421FE9E6':in_chapter25=True
            if k=='3E56F3E9':in_chapter25=False
            if in_manuscript and (st.startswith('toc') or t in ('الفهرس التفصيلي','الفهرس النهائي')):ended=True
            if ended or not t:continue
            original=src.get(k,{})
            original_heading=original.get('style')=='Heading3'
            newlogic=k.startswith('76E1')
            # Source anchors distinguish independent definitions from proof-local
            # labels. Repeated qabli captions inside arguments are not units.
            standalone_definitions={'5F023FB3','41B7EC74','5CEBAE15','6DBE7908','6618CB2D','12C891DC'}
            repeated_qabli={'003577AF','7F510B52','0A4C8F20'}
            if in_manuscript and (theorem_caption(p) or theorem_title(p)):
                if st.startswith('heading'):demoted.append((k,t))
                plain_label(p,False)
                pp=props(p,'pPr')
                prop(pp,'spacing',PORDER,before='0',after='80',line='280',lineRule='auto')
            elif k.startswith('76E5'):
                # Titles of independent numbered units remain genuine headings.
                plain_label(p,True)
            elif in_manuscript and k in repeated_qabli:
                if st.startswith('heading'):demoted.append((k,t))
                plain_label(p,False)
            elif in_manuscript and k in standalone_definitions:
                assert original_heading, (k,'expected original standalone definition')
                if st!='heading3':promoted.append((k,t))
                plain_label(p,True)
                # Remove the body-size and weight overrides left by demotion.
                # The actual Heading3 style supplies the title typography.
                for r in p.findall(W+'r'):
                    if not text(r).strip():continue
                    rp=r.find(W+'rPr')
                    if rp is not None:
                        for tag in ('rFonts','sz','szCs','b','bCs','color'):
                            for child in rp.findall(W+tag):rp.remove(child)
            # Recognize independent authored titles; protect front matter and TOC.
            elif in_manuscript and label(t):
                if st!='heading3':promoted.append((k,t))
                plain_label(p,True)
            elif in_manuscript and inline_objection(t):
                if st.startswith('heading'):demoted.append((k,t))
                plain_label(p,False)
                # Objections containing their response are prose, not captions;
                # do not chain a whole appendix into one unbreakable block.
                pp=props(p,'pPr')
                for tag in ('keepNext','keepLines'):
                    for child in pp.findall(W+tag):pp.remove(child)
            elif in_manuscript and inside(t) and (st.startswith('heading') or newlogic or k.startswith('76E3') or (len(t)<70 and ':' not in t and t in ('البرهان','المسلمات','التعريفات','ملحق التقابل المنطقي','ملحق الاعتراضات','التمهيدات المنطقية','ملحوظات قبل البرهان','المطلوب','المسلمة'))):
                # A standalone note explicitly authored as a source-level unit
                # is distinct from an inner note or proof label.
                standalone=original_heading and t in ('ملحوظة','تنبيه هام')
                if standalone:
                    plain_label(p,True)
                    if t=='تنبيه هام':regular_weight(p)
                    aligned.append((k,t))
                else:
                    if st.startswith('heading'):demoted.append((k,t))
                    plain_label(p,False)
            elif st=='heading3':
                align_original(p);aligned.append((k,t))
            # Center all ordinary book paragraphs, including the introduction,
            # preserving cover artwork, fields, TOC and equation content.
            if not ended and (in_manuscript or in_terms or original.get('chapter')=='intro' or k.startswith('76E')):
                pp=props(p,'pPr')
                prop(pp,'jc',PORDER,val='center')
                prop(pp,'ind',PORDER,left='0',right='0',firstLine='0')
        elif p.tag==W+'tbl':
            ids={pid(x) for x in p.iter(W+'p')}
            terms='3E01C129' in ids or '76E01000' in ids
            if terms:in_terms=True
            if ended or not (in_terms or in_manuscript):continue
            if any(x.startswith(('700C60','700C61')) for x in ids):continue
            if any(style(x).lower().startswith('toc') for x in p.iter(W+'p')):continue
            if max((len(r.findall(W+'tc')) for r in p.findall(W+'tr')),default=0)<2:continue
            fix_table(p,terms,borderless=in_chapter25);tables.append((next((pid(x) for x in p.iter(W+'p') if pid(x)),''),len(p.findall(W+'tr')),in_chapter25))
    assert content_signature(root)==before,'Content, fields, math or table structure changed'
    # Explicit verification of the reported problematic label and actual headings.
    if any(pid(p).startswith('76E1') for p in body):
        appendix=[p for p in body if p.tag==W+'p' and normalized(text(p))=='ملحق التقابل المنطقي']
        assert len(appendix)==1 and style(appendix[0])=='Normal'
        assert appendix[0].find(W+'pPr/'+W+'jc').get(W+'val')=='center'
        intro=[p for p in body if p.tag==W+'p' and pid(p).startswith('76E1') and normalized(text(p))=='تمهيد']
        assert len(intro)==1 and style(intro[0])=='Heading3'
    for p in body:
        if p.tag==W+'p' and style(p)=='Heading3' and normalized(text(p)):
            if p.find(W+'pPr/'+W+'jc') is not None:
                assert p.find(W+'pPr/'+W+'jc').get(W+'val')=='center' or not any(pid(p)==x[0] for x in promoted+aligned)
    byid={pid(p):p for p in body if p.tag==W+'p'}
    for k in ('003577AF','7F510B52','0A4C8F20'):
        if k in byid: assert style(byid[k])=='Normal',(k,'internal caption')
    for k in ('5F023FB3','41B7EC74','5CEBAE15','6DBE7908','6618CB2D','12C891DC'):
        if k in byid: assert style(byid[k])=='Heading3',(k,'standalone definition')
    for p in body:
        if p.tag==W+'p' and pid(p)=='5502E895':
            assert p.find(W+'pPr/'+W+'jc').get(W+'val')=='center'
        if p.tag==W+'p' and pid(p).startswith('76E5'):
            assert style(p)=='Heading3' and p.find(W+'pPr/'+W+'jc').get(W+'val')=='center'
        if p.tag==W+'p' and (pid(p).startswith(('76E2','76E4')) or any(pid(p)==x[0] for x in demoted) and theorem_caption(p)) and normalized(text(p)) and not style(p).lower().startswith('toc'):
            # Explicit weight overrides also prevent bold Arabic complex-script
            # typography inherited through a previous paragraph style.
            assert style(p)=='Normal',(pid(p),text(p),'proof-local theorem style')
            assert p.find(W+'pPr/'+W+'outlineLvl').get(W+'val')=='9'
            for r in p.findall(W+'r'):
                if not text(r).strip() or r.find(W+'fldChar') is not None or r.find(W+'footnoteReference') is not None:continue
                for tag in ('b','bCs'):
                    assert r.find(W+'rPr/'+W+tag).get(W+'val')=='0',(pid(p),tag)
    reported=[p for p in body if p.tag==W+'p' and normalized(text(p))=='صحة القياس وتمام جدول اشكاله']
    if any(pid(p).startswith('76E1') for p in body):
        assert len(reported)==1 and style(reported[0])=='Normal', 'Reported theorem title must be plain body text'
    for tbl in body.findall(W+'tbl'):
        ids={pid(x) for x in tbl.iter(W+'p')}
        if '3E01C129' not in ids and '76E01000' not in ids:continue
        for row in tbl.findall(W+'tr'):
            first=row.find(W+'tc')
            if first is None:continue
            for r in first.iter(W+'r'):
                if not text(r).strip():continue
                for tag in ('b','bCs'):
                    v=r.find(W+'rPr/'+W+tag)
                    assert v is not None and v.get(W+'val')=='1',(pid(r.getparent()),tag)
    report={'promoted':promoted,'demoted':demoted,'aligned':aligned,'tables':tables}
    return serial(root),report
def styles(raw):
    r=parse(raw)
    for s in r.findall(W+'style'):
        if s.get(W+'styleId')=='Heading3':
            pp=props(s,'pPr')
            prop(pp,'bidi',PORDER,val='1')
            prop(pp,'jc',PORDER,val='center')
            prop(pp,'ind',PORDER,left='0',right='0',firstLine='0')
    return serial(r)
def patch(path):
    path=Path(path)
    assert path.name!='r2.docx'
    src=originals()
    tmp=path.with_name(path.name+'.layout-tmp')
    try:
        with ZipFile(path) as a:
            doc,report=document(a.read(DOC),src)
            again,_=document(doc,src)
            assert again==doc,'Final layout pass must be idempotent'
            changes={DOC:doc}
            for k in ('word/styles.xml','word/stylesWithEffects.xml'):
                if k in a.namelist():changes[k]=styles(a.read(k))
            with ZipFile(tmp,'w') as b:
                b.comment=a.comment
                for info in a.infolist():b.writestr(copy(info),changes.get(info.filename,a.read(info.filename)))
            with ZipFile(tmp) as b:
                assert b.testzip() is None and a.namelist()==b.namelist()
                assert all(a.read(n)==b.read(n) for n in a.namelist() if n not in changes)
                assert content_signature(parse(a.read(DOC)))==content_signature(parse(b.read(DOC)))
        tmp.replace(path)
    finally:tmp.unlink(missing_ok=True)
    print('Book-wide layout: promoted independent headings',len(report['promoted']),'demoted internal labels',len(report['demoted']),'aligned original titles',len(report['aligned']),'plain technical tables',len(report['tables']))
    print('Content, paragraph IDs, equations, fields, notes, rows, cells, and unrelated ZIP parts preserved; idempotence passed.')
    print(json.dumps(report,ensure_ascii=False))
    return report
if __name__=='__main__':
    patch(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'edits/r2-reviewed.docx')
