#!/usr/bin/env python3
from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import copy
import re, json, hashlib, argparse

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
M='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
DOC='word/document.xml';STYLES='word/styles.xml';NUMBERING='word/numbering.xml';FN='word/footnotes.xml';EN='word/endnotes.xml'
INTRO_NUMBERED_HEADINGS={'23A8DD06','49C2658B','00E7AFC8','08324001'}
BODY_FONT='Lotus Light';TITLE_FONT='A Jannat LT';BODY_SIZE=28;NOTE_SIZE=30
FITCH_CAPS={'EthicsFitch','QabliFitch','MainFitchContinuous','WaslFitchContinuous','WaslFitchThroughTen','WaslFitchTenToTwenty','WaslFitchTwentyToThirtyFive','ChapterTwoHalfFitch','ChapterTwoHalfParallelFitch','ObligationFitch','ObligationParallelFitch','EarlyFitchContinuous','QabliExhaustiveDivision','QabliDivisionConnector','QabliDivisionBranchProof','PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof','ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof','EthicsRootExhaustiveDivision','EthicsRootDivisionConnector','EthicsRootDivisionBranches'}
NUM=re.compile(r'^\s*[0-9٠-٩]+(?:[.)،:\-]\s*|\s+)')
# Exact groups in the early-Fitch audit with no temporary multi-row scope.
REVIEWED_ROOT_ONLY_ROWS = frozenset({
    '3848C492', '61B80C01', '1E24DB58', '06FF7572',
    '61B80101', '61B80102', '61B80103', '61B80104', '61B80105',
    '7A25E8C0', '25FD8ABA', '0ABFC7EE', '7A65BE70',
    '033A001B', '755D3EB3', '5700F28B', '5A658FDE',
    '1D3B2888', '018EB59D', '5AD9F118', '7603143C', '6F2C4A63',
    '49F5241E', '5C777C19', '6EE0A5D1', '3B4641DB', '11593D03', '27865663',
    '1CCB29BC', '390CC29A', '3992555A', '3DE13B82', '04B4AD97',
    '2D4BCF92', '5066DCDE', '15341FC5', '0BB38A5B', '01CF8AF9',
    '23D6429E', '6DC67AB7', '725EBE15', '37AF125B', '23C81157',
    '4D4DF060', '420B6E70', '4B98972D',
    '42580145', '453599AB', '34551AA6', '3FEC30DD', '631B70F7',
    '2EC9960A', '398B4CF6', '7819CD02', '10DAB9DE', '3219421B',
    '0E09D217',
    '3767696F', '15449B9F', '37FC026B', '59F586AE', '3B3CA9D0',
    '214B59EB', '1CDC889C', '53719AF1', '4851FA53', '0BFD15C7',
    '07391BAF', '34E7B861', '389936BB',
}) | frozenset({
    # Direct, discharge and local inline rows of independent obligation 13.
    '7E130011', '7E130012', '7E130016', '7E130019', '7E13001A', '7E13001B', '7E13001C', '7E130020', '7E130021', '7E130022', '7E130025', '7E130026', '7E130027', '7E130028', '7E130029', '7E13002A', '7E13002B', '7E13002C', '7E13002D', '7E13002E', '7E130031', '7E130032', '7E130033', '7E130034', '7E130035', '7E130036', '7E130037', '7E130038', '7E130039'
})
ASSUME=re.compile(r'فرض الخلف|فرض اختبار|فرض موقت|فرض مؤقت|لنفرض|لنفترض|افترض|نفترض|يضاف .* فرض')
NOTE=re.compile(r'^(?:تمهيد|إشارة|اشارة|توضيح|ملحوظة|ملاحظة|تنبيه|تنبيهات|التنبيه|تنويه|المسلمات|البرهان|برهان|الاعتراضات والردود|ملحق|إثبات|اثبات|إثباتها|اثباتها)')

def q(p,t):
    x=p.find(W+t)
    if x is None:x=E.SubElement(p,W+t)
    return x
def setv(p,t,v):x=q(p,t);x.set(W+'val',str(v));return x
def text(p):return ''.join(x.text or '' for x in p.iter(W+'t')).strip()
def style(p):
    x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val') if x is not None else None
def in_math(x):return any(E.QName(a).localname in {'oMath','oMathPara'} for a in x.iterancestors())
def cap(tbl):
    x=tbl.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val') if x is not None else None
def in_fitch(p):
    for t in p.iterancestors(W+'tbl'):
        return cap(t) in FITCH_CAPS
    return False
def in_any_table(p):return next(p.iterancestors(W+'tbl'),None) is not None

def set_font(rpr,font,size,bold=None):
    rf=q(rpr,'rFonts')
    for k in ('ascii','hAnsi','cs','eastAsia'):rf.set(W+k,font)
    setv(rpr,'sz',size);setv(rpr,'szCs',size);setv(rpr,'rtl',1)
    if bold is not None:
        setv(rpr,'b',1 if bold else 0);setv(rpr,'bCs',1 if bold else 0)
    lang=q(rpr,'lang');lang.set(W+'val','ar-SA');lang.set(W+'bidi','ar-SA')

def para_base(p,before=0,after=0,line=280,first=0):
    pr=p.find(W+'pPr')
    if pr is None:pr=E.Element(W+'pPr');p.insert(0,pr)
    setv(pr,'bidi',1);setv(pr,'jc','center');setv(pr,'snapToGrid',0)
    ind=q(pr,'ind')
    # Preserve only the authored depth of the two Q0 child entries.
    child_toc = style(p) == 'TOC3' and ind.get(W+'right') == '780' and any(
        link.get(W+'anchor') in {'DTocQabli0Section1', 'DToc0010'}
        for link in p.findall(W+'hyperlink')
    )
    ind.set(W+'left','0');ind.set(W+'right','780' if child_toc else '0');ind.set(W+'firstLine',str(first));ind.attrib.pop(W+'hanging',None)
    sp=q(pr,'spacing');sp.set(W+'before',str(before));sp.set(W+'after',str(after));sp.set(W+'line',str(line));sp.set(W+'lineRule','auto')
    return pr

def clear_border(pr):
    x=pr.find(W+'pBdr')
    if x is not None:pr.remove(x)
def fitch_border(pr,opening=False):
    bd=pr.find(W+'pBdr')
    if bd is None:bd=E.SubElement(pr,W+'pBdr')
    for old in list(bd):bd.remove(old)
    right=E.SubElement(bd,W+'right');right.set(W+'val','single');right.set(W+'sz','5');right.set(W+'space','2');right.set(W+'color','555555')
    if opening:
        bottom=E.SubElement(bd,W+'bottom');bottom.set(W+'val','single');bottom.set(W+'sz','5');bottom.set(W+'space','1');bottom.set(W+'color','555555')

def title_role(p):
    sid=style(p);t=text(p)
    if sid=='Heading1':
        if t=='المقدمة':return ('intro_title',TITLE_FONT,32,True,180,90,300)
        return ('title',TITLE_FONT,36,True,340,170,320)
    if sid=='Heading2':return ('title',TITLE_FONT,35,True,260,130,305)
    if sid=='TOCHeading':return ('title',TITLE_FONT,36,True,260,180,310)
    if sid in {'TOC1','TOC2','TOC3'}:
        return ('toc',BODY_FONT,28,sid=='TOC1',0,35,275)
    if sid=='Heading3':
        if NOTE.match(t):return ('note',TITLE_FONT,30,True,90,30,270)
        if re.match(r'^(?:قبلي\s+|القضي[ةه]\s+|(?:الوصل|وصل)\s+|(?:التناقض|تناقض)\s+|(?:إلزام|الزام|الإلزام|الالزام)\s+|(?:المبرهنة|مبرهنة)\s+)',t):return ('unit',TITLE_FONT,32,True,150,45,285)
        return ('subhead',TITLE_FONT,34,True,150,65,290)
    return None

def current_large_body(p):
    for r in p.iter(W+'r'):
        rp=r.find(W+'rPr')
        if rp is not None:
            sz=rp.find(W+'sz')
            if sz is not None:
                try:
                    if int(sz.get(W+'val'))>BODY_SIZE:return True
                except:pass
    return False

def front_matter_bounds(paragraphs):
    # The Introduction and the prefatory material of Chapter Zero are prose,
    # even when their paragraphs carry digits. The first Qabli starts proof
    # territory; do not exempt any of its paragraphs.
    anchors = {'5502E895': 'المقدمة', '40BC3025': 'الباب صفر', '77A20001': 'قبلي ٠'}
    positions = {}
    for i, p in enumerate(paragraphs):
        key = p.get(W14+'paraId')
        if key in anchors:
            if key in positions or text(p) != anchors[key] or p.getparent().tag != W+'body':
                raise ValueError(f'Unexpected front-matter boundary: {key}')
            positions[key] = i
    if set(positions) != set(anchors):
        raise ValueError(f'Missing front-matter boundaries: {set(anchors) - set(positions)}')
    start, chapter_zero, first_qabli = (positions[key] for key in anchors)
    if not start < chapter_zero < first_qabli:
        raise ValueError('Front-matter boundaries are out of order')
    return start, first_qabli


def keep_front_definition_heading_together(pr):
    # After the shorter numbered note, this two-line heading can reach
    # a page foot. Keep both lines together without forcing a page break.
    rule = pr.find(W+'keepLines')
    if rule is None:
        rule = E.Element(W+'keepLines')
        i = 0
        while i < len(pr) and pr[i].tag in {W+'pStyle', W+'keepNext'}:
            i += 1
        pr.insert(i, rule)
    rule.set(W+'val', '1')


def normalize_doc(raw):
    root=E.fromstring(raw,E.XMLParser(remove_blank_text=False,huge_tree=True))
    intro=False;intro_leads=0;fitch_inline=0;fitch_table_paras=0;centered=0;body_paras=0;title_paras=0
    before=[(p.get(W14+'paraId'),text(p)) for p in root.iter(W+'p') if p.get(W14+'paraId')]
    math_before=[E.tostring(x) for x in root.iter(M+'oMath')]
    paragraphs = list(root.iter(W+'p'))
    front_start, first_qabli = front_matter_bounds(paragraphs)
    for i, p in enumerate(paragraphs):
        t=text(p);sid=style(p)
        pid=p.get(W14+'paraId') or ''
        # The editable inner title page has its own deliberately heterogeneous
        # typography (Qahiri / EB Garamond / Traditional Arabic / Amiri).
        # Never let whole-book body normalization overwrite it.
        if pid.startswith('700B5'):
            continue
        if sid=='Heading1' and t=='المقدمة':intro=True
        elif intro and sid=='Heading1' and t!='المقدمة':intro=False
        role=title_role(p);intro_note=False
        if intro and role is None and t:
            intro_note=bool(NOTE.match(t))
            if current_large_body(p):intro_leads+=1
        if role:
            kind,font,size,bold,before_sp,after_sp,line=role
            pr=para_base(p,before_sp,after_sp,line,0);clear_border(pr)
            if pid == '3CDC7503':
                assert front_start < i < first_qabli and sid == 'Heading3'
                keep_front_definition_heading_together(pr)
            # The running header already supplies the upper rule. Keep the
            # introduction title clear of a second, redundant body rule.
            title_paras+=1
            for r in p.iter(W+'r'):
                rp=r.find(W+'rPr')
                if rp is None:rp=E.Element(W+'rPr');r.insert(0,rp)
                if not in_math(rp):set_font(rp,font,size,bold)
            continue
        pr=para_base(p,70 if intro_note else 0,25 if intro_note else 0,280,0);clear_border(pr)
        font=TITLE_FONT if intro_note else BODY_FONT;size=NOTE_SIZE if intro_note else BODY_SIZE;bold=True if intro_note else None
        if t:body_paras+=1
        for r in p.iter(W+'r'):
            rp=r.find(W+'rPr')
            if rp is None:rp=E.Element(W+'rPr');r.insert(0,rp)
            if in_math(rp):continue
            rs=rp.find(W+'rStyle')
            if rs is not None and rs.get(W+'val')=='FootnoteReference':
                set_font(rp,BODY_FONT,20,False)
                setv(rp,'vertAlign','superscript')
            else:
                set_font(rp,font,size,bold)
        if p.get(W14+'paraId') in REVIEWED_ROOT_ONLY_ROWS and not in_any_table(p):
            assert NUM.match(t), (p.get(W14+'paraId'), t)
            clear_border(pr)
        elif in_fitch(p) and t:
            fitch_table_paras+=1
        elif not (front_start <= i < first_qabli) and t and NUM.match(t) and sid not in {'TOC1','TOC2','TOC3','Heading1','Heading2','Heading3','TOCHeading'} and not in_any_table(p):
            # Every numbered proof row outside an existing Fitch carrier gets
            # the same visible right rail so no proof block silently loses its
            # Fitch treatment after the global typography pass.
            fitch_border(pr,bool(ASSUME.search(t)));fitch_inline+=1
        centered+=1
    normalize_native_reference_runs(root)
    after=[(p.get(W14+'paraId'),text(p)) for p in root.iter(W+'p') if p.get(W14+'paraId')]
    assert before==after
    assert [E.tostring(x) for x in root.iter(M+'oMath')]==math_before
    report={'centered_paragraphs':centered,'body_paragraphs':body_paras,'title_paragraphs':title_paras,'intro_old_large_overrides_removed':intro_leads,'fitch_table_text_paragraphs_normalized':fitch_table_paras,'inline_fitch_rows_visible':fitch_inline}
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),report

def intro_numbering_level(document, numbering):
    # These four authored introductory headings are the only users of
    # numbered list 1. Guard the scope before changing its abstract level.
    paragraphs=list(document.iter(W+'p'))
    start,_=front_matter_bounds(paragraphs)
    chapter_zero=next(i for i,p in enumerate(paragraphs) if p.get(W14+'paraId')=='40BC3025')
    users=[]
    for i,p in enumerate(paragraphs):
        num=p.find(W+'pPr/'+W+'numPr/'+W+'numId')
        if num is not None and num.get(W+'val')=='1':
            assert start<i<chapter_zero and style(p)=='ListParagraph'
            assert p.find(W+'pPr/'+W+'numPr/'+W+'ilvl').get(W+'val')=='0'
            users.append(p.get(W14+'paraId'))
    assert len(users)==4 and set(users)==INTRO_NUMBERED_HEADINGS,users
    [num]=[n for n in numbering.findall(W+'num') if n.get(W+'numId')=='1']
    aid=num.find(W+'abstractNumId').get(W+'val')
    assert aid=='1'
    assert [n.get(W+'numId') for n in numbering.findall(W+'num')
            if n.find(W+'abstractNumId').get(W+'val')==aid]==['1']
    assert num.find(W+'lvlOverride') is None
    [abstract]=[n for n in numbering.findall(W+'abstractNum') if n.get(W+'abstractNumId')==aid]
    [level]=[n for n in abstract.findall(W+'lvl') if n.get(W+'ilvl')=='0']
    assert level.find(W+'lvlText').get(W+'val')=='%1-'
    assert level.find(W+'numFmt').get(W+'val')=='decimal'
    assert level.find(W+'start').get(W+'val')=='1'
    return level


def normalize_intro_numbering(raw, document):
    numbering=E.fromstring(raw,E.XMLParser(remove_blank_text=False,huge_tree=True))
    level=intro_numbering_level(document,numbering)
    suffix=level.find(W+'suff')
    if suffix is None:
        suffix=E.Element(W+'suff')
        level.insert(level.index(level.find(W+'lvlText')),suffix)
    else:
        assert suffix.get(W+'val') in {'tab','space'}
    suffix.set(W+'val','space')
    return E.tostring(numbering,encoding='UTF-8',xml_declaration=True,standalone=True)


def normalize_notes(raw,size=24):
    root=E.fromstring(raw,E.XMLParser(remove_blank_text=False,huge_tree=True));n=0
    for p in root.iter(W+'p'):
        para_base(p,0,0,240,0)
        for r in p.iter(W+'r'):
            rp=r.find(W+'rPr')
            if rp is None:rp=E.Element(W+'rPr');r.insert(0,rp)
            if not in_math(rp):set_font(rp,BODY_FONT,size,None)
        if text(p):n+=1
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),n

def normalize_native_reference_runs(root):
    from normalize_footnote_layout import note_run, props, prop, RORDER
    for marker in root.iter(W+'footnoteReference'):
        run=marker.getparent()
        assert run.tag==W+'r' and not in_math(run)
        assert [x for x in run if x.tag!=W+'rPr']==[marker]
        rp=props(run,'rPr')
        prop(rp,'rStyle',RORDER,val='FootnoteReference')
        note_run(rp,mark=True)

def normalize_native_footnotes(raw):
    from normalize_footnote_layout import normalize_notes as align, note_sig, prop, props, RORDER
    root=E.fromstring(raw,E.XMLParser(remove_blank_text=False,huge_tree=True))
    before=note_sig(root)
    count=align(root)
    for marker in root.iter(W+'footnoteRef'):
        rp=props(marker.getparent(),'rPr')
        prop(rp,'rStyle',RORDER,val='FootnoteReference')
    assert note_sig(root)==before
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),count

def native_footnote_bindings(document, notes):
    """Compare bindings in body order by the exact note payload, not numeric IDs."""
    from normalize_footnote_layout import note_sig
    refs=[x.get(W+'id') for x in document.iter(W+'footnoteReference')]
    entries={}
    for n,sig in zip(notes.findall(W+'footnote'),note_sig(notes),strict=True):
        entries[sig[0]]=(tuple(p.get(W14+'paraId') for p in n.iter(W+'p')),sig[1:])
    positive={k for k in entries if int(k)>0}
    assert len(entries)==len(notes.findall(W+'footnote'))
    assert len(refs)==len(set(refs)) and set(refs)==positive
    return [entries[k] for k in refs]

def native_footnote_reading_order(document, notes):
    """Keep explicit OOXML links and physical note order consistent for Word/Writer."""
    before=native_footnote_bindings(document,notes)
    byid={n.get(W+'id'):n for n in notes.findall(W+'footnote')}
    refs=list(document.iter(W+'footnoteReference'))
    paired=[(r,byid[r.get(W+'id')]) for r in refs]
    changes=0
    for i,(ref,note) in enumerate(paired,1):
        new=str(i)
        changes+=int(ref.get(W+'id')!=new)
        ref.set(W+'id',new);note.set(W+'id',new)
        notes.remove(note);notes.append(note)
    assert native_footnote_bindings(document,notes)==before
    return changes

def normalize_styles(raw):
    root=E.fromstring(raw,E.XMLParser(remove_blank_text=False,huge_tree=True))
    specs={'Normal':(BODY_FONT,BODY_SIZE,False),'BodyText':(BODY_FONT,BODY_SIZE,False),'ListParagraph':(BODY_FONT,BODY_SIZE,False),'Heading1':(TITLE_FONT,36,True),'Heading2':(TITLE_FONT,35,True),'Heading3':(TITLE_FONT,34,True),'TOCHeading':(TITLE_FONT,36,True),'TOC1':(BODY_FONT,28,True),'TOC2':(BODY_FONT,28,False),'TOC3':(BODY_FONT,28,False)}
    for st in root.findall(W+'style'):
        sid=st.get(W+'styleId')
        if sid not in specs:continue
        font,size,bold=specs[sid];ppr=q(st,'pPr');setv(ppr,'bidi',1);setv(ppr,'jc','center');ind=q(ppr,'ind');ind.set(W+'left','0');ind.set(W+'right','0');ind.set(W+'firstLine','0');sp=q(ppr,'spacing');sp.set(W+'line','280');sp.set(W+'lineRule','auto');set_font(q(st,'rPr'),font,size,bold)
    from normalize_footnote_layout import note_para, note_run
    styles={st.get(W+'styleId'):st for st in root.findall(W+'style')}
    note_para(q(styles['FootnoteText'],'pPr'),False,style=True)
    note_run(q(styles['FootnoteText'],'rPr'))
    note_run(q(styles['FootnoteReference'],'rPr'),mark=True)
    dd=q(root,'docDefaults');rpd=q(dd,'rPrDefault');set_font(q(rpd,'rPr'),BODY_FONT,BODY_SIZE,False);ppd=q(dd,'pPrDefault');ppr=q(ppd,'pPr');setv(ppr,'bidi',1);setv(ppr,'jc','center');ind=q(ppr,'ind');ind.set(W+'left','0');ind.set(W+'right','0');ind.set(W+'firstLine','0')
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('input',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    with ZipFile(a.input) as z:
        doc,rep=normalize_doc(z.read(DOC));changes={DOC:doc,STYLES:normalize_styles(z.read(STYLES))};note_counts={}
        document=E.fromstring(doc,E.XMLParser(remove_blank_text=False,huge_tree=True))
        changes[NUMBERING]=normalize_intro_numbering(z.read(NUMBERING),document)
        rep['intro_numbered_headings_space_suffix']=len(INTRO_NUMBERED_HEADINGS)
        if FN in z.namelist():
            fn,note_counts[FN]=normalize_native_footnotes(z.read(FN))
            parser=lambda b:E.fromstring(b,E.XMLParser(remove_blank_text=False,huge_tree=True))
            body,foot=parser(doc),parser(fn)
            rep['footnote_ids_aligned_to_reading_order']=native_footnote_reading_order(body,foot)
            for part,root in ((DOC,body),(FN,foot)):
                changes[part]=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
        if EN in z.namelist():changes[EN],note_counts[EN]=normalize_notes(z.read(EN))
        with ZipFile(a.output,'w') as o:
            o.comment=z.comment
            for info in z.infolist():o.writestr(copy(info),changes.get(info.filename,z.read(info.filename)))
    with ZipFile(a.output) as z:assert z.testzip() is None
    rep.update(status='normalized',body_font=BODY_FONT,body_size_pt=14,title_font=TITLE_FONT,all_main_document_alignment='center',footnotes_rtl_start=note_counts.get(FN,0),endnotes_centered=note_counts.get(EN,0),sha256=hashlib.sha256(a.output.read_bytes()).hexdigest())
    a.report.write_text(json.dumps(rep,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(rep,ensure_ascii=False))
if __name__=='__main__':main()
