#!/usr/bin/env python3
"""Apply a classic Arabic book layout inspired by the supplied reference pages.

The pass is typography/layout only. Existing paragraph text, paragraph IDs,
math, bookmarks, hyperlinks, fields and proof/Fitch content are preserved.
A decorative editable Word table is inserted at the start of the paradox
chapter inside a tagged SDT; extract_corpus deliberately ignores that tag so
stable document locators remain unchanged.
"""
from __future__ import annotations
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from lxml import etree as E
import argparse,hashlib,json,re

W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
R="{http://schemas.openxmlformats.org/officeDocument/2006/relationships}"
REL_TYPE_BASE="http://schemas.openxmlformats.org/officeDocument/2006/relationships/"
PR="{http://schemas.openxmlformats.org/package/2006/relationships}"
CT="{http://schemas.openxmlformats.org/package/2006/content-types}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
M="{http://schemas.openxmlformats.org/officeDocument/2006/math}"
DOC="word/document.xml"; STYLES="word/styles.xml"; SETTINGS="word/settings.xml"
RELS="word/_rels/document.xml.rels"; TYPES="[Content_Types].xml"
ODD="word/headerClassicOdd.xml"; EVEN="word/headerClassicEven.xml"
ODD_RID="rIdClassicHeaderOdd"; EVEN_RID="rIdClassicHeaderEven"
MARK="ClassicArabicBookLayoutV1"; DIAGRAM_TAG="ClassicParadoxDiagram"; HEADING3_TAG="ClassicHeading3Rule"
BODY_FONT="Lotus Light"
TITLE_FONT="A Jannat LT"
FONT=BODY_FONT
BODY_SIZE=28
TABLE_SIZE=26
FOOTNOTE_SIZE=24
H1_SIZE=36
H2_SIZE=35
H3_SIZE=34
TOC_H_SIZE=36
PAGE_W=10080  # 7 in
PAGE_H=15120  # 10.5 in, exact 2:3 ratio
MARGIN_LR=720; MARGIN_TOP=760; MARGIN_BOTTOM=720
CONTENT_W=PAGE_W-2*MARGIN_LR
DIAGRAM_AFTER_PID="421FE9E6"

def q(parent,tag):
    x=parent.find(W+tag)
    if x is None:
        x=E.SubElement(parent,W+tag)
    return x

def setv(parent,tag,val):
    x=q(parent,tag);x.set(W+"val",str(val));return x

def text_of(p):
    return "".join(t.text or "" for t in p.iter(W+"t"))

def style_id(p):
    x=p.find(W+"pPr/"+W+"pStyle");return x.get(W+"val") if x is not None else None

def set_rfont(rpr,size=None,bold=None,font=None):
    font=font or BODY_FONT
    rf=q(rpr,"rFonts")
    for k in ("ascii","hAnsi","cs","eastAsia"):rf.set(W+k,font)
    if size is not None:
        setv(rpr,"sz",size);setv(rpr,"szCs",size)
    if bold is not None:
        setv(rpr,"b",1 if bold else 0);setv(rpr,"bCs",1 if bold else 0)
    setv(rpr,"rtl",1)
    lang=q(rpr,"lang");lang.set(W+"bidi","ar-SA");lang.set(W+"val","ar-SA")

def para_base(p,justify="both",first=320,line=290,before=0,after=55):
    ppr=p.find(W+"pPr")
    if ppr is None:ppr=E.Element(W+"pPr");p.insert(0,ppr)
    setv(ppr,"bidi",1);setv(ppr,"snapToGrid",0)
    setv(ppr,"jc",justify)
    sp=q(ppr,"spacing")
    for k,v in (("before",before),("after",after),("line",line),("lineRule","auto")):sp.set(W+k,str(v))
    ind=q(ppr,"ind");ind.set(W+"left","0");ind.set(W+"right","0");ind.set(W+"firstLine",str(first))
    return ppr

def style_definition(root,sid,size,bold,justify,first,line,before,after,page_break=False,right_indent=0,font=None):
    st=next((x for x in root.findall(W+"style") if x.get(W+"styleId")==sid),None)
    if st is None:return
    ppr=q(st,"pPr");setv(ppr,"bidi",1);setv(ppr,"jc",justify);setv(ppr,"snapToGrid",0)
    sp=q(ppr,"spacing")
    for k,v in (("before",before),("after",after),("line",line),("lineRule","auto")):sp.set(W+k,str(v))
    ind=q(ppr,"ind");ind.set(W+"left","0");ind.set(W+"right",str(right_indent));ind.set(W+"firstLine",str(first))
    if page_break:setv(ppr,"pageBreakBefore",1)
    rpr=q(st,"rPr");set_rfont(rpr,size,bold,font)
    return st

def patch_styles(raw):
    root=E.fromstring(raw)
    defaults=q(root,"docDefaults");rpd=q(defaults,"rPrDefault");rpr=q(rpd,"rPr");set_rfont(rpr,BODY_SIZE,False)
    ppd=q(defaults,"pPrDefault");ppr=q(ppd,"pPr");setv(ppr,"bidi",1);setv(ppr,"jc","both")
    sp=q(ppr,"spacing");sp.set(W+"line","290");sp.set(W+"lineRule","auto");sp.set(W+"after","55")
    style_definition(root,"Normal",BODY_SIZE,False,"both",320,290,0,55,font=BODY_FONT)
    style_definition(root,"BodyText",BODY_SIZE,False,"both",320,290,0,55,font=BODY_FONT)
    style_definition(root,"ListParagraph",BODY_SIZE,False,"both",200,290,0,45,font=BODY_FONT)
    style_definition(root,"Heading1",H1_SIZE,True,"center",0,330,380,190,True,font=TITLE_FONT)
    style_definition(root,"Heading2",H2_SIZE,True,"center",0,315,290,150,font=TITLE_FONT)
    style_definition(root,"Heading3",H3_SIZE,True,"center",0,300,210,95,font=TITLE_FONT)
    style_definition(root,"TOCHeading",TOC_H_SIZE,True,"center",0,320,320,220,True,font=TITLE_FONT)
    style_definition(root,"TOC1",30,True,"right",0,285,30,55,False,0,font=BODY_FONT)
    style_definition(root,"TOC2",28,False,"right",0,280,15,45,False,240,font=BODY_FONT)
    style_definition(root,"TOC3",23,False,"right",0,275,8,38,False,480,font=BODY_FONT)
    style_definition(root,"FootnoteText",FOOTNOTE_SIZE,False,"both",0,245,0,30,font=BODY_FONT)
    return E.tostring(root,encoding="UTF-8",xml_declaration=True,standalone=True)

def tabbed_toc_ppr(p,level):
    ppr=para_base(p,"right",0,280,15 if level>1 else 30,45 if level>1 else 55)
    ind=q(ppr,"ind");ind.set(W+"right",str({1:0,2:240,3:480}.get(level,0)));ind.set(W+"left","0")
    tabs=ppr.find(W+"tabs")
    if tabs is not None:ppr.remove(tabs)
    tabs=E.SubElement(ppr,W+"tabs")
    tab=E.SubElement(tabs,W+"tab");tab.set(W+"val","right");tab.set(W+"leader","dot");tab.set(W+"pos",str(CONTENT_W-180))
    return ppr

def side_rule_cell(width):
    tc=E.Element(W+"tc");tcp=E.SubElement(tc,W+"tcPr")
    cw=E.SubElement(tcp,W+"tcW");cw.set(W+"w",str(width));cw.set(W+"type","dxa")
    va=E.SubElement(tcp,W+"vAlign");va.set(W+"val","center")
    mar=E.SubElement(tcp,W+"tcMar")
    for k in ("top","bottom","left","right"):
        x=E.SubElement(mar,W+k);x.set(W+"w","0");x.set(W+"type","dxa")
    p=E.SubElement(tc,W+"p");pp=E.SubElement(p,W+"pPr")
    setv(pp,"bidi",1);setv(pp,"jc","center")
    sp=E.SubElement(pp,W+"spacing");sp.set(W+"before","0");sp.set(W+"after","0");sp.set(W+"line","180");sp.set(W+"lineRule","exact")
    b=E.SubElement(pp,W+"pBdr");bot=E.SubElement(b,W+"bottom")
    bot.set(W+"val","single");bot.set(W+"sz","5");bot.set(W+"space","1");bot.set(W+"color","000000")
    r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,4,False,font=BODY_FONT)
    t=E.SubElement(r,W+"t");t.text=" "
    return tc

def heading3_ornament(p):
    # Native editable Word construction: ruled side cells and the original
    # Heading3 paragraph in the center cell. The original paragraph node,
    # paraId, bookmarks, fields and text are preserved exactly.
    sdt=E.Element(W+"sdt")
    pr=E.SubElement(sdt,W+"sdtPr");tag=E.SubElement(pr,W+"tag");tag.set(W+"val",HEADING3_TAG)
    alias=E.SubElement(pr,W+"alias");alias.set(W+"val","Heading3 ruled title")
    content=E.SubElement(sdt,W+"sdtContent")
    tbl=E.SubElement(content,W+"tbl");tp=E.SubElement(tbl,W+"tblPr")
    tw=E.SubElement(tp,W+"tblW");tw.set(W+"w",str(CONTENT_W));tw.set(W+"type","dxa")
    jc=E.SubElement(tp,W+"jc");jc.set(W+"val","center")
    layout=E.SubElement(tp,W+"tblLayout");layout.set(W+"type","fixed")
    table_borders_nil(tp)
    side=round(CONTENT_W*0.30);center=CONTENT_W-2*side
    grid=E.SubElement(tbl,W+"tblGrid")
    for width in (side,center,side):
        g=E.SubElement(grid,W+"gridCol");g.set(W+"w",str(width))
    tr=E.SubElement(tbl,W+"tr");trp=E.SubElement(tr,W+"trPr")
    ht=E.SubElement(trp,W+"trHeight");ht.set(W+"val","430");ht.set(W+"hRule","atLeast")
    tr.append(side_rule_cell(side))
    tc=E.SubElement(tr,W+"tc");tcp=E.SubElement(tc,W+"tcPr")
    cw=E.SubElement(tcp,W+"tcW");cw.set(W+"w",str(center));cw.set(W+"type","dxa")
    va=E.SubElement(tcp,W+"vAlign");va.set(W+"val","center")
    mar=E.SubElement(tcp,W+"tcMar")
    for k,val in (("top",0),("bottom",0),("left",110),("right",110)):
        x=E.SubElement(mar,W+k);x.set(W+"w",str(val));x.set(W+"type","dxa")
    tc.append(p)
    tr.append(side_rule_cell(side))
    return sdt

def table_borders_nil(tblpr):
    b=q(tblpr,"tblBorders")
    for k in ("top","left","bottom","right","insideH","insideV"):
        x=q(b,k);x.set(W+"val","nil")

def node_para(lines,number=None):
    p=E.Element(W+"p")
    ppr=E.SubElement(p,W+"pPr");setv(ppr,"bidi",1);setv(ppr,"jc","center");setv(ppr,"keepLines",1)
    sp=E.SubElement(ppr,W+"spacing");sp.set(W+"before","0");sp.set(W+"after","0");sp.set(W+"line","300");sp.set(W+"lineRule","auto")
    if number is not None:
        r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,35,True,font=TITLE_FONT)
        t=E.SubElement(r,W+"t");t.text=number
        br=E.SubElement(r,W+"br")
    for i,line in enumerate(lines):
        r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,25,True if i==0 else False,font=TITLE_FONT if i==0 else BODY_FONT)
        t=E.SubElement(r,W+"t");t.text=line
        if i<len(lines)-1:E.SubElement(r,W+"br")
    return p

def empty_para():
    p=E.Element(W+"p");ppr=E.SubElement(p,W+"pPr");setv(ppr,"bidi",1);setv(ppr,"jc","center")
    sp=E.SubElement(ppr,W+"spacing");sp.set(W+"line","180");sp.set(W+"lineRule","exact")
    return p

def diagram_sdt():
    sdt=E.Element(W+"sdt")
    pr=E.SubElement(sdt,W+"sdtPr");tag=E.SubElement(pr,W+"tag");tag.set(W+"val",DIAGRAM_TAG)
    alias=E.SubElement(pr,W+"alias");alias.set(W+"val","خارطة التناقضات")
    content=E.SubElement(sdt,W+"sdtContent")
    tbl=E.SubElement(content,W+"tbl");tp=E.SubElement(tbl,W+"tblPr")
    tw=E.SubElement(tp,W+"tblW");tw.set(W+"w",str(CONTENT_W));tw.set(W+"type","dxa")
    jc=E.SubElement(tp,W+"jc");jc.set(W+"val","center");table_borders_nil(tp)
    layout=E.SubElement(tp,W+"tblLayout");layout.set(W+"type","fixed")
    grid=E.SubElement(tbl,W+"tblGrid")
    widths=[CONTENT_W//3,CONTENT_W//3,CONTENT_W-2*(CONTENT_W//3)]
    for w in widths:g=E.SubElement(grid,W+"gridCol");g.set(W+"w",str(w))
    cells={
      (0,1):("٠",["اصاله الماهيه والوجود","مع فرض العله"]),
      (1,0):("١",["حال المعلول","عند فعل العله"]),
      (1,2):("٢",["معيه المعلول","والبعديه الاعتماديه"]),
      (2,0):("٣",["الكثره من واحد","مع بساطه المبدا"]),
      (2,2):("٤",["الحدوث","مع تمام العله"]),
      (3,1):("٥",["نفي العليه التامه","من فرض العليه التامه"]),
    }
    heights=[1500,1900,1900,1500]
    for rix in range(4):
        tr=E.SubElement(tbl,W+"tr");trp=E.SubElement(tr,W+"trPr")
        ht=E.SubElement(trp,W+"trHeight");ht.set(W+"val",str(heights[rix]));ht.set(W+"hRule","atLeast")
        for cix,w in enumerate(widths):
            tc=E.SubElement(tr,W+"tc");tcp=E.SubElement(tc,W+"tcPr")
            cw=E.SubElement(tcp,W+"tcW");cw.set(W+"w",str(w));cw.set(W+"type","dxa")
            va=E.SubElement(tcp,W+"vAlign");va.set(W+"val","center")
            tb=E.SubElement(tcp,W+"tcBorders")
            for k in ("top","left","bottom","right"):x=E.SubElement(tb,W+k);x.set(W+"val","nil")
            if (rix,cix) in cells:
                n,lines=cells[(rix,cix)];tc.append(node_para(lines,n))
            else:tc.append(empty_para())
    # A small centered caption keeps the object semantically local but not in the TOC.
    cp=E.SubElement(content,W+"p");cpp=E.SubElement(cp,W+"pPr");setv(cpp,"bidi",1);setv(cpp,"jc","center")
    sp=E.SubElement(cpp,W+"spacing");sp.set(W+"before","120");sp.set(W+"after","160")
    rr=E.SubElement(cp,W+"r");rp=E.SubElement(rr,W+"rPr");set_rfont(rp,22,False)
    tt=E.SubElement(rr,W+"t");tt.text="خارطه تمهيديه لمواضع التناقض الست"
    return sdt

def scale_table(tbl,maxw):
    grid=tbl.find(W+"tblGrid")
    if grid is None:return
    cols=grid.findall(W+"gridCol")
    vals=[]
    for c in cols:
        try:vals.append(int(c.get(W+"w")))
        except:vals.append(0)
    total=sum(vals)
    if total<=0 or total<=maxw:return
    ratio=maxw/total
    new=[max(80,round(v*ratio)) for v in vals]
    delta=maxw-sum(new);new[-1]+=delta
    for c,v in zip(cols,new):c.set(W+"w",str(v))
    tp=q(tbl,"tblPr");tw=q(tp,"tblW");tw.set(W+"w",str(maxw));tw.set(W+"type","dxa")
    for tc in tbl.iter(W+"tc"):
        tcw=tc.find(W+"tcPr/"+W+"tcW")
        if tcw is not None and tcw.get(W+"type")=="dxa":
            try:tcw.set(W+"w",str(max(80,round(int(tcw.get(W+"w"))*ratio))))
            except:pass

def header_xml(odd=True):
    root=E.Element(W+"hdr",nsmap={"w":W[1:-1]})
    tbl=E.SubElement(root,W+"tbl");tp=E.SubElement(tbl,W+"tblPr")
    tw=E.SubElement(tp,W+"tblW");tw.set(W+"w",str(CONTENT_W));tw.set(W+"type","dxa")
    layout=E.SubElement(tp,W+"tblLayout");layout.set(W+"type","fixed")
    borders=E.SubElement(tp,W+"tblBorders")
    for k in ("top","left","bottom","right","insideH","insideV"):
        x=E.SubElement(borders,W+k);x.set(W+"val","nil")
    grid=E.SubElement(tbl,W+"tblGrid")
    widths=[620,CONTENT_W-620] if odd else [CONTENT_W-620,620]
    for v in widths:g=E.SubElement(grid,W+"gridCol");g.set(W+"w",str(v))
    tr=E.SubElement(tbl,W+"tr")
    for i,v in enumerate(widths):
        tc=E.SubElement(tr,W+"tc");tcp=E.SubElement(tc,W+"tcPr")
        cw=E.SubElement(tcp,W+"tcW");cw.set(W+"w",str(v));cw.set(W+"type","dxa")
        tb=E.SubElement(tcp,W+"tcBorders")
        for k in ("top","left","right"):
            x=E.SubElement(tb,W+k);x.set(W+"val","nil")
        is_num=(odd and i==0) or ((not odd) and i==1)
        bot=E.SubElement(tb,W+"bottom")
        if is_num:bot.set(W+"val","nil")
        else:
            bot.set(W+"val","single");bot.set(W+"sz","6");bot.set(W+"space","0");bot.set(W+"color","000000")
        p=E.SubElement(tc,W+"p");pp=E.SubElement(p,W+"pPr");setv(pp,"bidi",0)
        setv(pp,"jc","center" if is_num else ("right" if odd else "left"))
        sp=E.SubElement(pp,W+"spacing");sp.set(W+"before","0");sp.set(W+"after","0");sp.set(W+"line","220");sp.set(W+"lineRule","exact")
        if is_num:
            # Complex PAGE field updates reliably in Word and LibreOffice.
            r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,24,True,font=BODY_FONT);setv(rp,"rtl",0)
            lang=q(rp,"lang");lang.set(W+"val","en-US");lang.set(W+"bidi","en-US")
            fc=E.SubElement(r,W+"fldChar");fc.set(W+"fldCharType","begin");fc.set(W+"dirty","true")
            r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,24,True,font=BODY_FONT);setv(rp,"rtl",0)
            instr=E.SubElement(r,W+"instrText");instr.set("{http://www.w3.org/XML/1998/namespace}space","preserve");instr.text=" PAGE \\* Arabic "
            r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,24,True,font=BODY_FONT);setv(rp,"rtl",0)
            sep=E.SubElement(r,W+"fldChar");sep.set(W+"fldCharType","separate")
            r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,24,True,font=BODY_FONT);setv(rp,"rtl",0)
            t=E.SubElement(r,W+"t");t.text="1"
            r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,24,True,font=BODY_FONT);setv(rp,"rtl",0)
            end=E.SubElement(r,W+"fldChar");end.set(W+"fldCharType","end")
        else:
            r=E.SubElement(p,W+"r");rp=E.SubElement(r,W+"rPr");set_rfont(rp,4,False,font=BODY_FONT);setv(rp,"rtl",0)
            t=E.SubElement(r,W+"t");t.text=" "
    return E.tostring(root,encoding="UTF-8",xml_declaration=True,standalone=True)

def blank_footer_rel(root):
    for rel in root:
        if rel.get("Type","").endswith("/footer") and rel.get("Target")=="footer20.xml":
            return rel.get("Id")
    return None

def patch_document(raw):
    root=E.fromstring(raw);body=root.find(W+"body")
    original=[(p.get(W14+"paraId"),text_of(p)) for p in root.iter(W+"p") if p.get(W14+"paraId")]
    original_math=[E.tostring(x) for x in root.iter(M+"oMath")]
    # page geometry
    sections=list(root.iter(W+"sectPr"))
    assert len(sections)>=3,len(sections)
    for i,s in enumerate(sections):
        pg=q(s,"pgSz");pg.set(W+"w",str(PAGE_W));pg.set(W+"h",str(PAGE_H));pg.attrib.pop(W+"orient",None)
        mar=q(s,"pgMar")
        if i==0:
            vals={"top":0,"bottom":0,"left":0,"right":0,"header":0,"footer":0,"gutter":0}
        else:
            vals={"top":MARGIN_TOP,"bottom":MARGIN_BOTTOM,"left":MARGIN_LR,"right":MARGIN_LR,"header":320,"footer":320,"gutter":0}
        for k,v in vals.items():mar.set(W+k,str(v))
    # body paragraph typography; tables keep authored alignment such as Fitch rails.
    for p in root.iter(W+"p"):
        sid=style_id(p)
        in_table=next(p.iterancestors(W+"tbl"),None) is not None
        in_textbox=next(p.iterancestors(W+"txbxContent"),None) is not None
        if not in_table and not in_textbox and sid not in {"Heading1","Heading2","Heading3","TOCHeading","TOC1","TOC2","TOC3"}:
            if p.get(W14+"paraId") and not (p.get(W14+"paraId") or "").startswith(("700C60","700C61")):
                para_base(p,"both",320,290,0,55)
        chosen_font=TITLE_FONT if sid in {"Heading1","Heading2","Heading3","TOCHeading"} else BODY_FONT
        chosen_bold=True if sid in {"Heading1","Heading2","Heading3","TOCHeading"} else None
        chosen_size={"Heading1":H1_SIZE,"Heading2":H2_SIZE,"Heading3":H3_SIZE,"TOCHeading":TOC_H_SIZE}.get(sid)
        for rp in p.iter(W+"rPr"):
            if next(rp.iterancestors(M+"oMath"),None) is None:
                set_rfont(rp,chosen_size,chosen_bold,font=chosen_font)
    # Detailed and preliminary TOCs.
    for p in root.iter(W+"p"):
        sid=style_id(p)
        if sid in {"TOC1","TOC2","TOC3"}:
            tabbed_toc_ppr(p,int(sid[-1]))
            for rp in p.iter(W+"rPr"):
                if next(rp.iterancestors(M+"oMath"),None) is None:
                    set_rfont(rp,{1:30,2:28,3:27}[int(sid[-1])],sid=="TOC1",font=BODY_FONT)
        elif sid=="TOCHeading":
            para_base(p,"center",0,380,420,360)
            for rp in p.iter(W+"rPr"):
                if next(rp.iterancestors(M+"oMath"),None) is None:
                    set_rfont(rp,TOC_H_SIZE,True,font=TITLE_FONT)
        elif (p.get(W14+"paraId") or "").startswith(("700C60","700C61")):
            # front linked index: keep two-column field semantics but match classic typography
            para_base(p,"right",0,305,0,55)
            for rp in p.iter(W+"rPr"):
                if next(rp.iterancestors(M+"oMath"),None) is None:
                    set_rfont(rp,BODY_SIZE,False,font=BODY_FONT)
    # Recreate the reference Heading3 treatment with native Word rules.
    heading3_candidates=[p for p in list(body) if p.tag==W+"p" and style_id(p)=="Heading3"]
    for p in heading3_candidates:
        idx=body.index(p)
        body.remove(p)
        body.insert(idx,heading3_ornament(p))
    # Scale authored tables to the narrower classical page while retaining their geometry.
    for tbl in root.iter(W+"tbl"):scale_table(tbl,CONTENT_W)
    # Decorative paradox map, editable as a native borderless Word table.
    already=next((s for s in body.findall(W+"sdt") if (s.find(W+"sdtPr/"+W+"tag") is not None and s.find(W+"sdtPr/"+W+"tag").get(W+"val")==DIAGRAM_TAG)),None)
    if already is None:
        target=next(p for p in body.findall(W+"p") if p.get(W14+"paraId")==DIAGRAM_AFTER_PID)
        body.insert(body.index(target)+1,diagram_sdt())
    # Existing text and equations remain exactly unchanged.
    after=[(p.get(W14+"paraId"),text_of(p)) for p in root.iter(W+"p") if p.get(W14+"paraId")]
    assert after==original,(len(original),len(after))
    assert [E.tostring(x) for x in root.iter(M+"oMath")]==original_math
    return root

def ensure_relation(rels,rid,target,typ):
    x=next((r for r in rels if r.get("Id")==rid),None)
    if x is None:
        x=E.SubElement(rels,PR+"Relationship")
    x.set("Id",rid);x.set("Type",typ);x.set("Target",target)

def ensure_override(types,name,ctype):
    x=next((o for o in types if o.get("PartName")==name),None)
    if x is None:x=E.SubElement(types,CT+"Override")
    x.set("PartName",name);x.set("ContentType",ctype)

def apply(input_path,output_path,report_path):
    with ZipFile(input_path) as z:
        docroot=patch_document(z.read(DOC))
        rels=E.fromstring(z.read(RELS));types=E.fromstring(z.read(TYPES));settings=E.fromstring(z.read(SETTINGS))
        ensure_relation(rels,ODD_RID,"headerClassicOdd.xml",REL_TYPE_BASE+"header")
        ensure_relation(rels,EVEN_RID,"headerClassicEven.xml",REL_TYPE_BASE+"header")
        ensure_override(types,"/"+ODD,"application/vnd.openxmlformats-officedocument.wordprocessingml.header+xml")
        ensure_override(types,"/"+EVEN,"application/vnd.openxmlformats-officedocument.wordprocessingml.header+xml")
        even=q(settings,"evenAndOddHeaders");even.set(W+"val","true")
        mirror=q(settings,"mirrorMargins");mirror.set(W+"val","true")
        update=q(settings,"updateFields");update.set(W+"val","true")
        # Marker as docVar.
        dvs=q(settings,"docVars");dv=next((x for x in dvs.findall(W+"docVar") if x.get(W+"name")==MARK),None)
        if dv is None:dv=E.SubElement(dvs,W+"docVar")
        dv.set(W+"name",MARK);dv.set(W+"val","1")
        # From the third section onward, use classical outer-page numbering.
        blank=blank_footer_rel(rels)
        sections=list(docroot.iter(W+"sectPr"))
        for i,s in enumerate(sections):
            if i<2:continue
            pgnum=q(s,"pgNumType");pgnum.set(W+"fmt","decimal")
            if i==2:pgnum.set(W+"start","1")
            else:pgnum.attrib.pop(W+"start",None)
            for x in list(s):
                if x.tag in {W+"headerReference",W+"footerReference"}:s.remove(x)
            pos=0
            for typ,rid in (("default",ODD_RID),("even",EVEN_RID),("first",ODD_RID)):
                x=E.Element(W+"headerReference");x.set(W+"type",typ);x.set(R+"id",rid);s.insert(pos,x);pos+=1
            if blank:
                for typ in ("default","even","first"):
                    x=E.Element(W+"footerReference");x.set(W+"type",typ);x.set(R+"id",blank);s.insert(pos,x);pos+=1
        changes={
          DOC:E.tostring(docroot,encoding="UTF-8",xml_declaration=True,standalone=True),
          STYLES:patch_styles(z.read(STYLES)),
          SETTINGS:E.tostring(settings,encoding="UTF-8",xml_declaration=True,standalone=True),
          RELS:E.tostring(rels,encoding="UTF-8",xml_declaration=True,standalone=True),
          TYPES:E.tostring(types,encoding="UTF-8",xml_declaration=True,standalone=True),
          ODD:header_xml(True),EVEN:header_xml(False),
        }
        output_path.parent.mkdir(parents=True,exist_ok=True)
        with ZipFile(output_path,"w") as out:
            out.comment=z.comment
            names=z.namelist()
            for item in z.infolist():out.writestr(copy(item),changes.get(item.filename,z.read(item.filename)))
            for name in (ODD,EVEN):
                if name not in names:out.writestr(name,changes[name])
    with ZipFile(output_path) as out:
        assert out.testzip() is None
        d=E.fromstring(out.read(DOC));s=E.fromstring(out.read(SETTINGS))
        assert any(x.get(W+"name")==MARK for x in s.iter(W+"docVar"))
        assert any(x.get(W+"val")==DIAGRAM_TAG for x in d.iter(W+"tag"))
    report={
      "status":"applied",
      "font":BODY_FONT,
      "body_font":BODY_FONT,
      "title_font":TITLE_FONT,
      "body_size_pt":14,
      "heading1_size_pt":18,
      "heading2_size_pt":17.5,
      "heading3_size_pt":17,
      "heading3_ruled_ornament":True,
      "page_inches":[7,10.5],
      "page_ratio":"2:3",
      "margins_twips":{"left":MARGIN_LR,"right":MARGIN_LR,"top":MARGIN_TOP,"bottom":MARGIN_BOTTOM},
      "classic_outer_header_page_numbers":True,
      "detailed_toc_dotted_leaders":True,
      "paradox_diagram":"native editable Word table",
      "existing_text_and_math_preserved":True,
      "output_sha256":hashlib.sha256(output_path.read_bytes()).hexdigest()
    }
    report_path.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,ensure_ascii=False))

def main():
    ap=argparse.ArgumentParser();ap.add_argument("input",type=Path);ap.add_argument("output",type=Path);ap.add_argument("--report",type=Path,required=True)
    a=ap.parse_args();apply(a.input,a.output,a.report)

if __name__=="__main__":main()
