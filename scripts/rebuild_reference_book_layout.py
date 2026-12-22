from zipfile import ZipFile
from lxml import etree as E
from pathlib import Path
from copy import deepcopy, copy
from collections import Counter
import re, json, hashlib
import apply_chapter_two_sections as chapter_two_sections
import apply_chapter_one_sections as chapter_one_sections
import apply_chapter_zero_sections as chapter_zero_sections
import apply_chapter_four_sections as chapter_four_sections
import clean_preliminary_book_prose as preliminary_prose
import apply_w35_proof_signal as wasl35_signal
from review_running_topic_headers import ensure_topic_style, mark_topics, set_header_topic

W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
DOC='word/document.xml'; STYLES='word/styles.xml'; SETTINGS='word/settings.xml'
BODY_FONT='Lotus Light'; TITLE_FONT='A Jannat LT'
BODY_SIZE=28; H1_SIZE=36; H2_SIZE=35; H3_SIZE=34; UNIT_SIZE=32; UNIT_TITLE_SIZE=32; NOTE_SIZE=30
BODY_W=11906; BODY_H=16838; BODY_CONTENT_W=BODY_W-1440
H3_TAG='ClassicHeading3Rule'; TOC_TAG='ClassicDetailedTOC'
PROMOTE_H2={'القبليات','الأسس والمبادئ.','الأسس والمبادئ','التعريفات','قسم النبوة','محطة','الأخلاق','ملحق (يمكن تجاهله وليس له علاقة بباقي المتن)'}
DEMOTE_H1={'محطة','الأخلاق'}
UNIT_RE=re.compile(r'^(?:قبلي\s+[٠-٩0-9]+|القضي[ةه]\s+[٠-٩0-9]+|(?:الوصل|وصل)\s+[٠-٩0-9]+|(?:التناقض|تناقض)\s+[٠-٩0-9]+|(?:إلزام|الزام|الإلزام|الالزام)\s+[٠-٩0-9]+|(?:المبرهنة|مبرهنة)\s+[٠-٩0-9]+)')
NOTE_RE=re.compile(r'^(?:تمهيد|إشارة|اشارة|ملحوظة|ملاحظة|تنبيه|تنويه|المسلمات|البرهان|برهان|الاعتراضات والردود|ملحق|إثبات|اثبات|إثباتها|اثباتها|فَصِل|فَصل|فصل\\s*/?\\s*لازمة|لازمة)')
ETHICS_SECTION_RE=re.compile(r'^القسم\s+(?:الاول|الأول|الثاني|الثالث|الرابع|الخامس|السادس)\s+في\s+')

def q(parent,tag):
    x=parent.find(W+tag)
    if x is None:x=E.SubElement(parent,W+tag)
    return x
def setv(parent,tag,val):x=q(parent,tag);x.set(W+'val',str(val));return x
def text_of(p):return ''.join(t.text or '' for t in p.iter(W+'t')).strip()
def style_id(p):
    x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val') if x is not None else None
def set_style(p,sid):
    ppr=p.find(W+'pPr')
    if ppr is None:ppr=E.Element(W+'pPr');p.insert(0,ppr)
    ps=ppr.find(W+'pStyle')
    if ps is None:ps=E.Element(W+'pStyle');ppr.insert(0,ps)
    ps.set(W+'val',sid)
    for tag in ('jc','spacing','ind','keepNext','keepLines','pageBreakBefore','tabs','outlineLvl'):
        x=ppr.find(W+tag)
        if x is not None:ppr.remove(x)
def set_rfont(rpr,font,size=None,bold=None):
    rf=q(rpr,'rFonts')
    for k in ('ascii','hAnsi','cs','eastAsia'):rf.set(W+k,font)
    if size is not None:setv(rpr,'sz',size);setv(rpr,'szCs',size)
    if bold is not None:setv(rpr,'b',1 if bold else 0);setv(rpr,'bCs',1 if bold else 0)
    setv(rpr,'rtl',1);lang=q(rpr,'lang');lang.set(W+'val','ar-SA');lang.set(W+'bidi','ar-SA')
def ensure_style(root,sid,name,based_on='Normal',font=BODY_FONT,size=BODY_SIZE,bold=False,jc='right',before=0,after=60,line=290,first=0,keep_next=False,page_break=False):
    st=next((x for x in root.findall(W+'style') if x.get(W+'styleId')==sid),None)
    if st is None:
        st=E.SubElement(root,W+'style');st.set(W+'type','paragraph');st.set(W+'styleId',sid)
        n=E.SubElement(st,W+'name');n.set(W+'val',name)
        b=E.SubElement(st,W+'basedOn');b.set(W+'val',based_on)
        nx=E.SubElement(st,W+'next');nx.set(W+'val','Normal')
        ui=E.SubElement(st,W+'uiPriority');ui.set(W+'val','9');E.SubElement(st,W+'qFormat')
    ppr=q(st,'pPr');setv(ppr,'bidi',1);setv(ppr,'jc',jc);setv(ppr,'snapToGrid',0)
    sp=q(ppr,'spacing');sp.set(W+'before',str(before));sp.set(W+'after',str(after));sp.set(W+'line',str(line));sp.set(W+'lineRule','auto')
    ind=q(ppr,'ind');ind.set(W+'left','0');ind.set(W+'right','0');ind.set(W+'firstLine',str(first))
    if keep_next:setv(ppr,'keepNext',1)
    if page_break:setv(ppr,'pageBreakBefore',1)
    set_rfont(q(st,'rPr'),font,size,bold)
def patch_styles(raw):
    root=E.fromstring(raw)
    ensure_style(root,'Heading1','heading 1',font=TITLE_FONT,size=H1_SIZE,bold=True,jc='center',before=420,after=190,line=330,page_break=True,keep_next=True)
    ensure_style(root,'Heading2','heading 2',font=TITLE_FONT,size=H2_SIZE,bold=True,jc='center',before=300,after=150,line=315,keep_next=True)
    ensure_style(root,'Heading3','heading 3',font=TITLE_FONT,size=H3_SIZE,bold=True,jc='center',before=180,after=80,line=300,keep_next=True)
    ensure_style(root,'UnitHeading','Unit Heading',font=TITLE_FONT,size=UNIT_SIZE,bold=True,jc='center',before=210,after=50,line=290,keep_next=True)
    ensure_style(root,'UnitTitle','Unit Title',font=TITLE_FONT,size=UNIT_TITLE_SIZE,bold=True,jc='center',before=0,after=100,line=290,keep_next=True)
    ensure_style(root,'ProofHeading','Proof Note Heading',font=TITLE_FONT,size=NOTE_SIZE,bold=True,jc='right',before=120,after=35,line=270,keep_next=True)
    ensure_style(root,'TOCHeading','TOC Heading',font=TITLE_FONT,size=36,bold=True,jc='center',before=300,after=240,line=320,keep_next=True,page_break=True)
    ensure_style(root,'TOC1','TOC 1',font=BODY_FONT,size=30,bold=True,jc='right',before=30,after=50,line=280)
    ensure_style(root,'TOC2','TOC 2',font=BODY_FONT,size=29,jc='right',before=15,after=42,line=275)
    ensure_style(root,'TOC3','TOC 3',font=BODY_FONT,size=28,jc='right',before=5,after=35,line=270)
    ensure_topic_style(root)
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
def unwrap_h3(body):
    n=0
    for sdt in list(body.findall(W+'sdt')):
        tag=sdt.find(W+'sdtPr/'+W+'tag')
        if tag is None or tag.get(W+'val')!=H3_TAG:continue
        p=next((x for x in sdt.iter(W+'p') if style_id(x)=='Heading3'),None)
        if p is None:continue
        i=body.index(sdt);body.remove(sdt);body.insert(i,deepcopy(p));n+=1
    return n
def classify(body):
    heads=[]
    for i,p in enumerate([x for x in body if x.tag==W+'p']):
        s=style_id(p);t=text_of(p).replace('\n',' ')
        if s in {'Heading1','Heading2','Heading3'}:heads.append((i,p,s,t))
    cls={}
    for i,p,s,t in heads:
        if s=='Heading1':cls[id(p)]='H2' if t in DEMOTE_H1 else 'H1'
        elif s=='Heading2':cls[id(p)]='H2'
        elif t in PROMOTE_H2:cls[id(p)]='H2'
        elif ETHICS_SECTION_RE.match(t):cls[id(p)]='H3'
        elif UNIT_RE.match(t):cls[id(p)]='UNIT'
        elif NOTE_RE.match(t):cls[id(p)]='NOTE'
        else:cls[id(p)]='UNRESOLVED'
    in_unit=False;seen=False
    for i,p,s,t in heads:
        c=cls[id(p)]
        if c in {'H1','H2','H3'}:in_unit=False;seen=False
        elif c=='UNIT':in_unit=True;seen=False
        elif c=='UNRESOLVED':
            cls[id(p)]='UNIT_TITLE' if in_unit else 'H3'
            if in_unit:seen=True
        elif c=='NOTE':
            if in_unit and not seen and re.match(r'^تمهيد',t.strip()):pass
            elif in_unit and seen:in_unit=False;seen=False
    return heads,cls
Q0_ID='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
Q0_OUTLINE={'77A20001':2,'76E50000':3,'76E10000':3,
            '76E00011':4,'76E10001':4,'76EB0000':9}
Q0_CHILDREN={'76E50000':'DTocQabli0Section1','76E10000':'DToc0010'}

def q0_hierarchy(body, *, before_classes=False):
    for pid,level in Q0_OUTLINE.items():
        hits=[p for p in body.iter(W+'p') if p.get(Q0_ID)==pid]
        assert len(hits)==1,(pid,len(hits))
        p=hits[0]
        if before_classes:
            if pid=='76E10000':
                values=[x for x in p.iter(W+'t') if x.text]
                assert len(values)==1 and values[0].text in {'قبلي حجية المنطق','حجية المنطق'},pid
                values[0].text='حجية المنطق'
        else:
            pr=p.find(W+'pPr')
            assert pr is not None,pid
            outline=pr.find(W+'outlineLvl')
            if outline is None:
                outline=E.Element(W+'outlineLvl')
                later={W+'divId',W+'cnfStyle',W+'rPr',W+'sectPr',W+'pPrChange'}
                pos=next((i for i,n in enumerate(pr) if n.tag in later),len(pr))
                pr.insert(pos,outline)
            outline.set(W+'val',str(level))

def preceding_next_page_section(body,p):
    if p.getparent() is not body:return False
    i=body.index(p)
    for j in range(i-1,-1,-1):
        x=body[j]
        if x.tag!=W+'p':continue
        sect=x.find(W+'pPr/'+W+'sectPr')
        if sect is None:return False
        typ=sect.find(W+'type')
        return typ is None or typ.get(W+'val') in {'nextPage','oddPage','evenPage'}
    return False

def clear_section_terminal_chains(body):
    cleared=0
    for p in body.iter(W+'p'):
        ppr=p.find(W+'pPr')
        if ppr is None or ppr.find(W+'sectPr') is None:continue
        setv(ppr,'keepNext',0)
        setv(ppr,'pageBreakBefore',0)
        cleared+=1
    return cleared

def direct_para(p,jc,before,after,line,keep=True,page_break=False):
    ppr=p.find(W+'pPr')
    if ppr is None:ppr=E.Element(W+'pPr');p.insert(0,ppr)
    setv(ppr,'bidi',1);setv(ppr,'jc',jc);setv(ppr,'snapToGrid',0)
    sp=q(ppr,'spacing');sp.set(W+'before',str(before));sp.set(W+'after',str(after));sp.set(W+'line',str(line));sp.set(W+'lineRule','auto')
    ind=q(ppr,'ind');ind.set(W+'left','0');ind.set(W+'right','0');ind.set(W+'firstLine','0')
    setv(ppr,'keepNext',1 if keep else 0);setv(ppr,'pageBreakBefore',1 if page_break else 0)

def set_direct(p,font,size,bold):
    for rp in p.iter(W+'rPr'):
        if any(E.QName(a).localname in {'oMath','oMathPara'} for a in rp.iterancestors()):continue
        set_rfont(rp,font,size,bold)
def borders_nil(tp):
    b=q(tp,'tblBorders')
    for k in ('top','left','bottom','right','insideH','insideV'):q(b,k).set(W+'val','nil')
def side_cell(width):
    tc=E.Element(W+'tc');tcp=E.SubElement(tc,W+'tcPr');cw=E.SubElement(tcp,W+'tcW');cw.set(W+'w',str(width));cw.set(W+'type','dxa');E.SubElement(tcp,W+'vAlign').set(W+'val','center')
    p=E.SubElement(tc,W+'p');pp=E.SubElement(p,W+'pPr');setv(pp,'bidi',1);setv(pp,'jc','center')
    sp=E.SubElement(pp,W+'spacing');sp.set(W+'line','170');sp.set(W+'lineRule','exact')
    bd=E.SubElement(pp,W+'pBdr');bot=E.SubElement(bd,W+'bottom');bot.set(W+'val','single');bot.set(W+'sz','4');bot.set(W+'space','1');bot.set(W+'color','000000')
    r=E.SubElement(p,W+'r');set_rfont(E.SubElement(r,W+'rPr'),BODY_FONT,4,False);E.SubElement(r,W+'t').text=' '
    return tc
def ornament(p):
    sdt=E.Element(W+'sdt');pr=E.SubElement(sdt,W+'sdtPr');E.SubElement(pr,W+'tag').set(W+'val',H3_TAG);E.SubElement(pr,W+'alias').set(W+'val','Heading3 ruled title')
    content=E.SubElement(sdt,W+'sdtContent');tbl=E.SubElement(content,W+'tbl');tp=E.SubElement(tbl,W+'tblPr');tw=E.SubElement(tp,W+'tblW');tw.set(W+'w',str(BODY_CONTENT_W));tw.set(W+'type','dxa');E.SubElement(tp,W+'jc').set(W+'val','center');borders_nil(tp);E.SubElement(tp,W+'tblLayout').set(W+'type','fixed')
    side=round(BODY_CONTENT_W*.29);center=BODY_CONTENT_W-2*side;grid=E.SubElement(tbl,W+'tblGrid')
    for w in (side,center,side):E.SubElement(grid,W+'gridCol').set(W+'w',str(w))
    tr=E.SubElement(tbl,W+'tr');ht=E.SubElement(E.SubElement(tr,W+'trPr'),W+'trHeight');ht.set(W+'val','410');ht.set(W+'hRule','atLeast');tr.append(side_cell(side))
    tc=E.SubElement(tr,W+'tc');tcp=E.SubElement(tc,W+'tcPr');cw=E.SubElement(tcp,W+'tcW');cw.set(W+'w',str(center));cw.set(W+'type','dxa');E.SubElement(tcp,W+'vAlign').set(W+'val','center');tc.append(p);tr.append(side_cell(side));return sdt
def apply_classes(body,heads,cls):
    c=Counter();wrap=[]
    for _,p,_,_ in heads:
        k=cls[id(p)];c[k]+=1
        # Preserve the original Word heading style identity used by the
        # canonical parser. Visual hierarchy is direct formatting only.
        if k=='H1':
            direct_para(p,'center',420,190,330,True,not preceding_next_page_section(body,p));set_direct(p,TITLE_FONT,H1_SIZE,True)
        elif k=='H2':
            direct_para(p,'center',300,150,315,True,False);set_direct(p,TITLE_FONT,H2_SIZE,True)
        elif k=='H3':
            direct_para(p,'center',180,80,300,True,False);set_direct(p,TITLE_FONT,H3_SIZE,True);wrap.append(p)
        elif k=='UNIT':
            direct_para(p,'center',210,50,290,True,False);set_direct(p,TITLE_FONT,UNIT_SIZE,True)
        elif k=='UNIT_TITLE':
            direct_para(p,'center',0,100,290,True,False);set_direct(p,TITLE_FONT,UNIT_TITLE_SIZE,True)
        elif k=='NOTE':
            direct_para(p,'right',120,35,270,True,False);set_direct(p,TITLE_FONT,NOTE_SIZE,True)
    for p in wrap:
        if p.getparent() is body:
            i=body.index(p);body.remove(p);body.insert(i,ornament(p))
    return c
def bookmark(p,name,bid):
    a=E.Element(W+'bookmarkStart');a.set(W+'id',str(bid));a.set(W+'name',name);b=E.Element(W+'bookmarkEnd');b.set(W+'id',str(bid));p.insert(1 if len(p) and p[0].tag==W+'pPr' else 0,a);p.append(b)
def toc_p(level,title,bm):
    p=E.Element(W+'p');pp=E.SubElement(p,W+'pPr');E.SubElement(pp,W+'pStyle').set(W+'val',f'TOC{level}');setv(pp,'bidi',1);setv(pp,'jc','right')
    ind=E.SubElement(pp,W+'ind');ind.set(W+'right',str({1:0,2:260,3:520}[level]));ind.set(W+'left','0')
    tabs=E.SubElement(pp,W+'tabs');tab=E.SubElement(tabs,W+'tab');tab.set(W+'val','right');tab.set(W+'leader','dot');tab.set(W+'pos',str(BODY_CONTENT_W-160))
    hl=E.SubElement(p,W+'hyperlink');hl.set(W+'anchor',bm);r=E.SubElement(hl,W+'r');set_rfont(E.SubElement(r,W+'rPr'),BODY_FONT,{1:30,2:29,3:28}[level],level==1);E.SubElement(r,W+'t').text=title
    E.SubElement(E.SubElement(p,W+'r'),W+'tab')
    r=E.SubElement(p,W+'r');E.SubElement(r,W+'fldChar').set(W+'fldCharType','begin');r=E.SubElement(p,W+'r');ins=E.SubElement(r,W+'instrText');ins.set('{http://www.w3.org/XML/1998/namespace}space','preserve');ins.text=f' PAGEREF {bm} \\h ';r=E.SubElement(p,W+'r');E.SubElement(r,W+'fldChar').set(W+'fldCharType','separate');r=E.SubElement(p,W+'r');set_rfont(E.SubElement(r,W+'rPr'),BODY_FONT,{1:30,2:29,3:28}[level],level==1);E.SubElement(r,W+'t').text='1';r=E.SubElement(p,W+'r');E.SubElement(r,W+'fldChar').set(W+'fldCharType','end');return p
def rebuild_toc(body,heads,cls):
    def is_detailed_toc(s):
        tag=s.find(W+'sdtPr/'+W+'tag')
        if tag is not None and tag.get(W+'val')==TOC_TAG:return True
        return any(style_id(p)=='TOCHeading' and text_of(p) in {'الفهرس','الفهرس التفصيلي'} for p in s.iter(W+'p'))
    sdt=next(s for s in body.findall(W+'sdt') if is_detailed_toc(s))
    pr=sdt.find(W+'sdtPr')
    if pr is None:
        pr=E.SubElement(sdt,W+'sdtPr')
    tag=pr.find(W+'tag')
    if tag is None:
        tag=E.SubElement(pr,W+'tag')
    tag.set(W+'val',TOC_TAG)
    content=sdt.find(W+'sdtContent')
    # Qabli 3 has a reviewed explanatory caption separate from its short
    # heading. Carry forward only its existing caption and reference.
    qabli3_caption=None
    published=[h for h in content.iter(W+'hyperlink') if h.get(W+'anchor')=='DToc0014']
    if len(published)==1:
        title=text_of(published[0])
        if title.startswith('قبلي ٣ — '):
            qabli3_caption=title
    for x in list(content):content.remove(x)
    # A rerun on an already formatted book must not duplicate the DToc
    # bookmark names or leave stale page-reference anchors.
    root=body.getroottree().getroot()
    stale_ids=set()
    for b in list(root.iter(W+'bookmarkStart')):
        name=b.get(W+'name') or ''
        if name.startswith('DToc'):
            stale_ids.add(b.get(W+'id'))
            b.getparent().remove(b)
    if stale_ids:
        for b in list(root.iter(W+'bookmarkEnd')):
            if b.get(W+'id') in stale_ids:b.getparent().remove(b)
    hp=E.SubElement(content,W+'p');hpr=E.SubElement(hp,W+'pPr');E.SubElement(hpr,W+'pStyle').set(W+'val','TOCHeading');r=E.SubElement(hp,W+'r');set_rfont(E.SubElement(r,W+'rPr'),TITLE_FONT,36,True);E.SubElement(r,W+'t').text='الفهرس التفصيلي'
    mx=0;root=body.getroottree().getroot()
    for b in root.iter(W+'bookmarkStart'):
        try:mx=max(mx,int(b.get(W+'id')))
        except:pass
    entries=[]
    for j,(_,p,_,t) in enumerate(heads):
        c=cls[id(p)]
        pid=p.get(Q0_ID)
        if pid=='77A20001':
            entries.append((3,'قبلي ٠',p))
            continue
        if pid in Q0_CHILDREN:
            entries.append((3,t,p))
            continue
        if pid in {'76E00011','76E10001','76EB0000'}:continue
        if c not in {'H1','H2','H3','UNIT'}:continue
        level={'H1':1,'H2':2,'H3':3,'UNIT':3}[c];title=t
        if c=='UNIT':
            parts=[]
            for k in range(j+1,min(len(heads),j+8)):
                if heads[k][1].get(Q0_ID) in Q0_CHILDREN:break
                c2=cls[id(heads[k][1])]
                if c2=='UNIT_TITLE':parts.append(heads[k][3]);continue
                if c2 in {'H1','H2','H3','UNIT'}:break
                if c2=='NOTE' and parts:break
            if parts:title+=' — '+' '.join(parts)
        entries.append((level,title,p))
    n=0
    # Keep every legacy numeric bookmark id stable as well as its name.
    extra_id=mx+len(entries)
    for level,title,p in entries:
        pid=p.get(Q0_ID)
        if pid=='76E50000':
            bm=Q0_CHILDREN[pid];bookmark_id=extra_id
        elif pid=='7E130000':
            bm='DTocObligation13';bookmark_id=extra_id+1
        else:
            n+=1;mx+=1;bm=f'DToc{n:04d}';bookmark_id=mx
        if pid in {'77A20001','76E10000'}:
            assert bm=={'77A20001':'DToc0009','76E10000':'DToc0010'}[pid],(pid,bm)
        if pid=='47EE5C14' and qabli3_caption is not None:
            assert bm=='DToc0014' and title.startswith('قبلي ٣'), (pid,bm,title)
            title=qabli3_caption
        row=toc_p(level,title,bm)
        if pid=='77A20001':row.find(W+'pPr/'+W+'ind').set(W+'right','520')
        if pid in Q0_CHILDREN:row.find(W+'pPr/'+W+'ind').set(W+'right','780')
        bookmark(p,bm,bookmark_id);content.append(row)
    return len(entries)
def patch_headers(z,changes):
    for name in ('word/headerClassicOdd.xml','word/headerClassicEven.xml'):
        if name not in z.namelist():continue
        root=E.fromstring(z.read(name));tbl=root.find(W+'tbl')
        if tbl is None:continue
        tw=q(q(tbl,'tblPr'),'tblW');tw.set(W+'w',str(BODY_CONTENT_W));tw.set(W+'type','dxa');grid=tbl.find(W+'tblGrid');cols=grid.findall(W+'gridCol') if grid is not None else []
        if len(cols)==2:
            widths=[1100,BODY_CONTENT_W-1100] if 'Odd' in name else [BODY_CONTENT_W-1100,1100]
            for col,w in zip(cols,widths):col.set(W+'w',str(w))
        # Keep PAGE typography and use the rule cell for a live running topic.
        for p in root.iter(W+'p'):
            instr=''.join((x.text or '') for x in p.iter(W+'instrText'))
            if 'PAGE' not in instr:continue
            for rp in p.iter(W+'rPr'):
                set_rfont(rp,BODY_FONT,24,True)
                rtl=rp.find(W+'rtl')
                if rtl is not None:rtl.set(W+'val','0')
        set_header_topic(root,odd='Odd' in name)
        changes[name]=E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
def close_complete_introduction(body):
    pid='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
    names=('7797A281','76E60004','40BC3025')
    nodes={a:[p for p in body if p.tag==W+'p' and p.get(pid)==a] for a in names}
    if not any(nodes.values()):return False
    assert all(len(nodes[a])==1 for a in names), 'intro section anchors changed'
    previous,last,chapter=(nodes[a][0] for a in names)
    assert previous.getnext() is last and last.getnext() is chapter, 'intro closing order changed'
    pp,lp=(p.find(W+'pPr') for p in (previous,last))
    assert pp is not None and lp is not None
    old,new=(pr.findall(W+'sectPr') for pr in (pp,lp))
    assert (len(old),len(new)) in ((1,0),(0,1)), 'intro section terminal is not unique'
    section=(old or new)[0]
    assert section.find(W+'type').get(W+'val')=='nextPage'
    assert section.find(W+'pgNumType').get(W+'start')=='1'
    assert text_of(last) and text_of(chapter)=='الباب صفر'
    if old: lp.append(section)
    return bool(old)


def main(src,out,report):
    src=Path(src);out=Path(out);report=Path(report)
    with ZipFile(src) as z:
        root=E.fromstring(z.read(DOC),E.XMLParser(remove_blank_text=False,huge_tree=True));wasl35_signal.take_out_for_stock_layout(root);body=root.find(W+'body');unwrapped=unwrap_h3(body);chapter_zero=chapter_zero_sections.apply(body);chapter_one=chapter_one_sections.apply(body);chapter_two=chapter_two_sections.apply(body);chapter_four=chapter_four_sections.apply(body);preliminary_cleanup=preliminary_prose.apply(body);q0_hierarchy(body,before_classes=True);intro_boundary_relocated=close_complete_introduction(body);heads,cls=classify(body);counts=apply_classes(body,heads,cls);q0_hierarchy(body);section_terminal_chains_cleared=clear_section_terminal_chains(body);tocn=rebuild_toc(body,heads,cls);chapter_zero_sections.verify(body);chapter_one_sections.verify(body);chapter_two_sections.verify(body);chapter_four_sections.verify(body,True);preliminary_prose.verify(body)
        wasl35=wasl35_signal.place_after_stock_layout(root)
        running_topics=mark_topics(body,E.fromstring(z.read(STYLES)))
        for i,s in enumerate(root.iter(W+'sectPr')):
            if i==0:continue
            pg=q(s,'pgSz');pg.set(W+'w',str(BODY_W));pg.set(W+'h',str(BODY_H));pg.set(W+'code','9');mar=q(s,'pgMar')
            for k,v in {'left':720,'right':720,'top':720,'bottom':1188 if i>=2 else 720,'header':288,'footer':288,'gutter':0}.items():mar.set(W+k,str(v))
        settings=E.fromstring(z.read(SETTINGS));q(settings,'updateFields').set(W+'val','true');q(settings,'mirrorMargins').set(W+'val','true');q(settings,'evenAndOddHeaders').set(W+'val','true')
        changes={DOC:E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True),STYLES:patch_styles(z.read(STYLES)),SETTINGS:E.tostring(settings,encoding='UTF-8',xml_declaration=True,standalone=True)};patch_headers(z,changes)
        with ZipFile(out,'w') as o:
            o.comment=z.comment
            for info in z.infolist():o.writestr(copy(info),changes.get(info.filename,z.read(info.filename)))
    result={'status':'applied','unwrapped_old_heading3_ornaments':unwrapped,'wasl35_proof_signal':wasl35,'hierarchy':dict(counts),'chapter_zero_sections':chapter_zero,'chapter_one_sections':chapter_one,'chapter_two_sections':chapter_two,'chapter_four_sections':chapter_four,'preliminary_prose_cleanup':preliminary_cleanup,'detailed_toc_entries':tocn,'intro_boundary_relocated':intro_boundary_relocated,'section_terminal_keep_chains_cleared':section_terminal_chains_cleared,'chapter_start_double_breaks_suppressed':sum(1 for _,p,_,_ in heads if cls[id(p)]=='H1' and preceding_next_page_section(body,p)),'body_font':BODY_FONT,'title_font':TITLE_FONT,'body_size_pt':14,'heading_sizes_pt':{'Heading1':18,'Heading2':17.5,'Heading3':17,'UnitHeading':16,'UnitTitle':16,'ProofHeading':15},'fitch_authored_tables_untouched':True,'canonical_heading_style_ids_preserved':True,'body_page':'A4','running_topic_anchors':running_topics,'sha256':hashlib.sha256(out.read_bytes()).hexdigest()};report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':
    import sys;main(sys.argv[1],sys.argv[2],sys.argv[3])
