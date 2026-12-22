"""Native mirrored running topic fields. No words, proof numbering or page fields changed."""
from copy import deepcopy
from lxml import etree as E
import re
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
XML='{http://www.w3.org/XML/1998/namespace}'
TOPIC_ID='RunningTopic'; TOPIC_NAME='Running Topic'
INTRO_ID='5502E895'; INTRO_NUM_IDS={'23A8DD06','49C2658B','00E7AFC8','08324001'}
PID='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
NOTE=re.compile(r'^(?:تمهيد|إشارة|اشارة|ملحوظة|ملاحظة|تنبيه|تنويه|المسلمات|البرهان|برهان|الاعتراضات والردود|ملحق الاعتراضات|تعريفات|التعريفات|إثباتها|اثباتها|فَصِل|فَصل|لازمة)(?:\s|:|[.،]|$)')

def q(p,t,val=None):
    x=p.find(W+t)
    if x is None:x=E.SubElement(p,W+t)
    if val is not None:x.set(W+'val',str(val))
    return x

def text(p):return ''.join(n.text or '' for n in p.iter(W+'t')).strip()

def ensure_topic_style(styles):
    existing=[s for s in styles.findall(W+'style') if s.get(W+'styleId')==TOPIC_ID]
    if existing:
        assert len(existing)==1 and existing[0].get(W+'type')=='character' and existing[0].find(W+'name').get(W+'val')==TOPIC_NAME
        return
    st=E.SubElement(styles,W+'style',{W+'type':'character',W+'customStyle':'1',W+'styleId':TOPIC_ID})
    q(st,'name',TOPIC_NAME);q(st,'basedOn','DefaultParagraphFont')

def is_heading_container(p,body):
    if p.getparent() is body:return True
    return any(a.tag==W+'sdt' and a.find(W+'sdtPr/'+W+'tag') is not None and a.find(W+'sdtPr/'+W+'tag').get(W+'val')=='ClassicHeading3Rule' for a in p.iterancestors())

def mark_topics(body,styles):
    """Tag short visible headings, never insert or split proof/title words.

    Very long prose-like unit titles retain the unit heading as running topic
    so the header is one line. A tagged short title supersedes its unit number.
    Existing linked Heading3Char typography is copied to direct formatting.
    """
    inherited={s.get(W+'styleId'):s.find(W+'rPr') for s in styles.findall(W+'style')}
    ids=[]
    for p in body.iter(W+'p'):
        if not is_heading_container(p,body):continue
        pr=p.find(W+'pPr'); ps=pr.find(W+'pStyle') if pr is not None else None
        if ps is None:continue
        sid=ps.get(W+'val');pid=p.get(PID);t=text(p)
        if not t or len(t)>105:continue
        if sid=='ListParagraph':
            if pid not in INTRO_NUM_IDS:continue
        elif sid not in ('Heading1','Heading2','Heading3'):continue
        if sid=='Heading3' and NOTE.match(t):continue
        # Do not tag front-cover design text. Section one is blank anyway.
        if pid and pid.startswith(('700B5','700C6')):continue
        for run in p.iter(W+'r'):
            if not any(n.text for n in run.iter(W+'t')):continue
            if any(a.tag.rsplit('}',1)[-1] in ('oMath','oMathPara') for a in run.iterancestors()):continue
            rp=run.find(W+'rPr')
            if rp is None:rp=E.Element(W+'rPr');run.insert(0,rp)
            st=rp.find(W+'rStyle')
            if st is not None and st.get(W+'val') not in (TOPIC_ID,'Heading3Char'):
                # Footnotes and special styled runs stay intact.
                continue
            if st is not None and st.get(W+'val')=='Heading3Char':
                old=inherited.get('Heading3Char')
                if old is not None:
                    for prop in old:
                        if rp.find(prop.tag) is None:rp.append(deepcopy(prop))
            if st is None:st=E.Element(W+'rStyle');rp.insert(0,st)
            st.set(W+'val',TOPIC_ID)
        if any(x.get(W+'val')==TOPIC_ID for x in p.iter(W+'rStyle')):ids.append(pid)
    assert INTRO_ID in ids and INTRO_NUM_IDS<=set(ids),ids[:20]
    return ids

def set_header_topic(root,odd):
    tbl=root.find(W+'tbl'); cells=tbl.find(W+'tr').findall(W+'tc'); assert len(cells)==2
    topic_cell=cells[1 if odd else 0]; page_cell=cells[0 if odd else 1]
    p=topic_cell.find(W+'p'); assert p is not None
    assert 'PAGE' in ''.join(n.text or '' for n in page_cell.iter(W+'instrText'))
    ppr=p.find(W+'pPr'); assert ppr is not None
    q(ppr,'bidi','1')
    # Mirror on the inner edge opposite the existing PAGE number;
    # physical alignment preserved from the original two-cell header.
    sp=q(ppr,'spacing');sp.set(W+'line','240');sp.set(W+'lineRule','exact');sp.set(W+'after','45')
    # The old 620-twip field cell wraps 3- and 4-digit page numbers.
    # Keep a 55pt field cell plus a generous one-line topic cell.
    widths=[1100,9366] if odd else [9366,1100]
    for col,width in zip(tbl.find(W+'tblGrid'),widths):col.set(W+'w',str(width))
    for cell,width in zip(cells,widths):cell.find(W+'tcPr/'+W+'tcW').set(W+'w',str(width))
    page_pr=page_cell.find(W+'tcPr');nowrap=page_pr.find(W+'noWrap')
    if nowrap is None:
        nowrap=E.SubElement(page_pr,W+'noWrap')
    # The element's presence is true; omit the optional enumeration attribute.
    # Word's header validator rejects the numeric lexical form on noWrap.
    nowrap.attrib.pop(W+'val',None)
    for child in list(p):
        if child.tag==W+'r':p.remove(child)
    for tag,txt,value in [('fldChar',None,'begin'),('instrText',f' STYLEREF "{TOPIC_NAME}" \\l ',None),('fldChar',None,'separate'),('t','المقدمة',None),('fldChar',None,'end')]:
        run=E.SubElement(p,W+'r');rp=E.SubElement(run,W+'rPr');font=E.SubElement(rp,W+'rFonts')
        for k in ('ascii','hAnsi','cs','eastAsia'):font.set(W+k,'Lotus Light')
        for k,v in [('b','0'),('bCs','0'),('sz','20'),('szCs','20'),('rtl','1')]:q(rp,k,v)
        lang=q(rp,'lang');lang.set(W+'val','ar-SA');lang.set(W+'bidi','ar-SA');el=E.SubElement(run,W+tag)
        if value:el.set(W+'fldCharType',value)
        if value=='begin':el.set(W+'dirty','true')
        if txt:el.text=txt
        if tag=='instrText':el.set(XML+'space','preserve')
    return root

def verify_running_topics(package, root):
    """Validate live mirrored PAGE/STYLEREF fields and exact styled heading ownership."""
    body=root.find(W+'body');styles=E.fromstring(package.read('word/styles.xml'))
    st=[s for s in styles.findall(W+'style') if s.get(W+'styleId')==TOPIC_ID]
    assert len(st)==1 and st[0].get(W+'type')=='character'
    assert st[0].find(W+'name').get(W+'val')==TOPIC_NAME
    ids=set()
    for p in body.iter(W+'p'):
        marked=[r for r in p.iter(W+'r') if r.find(W+'rPr/'+W+'rStyle') is not None and r.find(W+'rPr/'+W+'rStyle').get(W+'val')==TOPIC_ID]
        if not marked:continue
        ids.add(p.get(PID))
        assert is_heading_container(p,body)
        assert 0<len(''.join(n.text or '' for r in marked for n in r.iter(W+'t')).strip())<=110
    assert INTRO_ID in ids and INTRO_NUM_IDS<=ids and len(ids)>200
    for typ in ('Odd','Even'):
        h=E.fromstring(package.read(f'word/headerClassic{typ}.xml'))
        cs=h.find(W+'tbl/'+W+'tr').findall(W+'tc'); assert len(cs)==2
        p,t=(cs[0],cs[1]) if typ=='Odd' else (cs[1],cs[0])
        assert len(list(p.iter(W+'instrText')))==1 and 'PAGE' in next(p.iter(W+'instrText')).text
        assert [n.text.strip() for n in t.iter(W+'instrText')]==[f'STYLEREF "{TOPIC_NAME}" \\l']
        assert [e.get(W+'fldCharType') for e in t.iter(W+'fldChar')]==['begin','separate','end']
        assert t.find(W+'tcPr/'+W+'tcBorders/'+W+'bottom').get(W+'val')=='single'
        assert t.find(W+'tcPr/'+W+'tcW').get(W+'w')=='9366'
        assert p.find(W+'tcPr/'+W+'tcW').get(W+'w')=='1100'
        nowrap=p.find(W+'tcPr/'+W+'noWrap')
        assert nowrap is not None and nowrap.get(W+'val') is None
    return len(ids)
