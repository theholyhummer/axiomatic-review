#!/usr/bin/env python3
"""Linked opening index and left-aligned running titles; keep the detailed TOC."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.sax.saxutils import escape
import re
import xml.etree.ElementTree as ET

DOC='word/document.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
ENTRIES=(('68CE48BF','Terms','توضيح المصطلحات والرموز الأساسية'),('5502E895','Introduction','المقدمة'),('40BC3025','Chapter0','الباب صفر — القبليات'),('2533AD67','Chapter1','الباب الأول — الأسس والمبادئ'),('2DF4A8D8','Chapter2','الباب الثاني — المبرهنات'),('421FE9E6','Chapter25','الباب الثاني ونصف — التناقضات الناشئة عن فرض العلة'),('3E56F3E9','Appendix','الملحق الجدلي — الإلزامات ومباحث النبوة'),('7ABC034D','Chapter2Continuation','تكملة الباب الثاني — الوصول من 14.5 إلى 35'),('7E455330','Chapter3','الباب الثالث — الأخلاق'),('55C48DBC','Detailed','الفهرس التفصيلي'))
MARK=b'w14:paraId="700C6001"'
FONT='<w:rFonts w:ascii="Traditional Arabic" w:hAnsi="Traditional Arabic" w:cs="Traditional Arabic" w:eastAsia="Traditional Arabic"/>'
HEADERS={f'word/header{i}.xml' for i in range(21,29)}

def has_front(raw): return MARK in raw

# A4 (11906 twips), 720 twips left and right margins.
# The paragraph border spans 7654 twips from the physical left page edge,
# and the first line retains the normal left margin for the title itself.
RULE=b'<w:pBdr><w:bottom w:val="single" w:sz="4" w:space="2" w:color="000000"/></w:pBdr>'
RULE_INDENT=b'<w:ind w:left="-720" w:right="3532" w:firstLine="720"/>'

def header_style(name, raw):
    if name not in HEADERS: return raw
    if RULE in raw:
        assert RULE_INDENT in raw and b'<w:u ' not in raw
        return raw
    if b'<w:jc w:val="center"/>' in raw:
        assert raw.count(b'<w:jc w:val="center"/>')==1
        assert raw.count(b'<w:b w:val="0"/><w:bCs w:val="0"/>')==1
        raw=raw.replace(b'<w:jc w:val="center"/>',b'<w:bidi w:val="0"/><w:jc w:val="left"/>').replace(b'<w:b w:val="0"/><w:bCs w:val="0"/>',b'<w:b/><w:bCs/>')
    assert b'<w:jc w:val="left"/>' in raw and b'<w:b/><w:bCs/>' in raw
    raw=raw.replace(b'<w:u w:val="single"/>',b'')
    assert raw.count(b'<w:spacing ')==1 and raw.count(b'<w:jc w:val="left"/>')==1
    return raw.replace(b'<w:spacing ',RULE+b'<w:spacing ',1).replace(b'<w:jc w:val="left"/>',RULE_INDENT+b'<w:jc w:val="left"/>',1)

def match_para(raw,pid):
    p=re.compile(rb'<w:p\b[^>]*\bw14:paraId="'+pid.encode()+rb'"[^>]*>.*?</w:p>',re.S)
    matches=list(p.finditer(raw)); assert len(matches)==1,pid
    return matches[0]

def run(txt,size=19,bold=False,color='211C1A',underline=False):
    return (f'<w:r><w:rPr>{FONT}<w:b w:val="{int(bold)}"/><w:bCs w:val="{int(bold)}"/>'
            f'<w:color w:val="{color}"/><w:sz w:val="{size*2}"/><w:szCs w:val="{size*2}"/><w:rtl/>'
            +('<w:u w:val="single"/>' if underline else '')+f'</w:rPr><w:t xml:space="preserve">{escape(txt)}</w:t></w:r>')

def link(key,txt,size=19,color='211C1A',underline=False):
    return f'<w:hyperlink w:anchor="FrontIndex{key}" w:history="1">'+run(txt,size,color=color,underline=underline)+'</w:hyperlink>'

def para(n,content,align='right',before=0,after=0,indent=620,border=False,new_page=False,section=''):
    rule='<w:pBdr><w:bottom w:val="single" w:sz="4" w:space="7" w:color="D9CFCA"/></w:pBdr>' if border else ''
    return (f'<w:p w14:paraId="{0x700C6000+n:08X}" w14:textId="77777777"><w:pPr><w:pStyle w:val="Normal"/>'
            '<w:keepNext w:val="0"/><w:keepLines/>' + ('<w:pageBreakBefore/>' if new_page else '')+
            rule+f'<w:bidi/><w:snapToGrid w:val="0"/><w:spacing w:before="{before}" w:after="{after}" w:line="300" w:lineRule="auto"/>'
            f'<w:ind w:left="{indent}" w:right="{indent}" w:firstLine="0"/><w:jc w:val="{align}"/><w:outlineLvl w:val="9"/>' + section + '</w:pPr>'+content+'</w:p>')

def front_document(raw):
    assert not has_front(raw)
    root=ET.fromstring(raw)
    used={int(x.get(W+'id')) for x in root.iter(W+'bookmarkStart')}
    assert not any(x.get(W+'name','').startswith('FrontIndex') for x in root.iter(W+'bookmarkStart'))
    ids=range(max(used,default=0)+1,max(used,default=0)+1+len(ENTRIES))
    for (pid,key,label),bid in zip(ENTRIES,ids):
        m=match_para(raw,pid); p=m[0]; assert b'</w:pPr>' in p
        begin=f'<w:bookmarkStart w:id="{bid}" w:name="FrontIndex{key}"/>'.encode()
        end=f'<w:bookmarkEnd w:id="{bid}"/>'.encode()
        p=p.replace(b'</w:pPr>',b'</w:pPr>'+begin,1)[:-len(b'</w:p>')]+end+b'</w:p>'
        raw=raw[:m.start()]+p+raw[m.end():]
    end=match_para(raw,'700B5014'); p=end[0]
    sect=re.findall(rb'<w:sectPr\b[^>]*>.*?</w:sectPr>',p,re.S); assert len(sect)==1
    section=sect[0].decode('utf-8')
    assert 'rIdRunningFooterBlank' in section
    raw=raw[:end.start()]+p.replace(sect[0],b'',1)+raw[end.end():]
    insert=match_para(raw,'68CE48BF').start()
    page=para(1,run('الفهرس الابتدائي',28,True,'531F24'),'center',before=1050,after=180,new_page=True)
    page+=para(2,run('دليل أبواب الكتاب',15,color='695951'),'center',after=420)
    for n,(_,key,label) in enumerate(ENTRIES[:-1],3):
        page+=para(n,link(key,label),before=100,after=120,border=True)
    page+=para(len(ENTRIES)+2,run('ملحوظة: ',15,True,'531F24')+run('يرد ',15)+link('Detailed','الفهرس التفصيلي',15,'531F24',True)+run(' في نهاية الكتاب.',15),before=440,after=0,section=section)
    raw=raw[:insert]+page.encode('utf-8')+raw[insert:]
    ET.fromstring(raw)
    return raw

def verify_front(before,after):
    assert after==front_document(before)
    a,b=[ET.fromstring(x) for x in (before,after)]
    body=b.find(W+'body'); children=list(body)
    added=[p for p in children if p.get(W14+'paraId','').startswith('700C60')]
    assert len(added)==len(ENTRIES)+2
    first=children.index(added[0]); last=children.index(added[-1]); assert last-first==len(ENTRIES)+1
    assert children[first-1].get(W14+'paraId')=='700B5014' and children[last+1].get(W14+'paraId')=='68CE48BF'
    links=[h.get(W+'anchor') for p in added for h in p.iter(W+'hyperlink')]
    assert links==['FrontIndex'+key for _,key,_ in ENTRIES]
    names={x.get(W+'name'):x.get(W+'id') for x in b.iter(W+'bookmarkStart')}
    for pid,key,_ in ENTRIES:
        p=next(x for x in b.iter(W+'p') if x.get(W14+'paraId')==pid)
        assert any(x.get(W+'name')=='FrontIndex'+key for x in p.iter(W+'bookmarkStart'))
        assert any(x.get(W+'id')==names['FrontIndex'+key] for x in p.iter(W+'bookmarkEnd'))
    def paras(r): return [(p.get(W14+'paraId'),tuple(t.text or '' for t in p.iter(W+'t'))) for p in r.iter(W+'p') if not p.get(W14+'paraId','').startswith('700C60')]
    assert paras(a)==paras(b)
    m='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    assert [ET.tostring(x) for x in a.iter(m+'oMath')]==[ET.tostring(x) for x in b.iter(m+'oMath')]
    assert [ET.tostring(x) for x in a.iter(W+'sectPr')]==[ET.tostring(x) for x in b.iter(W+'sectPr')]
    sdt_a=next(x for x in a.find(W+'body') if x.tag==W+'sdt' and any(p.get(W14+'paraId')=='55C48DBC' for p in x.iter(W+'p')))
    sdt_b=next(x for x in b.find(W+'body') if x.tag==W+'sdt' and any(p.get(W14+'paraId')=='55C48DBC' for p in x.iter(W+'p')))
    p=next(x for x in sdt_b.iter(W+'p') if x.get(W14+'paraId')=='55C48DBC')
    for x in list(p):
        if x.tag in (W+'bookmarkStart',W+'bookmarkEnd') and x.get(W+'id')==names['FrontIndexDetailed']: p.remove(x)
    assert ET.tostring(sdt_a)==ET.tostring(sdt_b)
    print(f'Verified preliminary index: {len(ENTRIES)+2} paragraphs, {len(ENTRIES)} clickable internal links, {len(ENTRIES)} exact destinations, preserved detailed TOC, original paragraphs, math and section numbering.')

def verify_package(before,after):
    assert before.namelist()==after.namelist() and after.testzip() is None
    if not has_front(before.read(DOC)): verify_front(before.read(DOC),after.read(DOC))
    else: assert before.read(DOC)==after.read(DOC)
    for k in after.namelist():
        if k!=DOC: assert after.read(k)==header_style(k,before.read(k)),k
    for k in HEADERS:
        root=ET.fromstring(after.read(k))
        assert root.find('.//'+W+'jc').get(W+'val')=='left'
        assert root.find('.//'+W+'b') is not None and root.find('.//'+W+'bCs') is not None
        assert root.find('.//'+W+'u') is None
        border=root.find('.//'+W+'pBdr/'+W+'bottom')
        assert border.get(W+'val')=='single' and border.get(W+'sz')=='4'
        ind=root.find('.//'+W+'ind')
        assert tuple(ind.get(W+k) for k in ('left','right','firstLine'))==('-720','3532','720')
        assert 11906-720-720-int(ind.get(W+'left'))-int(ind.get(W+'right'))==7654
    print('Verified eight left-aligned bold running headings with an independent 13.5 cm horizontal rule from the physical left edge; no character underlining; centered PAGE footer unchanged.')

def patch_front(path):
    path=Path(path); assert path.name!='r2.docx'
    temp=path.with_name(path.name+'.front-tmp')
    try:
        with ZipFile(path) as before:
            raw=before.read(DOC)
            new=raw if has_front(raw) else front_document(raw)
            with ZipFile(temp,'w') as out:
                out.comment=before.comment
                for i in before.infolist(): out.writestr(copy(i),new if i.filename==DOC else header_style(i.filename,before.read(i.filename)))
            with ZipFile(temp) as out: verify_package(before,out)
        temp.replace(path)
    finally: temp.unlink(missing_ok=True)

if __name__=='__main__':
    import sys
    patch_front(Path(sys.argv[1]))
