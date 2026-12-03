#!/usr/bin/env python3
"""Generate an editable inner title page in a publication copy without moving source anchors."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
import hashlib
import re
from apply_verified_edits import source_paragraphs

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'edits/r2-reviewed.docx'
OUT = ROOT / 'edits/r2-with-title-page.docx'
W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14 = '{http://schemas.microsoft.com/office/word/2010/wordml}'
DOC = 'word/document.xml'
ANCHOR = '68CE48BF'
TITLES = [('I.', 'القبليات (الباب 0)'), ('II.', 'الأسس والمبادئ (الباب 1)'), ('III.', 'المبرهنات (الباب 2)'),
          ('IV.', 'التناقضات الناشئة عن فرض العلة (الباب 2.5)'),
          ('V.', 'الملحق الجدلي في الإلزامات ومباحث النبوة'), ('VI.', 'الأخلاق (الباب 3)')]

def enabled(node):
    return node is not None and node.get(W+'val', '1') not in ('0','false','off')

def page_before(p, styles):
    direct = p.find(W+'pPr/'+W+'pageBreakBefore')
    if direct is not None:
        return enabled(direct)
    sid = p.find(W+'pPr/'+W+'pStyle')
    name = sid.get(W+'val') if sid is not None else 'Normal'
    visited = set()
    while name and name not in visited:
        visited.add(name)
        s = next((s for s in styles.findall(W+'style') if s.get(W+'styleId') == name), None)
        if s is None: break
        direct = s.find(W+'pPr/'+W+'pageBreakBefore')
        if direct is not None: return enabled(direct)
        base = s.find(W+'basedOn')
        name = base.get(W+'val') if base is not None else None
    return False

def para(text, font, size, alignment='center', rtl=True, after=0, before=0, new_page=False):
    page = '<w:pageBreakBefore/>' if new_page else ''
    # Explicit paragraph/run properties override manuscript theme and direction.
    bidi = '<w:bidi w:val="1"/>' if rtl and alignment=='center' else '<w:bidi w:val="0"/>'
    direction = '<w:rtl w:val="1"/>' if rtl else '<w:rtl w:val="0"/>'
    fonts = ''.join(' w:'+k+'="'+font+'"' for k in ('ascii','hAnsi','cs','eastAsia'))
    return (f'<w:p><w:pPr><w:pStyle w:val="Normal"/><w:keepNext w:val="0"/>'
            f'<w:keepLines/>{page}{bidi}<w:spacing w:before="{before}" w:after="{after}" w:line="252" w:lineRule="auto"/>'
            f'<w:ind w:left="0" w:right="0" w:firstLine="0"/><w:jc w:val="{alignment}"/><w:outlineLvl w:val="9"/></w:pPr>'
            f'<w:r><w:rPr><w:rFonts{fonts}/><w:b w:val="0"/><w:bCs w:val="0"/><w:color w:val="000000"/>'
            f'<w:sz w:val="{size*2}"/><w:szCs w:val="{size*2}"/>{direction}</w:rPr>'
            f'<w:t xml:space="preserve">{escape(text)}</w:t></w:r></w:p>')

def cell(width, p):
    return f'<w:tc><w:tcPr><w:tcW w:type="dxa" w:w="{width}"/><w:vAlign w:val="center"/></w:tcPr>{p}</w:tc>'

def title_page(start_new_page, end_new_page, available_width, available_height):
    w2 = 749
    w1 = min(6264, available_width-w2-120)
    if w1 < 4100:
        raise ValueError('Page too narrow for the designed inner title')
    title_size = min(46, max(36, round(46*available_width/9000)))
    body_size = 17 if w1 >= 6000 else 15
    # A real blank paragraph reserves the upper white space, even when Word
    # suppresses paragraph-before spacing after a page break.
    spacer_height = min(2720, max(1200, int(available_height*.195)))
    p = ('<w:p><w:pPr><w:pStyle w:val="Normal"/><w:keepNext w:val="0"/>'
         + ('<w:pageBreakBefore/>' if start_new_page else '')
         + f'<w:spacing w:before="0" w:after="0" w:line="{spacer_height}" w:lineRule="exact"/>'
         '<w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr></w:p>')
    p += para('الوصل والفصل','Qahiri',title_size)
    p += para('المنظومة في المعرفة والوجود والأخلاق','Noto Naskh Arabic',21,after=260)
    borders = ''.join(f'<w:{k} w:val="nil"/>' for k in ('top','left','bottom','right','insideH','insideV'))
    margins = ''.join(f'<w:{k} w:w="{v}" w:type="dxa"/>' for k,v in [('top',0),('bottom',0),('left',30),('right',30)])
    p += (f'<w:tbl><w:tblPr><w:bidiVisual w:val="0"/><w:tblW w:w="{w1+w2}" w:type="dxa"/>'
          f'<w:jc w:val="center"/><w:tblBorders>{borders}</w:tblBorders><w:tblLayout w:type="fixed"/>'
          f'<w:tblCellMar>{margins}</w:tblCellMar></w:tblPr><w:tblGrid><w:gridCol w:w="{w1}"/><w:gridCol w:w="{w2}"/></w:tblGrid>')
    for roman,label in TITLES:
        p += '<w:tr><w:trPr><w:cantSplit/></w:trPr>'+cell(w1,para(label,'Noto Naskh Arabic',body_size,'right'))+cell(w2,para(roman,'Liberation Serif',17,'right',False))+'</w:tr>'
    p += '</w:tbl>'
    if end_new_page:
        p += ('<w:p><w:pPr><w:pStyle w:val="Normal"/><w:keepNext w:val="0"/>'
              '<w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/>'
              '<w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr>'
              '<w:r><w:br w:type="page"/></w:r></w:p>')
    # assign deterministic unused IDs to each added paragraph, including table cells
    count = 0
    def addid(m):
        nonlocal count
        count += 1
        return '<w:p w14:paraId="%08X" w14:textId="77777777">' % (0x700B5000+count)
    return re.sub(r'<w:p>',addid,p).encode('utf-8'), count

def main():
    with ZipFile(SOURCE) as z:
        raw = z.read(DOC)
        root = ET.fromstring(raw)
        styles = ET.fromstring(z.read('word/styles.xml'))
        body = root.find(W+'body')
        children = list(body)
        ix = next(i for i,p in enumerate(children) if p.get(W14+'paraId')==ANCHOR)
        assert ix == 2, ('Unexpected cover/first heading layout',ix)
        assert children[0].get(W14+'paraId')=='525B613A'
        assert children[1].get(W14+'paraId')=='22DA8C88'
        prev = children[1]
        heading = children[ix]
        assert ''.join(t.text or '' for t in heading.iter(W+'t')).startswith('توضيح المصطلحات')
        # Existing explicit break before the first content keeps the title on page 2.
        boundary = any(b.get(W+'type')=='page' for b in prev.iter(W+'br')) or page_before(prev,styles)
        section = prev.find(W+'pPr/'+W+'sectPr')
        if section is not None:
            typ = section.find(W+'type')
            boundary |= typ is None or typ.get(W+'val') in ('nextPage','oddPage','evenPage')
        end_break = not page_before(heading,styles)
        # Determine the section in which the title will live, i.e. the next section endpoint.
        section = next((p.find(W+'pPr/'+W+'sectPr') for p in children[ix:] if p.find(W+'pPr/'+W+'sectPr') is not None),None)
        if section is None: section=body.find(W+'sectPr')
        size=section.find(W+'pgSz'); margins=section.find(W+'pgMar')
        width=int(size.get(W+'w','11906'))-int(margins.get(W+'left','1440'))-int(margins.get(W+'right','1440'))
        height=int(size.get(W+'h','16838'))-int(margins.get(W+'top','1440'))-int(margins.get(W+'bottom','1440'))
        addition,n = title_page(not boundary,end_break,width,height)
        ids={f'{0x700B5000+i:08X}' for i in range(1,n+1)}
        assert not source_paragraphs(raw,ids)
        offset=source_paragraphs(raw,{ANCHOR})[ANCHOR].start
        revised=raw[:offset]+addition+raw[offset:]
        assert revised[:offset]+revised[offset+len(addition):]==raw
        ET.fromstring(revised)
        assert len(source_paragraphs(revised,ids))==n
        staging=OUT.with_suffix('.tmp')
        with ZipFile(staging,'w') as out:
            out.comment=z.comment
            for info in z.infolist():
                out.writestr(copy(info),revised if info.filename==DOC else z.read(info.filename))
        with ZipFile(staging) as out:
            assert out.testzip() is None
            assert out.namelist()==z.namelist()
            assert all(out.read(k)==z.read(k) for k in z.namelist() if k!=DOC)
        staging.replace(OUT)
        print('Inserted editable title page before',ANCHOR,'after cover paragraphs.')
        print('Cover already ends at page boundary:',boundary,'explicit break after title:',end_break)
        print('Usable page width/height twips:',width,height)
        print('Added paragraphs:',n,'all original document XML and other package members preserved.')
        print('Reviewed Word SHA256:',hashlib.sha256(SOURCE.read_bytes()).hexdigest())
        print('Publication Word SHA256:',hashlib.sha256(OUT.read_bytes()).hexdigest())

if __name__=='__main__':
    main()
