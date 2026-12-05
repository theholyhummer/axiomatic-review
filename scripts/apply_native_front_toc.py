#!/usr/bin/env python3
"""Native front TOC using an independent TC identifier and actual bookmarks.
Populate the cached results only from an office layout engine, never guessed pages.
"""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.sax.saxutils import escape
from lxml import etree as E
from apply_front_index import ENTRIES
import re,json,sys
ROOT=Path(__file__).resolve().parents[1]
DOC='word/document.xml'; SETTINGS='word/settings.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
TITLE='الفهرس/المحتويات الابتدائي/ة'
CODE=r' TOC \f F \h \z '
FONT='<w:rFonts w:ascii="Traditional Arabic" w:hAnsi="Traditional Arabic" w:cs="Traditional Arabic" w:eastAsia="Traditional Arabic"/>'
LABELS=[(pid,key,label.replace(' — ',': ')) for pid,key,label in ENTRIES]
def txt(p):return ''.join(t.text or '' for t in p.iter(W+'t'))
def instr(t,hidden=False):
    rp='<w:rPr><w:vanish/></w:rPr>' if hidden else ''
    return '<w:r>'+rp+'<w:instrText xml:space="preserve">'+escape(t)+'</w:instrText></w:r>'
def fld(k,hidden=False):
    return '<w:r>'+('<w:rPr><w:vanish/></w:rPr>' if hidden else '')+'<w:fldChar w:fldCharType="'+k+'"/></w:r>'
def run(t,size=18,bold=False,rtl=True):
    return '<w:r><w:rPr>'+FONT+f'<w:b w:val="{int(bold)}"/><w:bCs w:val="{int(bold)}"/><w:color w:val="000000"/><w:sz w:val="{size*2}"/><w:szCs w:val="{size*2}"/><w:rtl w:val="{int(rtl)}"/></w:rPr><w:t xml:space="preserve">'+escape(t)+'</w:t></w:r>'
def row(key,label,page,i):
    # A right-to-left line with a physical left tab stop for the page number.
    pr='<w:pStyle w:val="TOC1"/><w:keepLines/><w:tabs><w:tab w:val="left" w:leader="dot" w:pos="9800"/></w:tabs><w:bidi/><w:snapToGrid w:val="0"/><w:spacing w:before="0" w:after="100" w:line="300" w:lineRule="auto"/><w:ind w:left="200" w:right="200" w:firstLine="0"/><w:jc w:val="start"/>'
    prefix=fld('begin')+instr(CODE)+fld('separate') if i==0 else ''
    suffix=fld('end') if i==len(LABELS)-1 else ''
    link='<w:hyperlink w:anchor="FrontIndex'+key+'" w:history="1">'+run(label)+'</w:hyperlink>'
    # A native PAGEREF field in the cached result also tracks the target.
    pagefield=fld('begin')+instr(' PAGEREF FrontIndex'+key+r' \h ')+fld('separate')+run(page,16,rtl=False)+fld('end')
    return f'<w:p w14:paraId="{0x700C6002+i:08X}" w14:textId="77777777"><w:pPr>{pr}</w:pPr>{prefix}{link}<w:r><w:tab/></w:r>{pagefield}{suffix}</w:p>'
def pack(raw,root,pages):
    body=root.find(W+'body')
    by={p.get(W14+'paraId'):p for p in root.iter(W+'p') if p.get(W14+'paraId')}
    existing=[p for p in body if p.tag==W+'p' and (p.get(W14+'paraId') or '').startswith('700C60')]
    assert len(existing)==11,('front index paragraphs',len(existing))
    oldtitle=existing[0];last=existing[-1];section=last.find(W+'pPr/'+W+'sectPr')
    assert section is not None,'front section missing'
    # Retain original front-page section break as an independent paragraph.
    title=f'<w:p w14:paraId="700C6001" w14:textId="77777777"><w:pPr><w:pStyle w:val="Normal"/><w:keepNext/><w:keepLines/><w:pageBreakBefore/><w:bidi/><w:snapToGrid w:val="0"/><w:spacing w:before="480" w:after="300" w:line="300" w:lineRule="auto"/><w:jc w:val="center"/></w:pPr>{run(TITLE,24,True)}</w:p>'
    new=title+''.join(row(key,label,pages.get(key,''),i) for i,(_,key,label) in enumerate(LABELS))
    # Build nodes using the actual document namespace bindings.
    ns=' '.join('xmlns'+(':'+k if k else '')+'="'+v+'"' for k,v in root.nsmap.items() if v)
    fragment=E.fromstring(('<x '+ns+'>'+new+'</x>').encode())
    insert=body.index(oldtitle)
    for p in existing[:-1]:body.remove(p)
    for i,p in enumerate(list(fragment)):body.insert(insert+i,p)
    for c in list(last):
        if c.tag!=W+'pPr':last.remove(c)
    pp=last.find(W+'pPr')
    for c in list(pp):
        if c.tag!=W+'sectPr':pp.remove(c)
    for k,attrs in [('spacing',{'before':'0','after':'0','line':'20','lineRule':'exact'}),('rPr',{})]:
        x=E.Element(W+k,{W+a:v for a,v in attrs.items()});pp.insert(len(pp)-1,x)
        if k=='rPr':E.SubElement(x,W+'sz',{W+'val':'2'});E.SubElement(x,W+'szCs',{W+'val':'2'})
    # Mark the actual destinations, not a fabricated table of page numbers.
    for pid,key,label in LABELS:
        p=by[pid];marks=[x for x in p.iter(W+'bookmarkStart') if x.get(W+'name')=='FrontIndex'+key]
        assert len(marks)==1,(pid,key)
        code=' TC "'+label+r'" \f F \l 1 '
        old=[x for x in p.iter(W+'instrText') if (x.text or '').strip()==code.strip()]
        if old:assert len(old)==1;continue
        f=E.fromstring(('<x '+ns+'>'+fld('begin',True)+instr(code,True)+fld('end',True)+'</x>').encode())
        # The TC field follows the title within the target paragraph.
        end=next(x for x in p if x.tag==W+'bookmarkEnd' and x.get(W+'id')==marks[0].get(W+'id'))
        at=p.index(end)
        for i,x in enumerate(list(f)):p.insert(at+i,x)
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
def write(path,pages):
    path=Path(path);tmp=path.with_suffix('.fronttoc.tmp')
    with ZipFile(path) as z:
        raw=z.read(DOC);root=E.fromstring(raw)
        # For an already native index keep cached values until real pagination.
        if not pages and any((x.text or '').strip()==CODE.strip() for x in root.iter(W+'instrText')):
            print('Native preliminary TOC already present; cached results retained.');return
        old=E.fromstring(raw)
        new=pack(raw,root,pages)
        r=E.fromstring(new)
        assert sum((x.text or '').strip()==CODE.strip() for x in r.iter(W+'instrText'))==1
        assert len([x for x in r.iter(W+'instrText') if (x.text or '').strip().startswith('TC "') and r'\f F' in (x.text or '')])==len(LABELS)
        assert [E.tostring(x,with_tail=False) for x in old.iter(W+'sectPr')]==[E.tostring(x,with_tail=False) for x in r.iter(W+'sectPr')]
        def outside(doc):
            return [(p.get(W14+'paraId'),txt(p)) for p in doc.iter(W+'p') if not (p.get(W14+'paraId') or '').startswith('700C60')]
        assert outside(old)==outside(r),'outside front index changed'
        settings=E.fromstring(z.read(SETTINGS));uf=settings.find(W+'updateFields')
        if uf is None:
            uf=E.Element(W+'updateFields');following={'hdrShapeDefaults','footnotePr','endnotePr','compat','docVars','rsids','mathPr','themeFontLang','clrSchemeMapping','shapeDefaults','decimalSymbol','listSeparator'}
            pos=next((i for i,c in enumerate(settings) if c.tag.split('}')[-1] in following),len(settings))
            settings.insert(pos,uf)
        uf.set(W+'val','true')
        changes={DOC:new,SETTINGS:E.tostring(settings,encoding='UTF-8',xml_declaration=True,standalone=True)}
        with ZipFile(tmp,'w') as out:
            out.comment=z.comment
            for item in z.infolist():out.writestr(copy(item),changes.get(item.filename,z.read(item.filename)))
        with ZipFile(tmp) as out:
            assert out.testzip() is None and z.namelist()==out.namelist()
            assert all(z.read(k)==out.read(k) for k in z.namelist() if k not in changes)
    tmp.replace(path)
    print('Native preliminary TOC:',len(LABELS),'TC fields and linked destinations; actual page cache:',pages or 'awaiting layout')
def patch(path):write(path,{})
if __name__=='__main__':
    path=Path(sys.argv[1])
    pages=json.loads(Path(sys.argv[2]).read_text(encoding='utf-8'))['pages'] if len(sys.argv)>2 else {}
    if pages:assert set(pages)=={key for _,key,_ in LABELS}
    write(path,pages)
