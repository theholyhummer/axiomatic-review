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
    # The deployed Arabic layout has two body paragraphs enclosing an
    # eight-row table. Fresh and already-native layouts use plain paragraphs.
    oldtitle=by['700C6001']
    assert oldtitle.getparent() is body
    start=body.index(oldtitle)
    target=by['68CE48BF'];assert target.getparent() is body
    target_i=body.index(target);assert target_i>start
    candidates=[p for p in list(body)[start+1:target_i]
                if p.tag==W+'p' and p.find(W+'pPr/'+W+'sectPr') is not None]
    assert len(candidates)==1,('front section carrier',len(candidates))
    last=candidates[0];stop=body.index(last);assert stop>start
    expected_last=f'{0x700C6000+len(LABELS)+2:08X}'
    last.set(W14+'paraId',expected_last)
    by[expected_last]=last
    existing=list(body)[start:stop+1]
    middle=existing[1:-1]
    if len(middle)==1 and middle[0].tag==W+'tbl':
        tbl=middle[0]
        rows=tbl.findall(W+'tr')
        assert len(rows) in (len(LABELS)-2,len(LABELS)-1),('legacy table rows',len(rows))
        for i,(tr,(_,key,_)) in enumerate(zip(rows,LABELS[:-1]),3):
            cells=tr.findall(W+'tc')
            assert len(cells)==2
            ps=[list(c.iter(W+'p')) for c in cells]
            assert all(len(x)==1 for x in ps)
            assert [x[0].get(W14+'paraId') for x in ps]==[f'700C60{i:02X}',f'700C61{i:02X}']
            assert [x.get(W+'anchor') for x in ps[0][0].iter(W+'hyperlink')]==['FrontIndex'+key]
            fields=list(ps[1][0].iter(W+'fldSimple'))
            assert len(fields)==1 and fields[0].get(W+'instr').split()[1]=='FrontIndex'+key
        assert not list(tbl.iter(W+'sectPr'))
    else:
        assert all(p.tag==W+'p' for p in existing)
        ids=[p.get(W14+'paraId') for p in existing]
        fresh=[f'{0x700C6001+i:08X}' for i in range(len(LABELS)+2)]
        legacy=[f'{0x700C6001+i:08X}' for i in range(len(LABELS)+1)]
        legacy[-1]=expected_last
        assert ids in (fresh,legacy),('front native paragraphs',ids,fresh,legacy)
    assert all(not list(p.iter(W+'sectPr')) for p in existing[:-1])
    section=last.find(W+'pPr/'+W+'sectPr')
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
    # Mark the actual destinations, migrating any newly introduced destination
    # into an already deployed front index without touching paragraph text.
    used={int(x.get(W+'id')) for x in root.iter(W+'bookmarkStart')}
    next_bid=max(used,default=0)+1
    for pid,key,label in LABELS:
        p=by[pid];marks=[x for x in p.iter(W+'bookmarkStart') if x.get(W+'name')=='FrontIndex'+key]
        if not marks:
            bid=str(next_bid);next_bid+=1
            begin=E.Element(W+'bookmarkStart',{W+'id':bid,W+'name':'FrontIndex'+key})
            endmark=E.Element(W+'bookmarkEnd',{W+'id':bid})
            pp=p.find(W+'pPr');at=p.index(pp)+1 if pp is not None else 0
            p.insert(at,begin);p.append(endmark);marks=[begin]
        assert len(marks)==1,(pid,key)
        code=' TC "'+label+r'" \f F \l 1 '
        old=[x for x in p.iter(W+'instrText') if (x.text or '').strip()==code.strip()]
        if old:assert len(old)==1;continue
        f=E.fromstring(('<x '+ns+'>'+fld('begin')+instr(code)+fld('end')+'</x>').encode())
        # The TC field follows the title within the target paragraph.
        end=next(x for x in p if x.tag==W+'bookmarkEnd' and x.get(W+'id')==marks[0].get(W+'id'))
        at=p.index(end)
        for i,x in enumerate(list(f)):p.insert(at+i,x)
    return E.tostring(root,encoding='UTF-8',xml_declaration=True,standalone=True)
def write(path,pages):
    path=Path(path);tmp=path.with_suffix('.fronttoc.tmp')
    with ZipFile(path) as z:
        raw=z.read(DOC);root=E.fromstring(raw)
        # Retain a deployed native index only when it already carries every
        # current entry and destination. Older cached indexes are migrated.
        tc=[x for x in root.iter(W+'instrText')
            if (x.text or '').strip().startswith('TC "') and r'\f F' in (x.text or '')]
        names={x.get(W+'name') for x in root.iter(W+'bookmarkStart')}
        complete=(len(tc)==len(LABELS) and
                  all('FrontIndex'+key in names for _,key,_ in LABELS))
        if not pages and any((x.text or '').strip()==CODE.strip() for x in root.iter(W+'instrText')) and complete:
            print('Native preliminary TOC already present and complete; cached results retained.');return
        old=E.fromstring(raw)
        new=pack(raw,root,pages)
        r=E.fromstring(new)
        assert sum((x.text or '').strip()==CODE.strip() for x in r.iter(W+'instrText'))==1
        assert len([x for x in r.iter(W+'instrText') if (x.text or '').strip().startswith('TC "') and r'\f F' in (x.text or '')])==len(LABELS)
        assert [E.tostring(x,with_tail=False) for x in old.iter(W+'sectPr')]==[E.tostring(x,with_tail=False) for x in r.iter(W+'sectPr')]
        def outside(doc):
            return [(p.get(W14+'paraId'),txt(p)) for p in doc.iter(W+'p') if not (p.get(W14+'paraId') or '').startswith(('700C60','700C61'))]
        assert outside(old)==outside(r),'outside front index changed'
        assert not any((p.get(W14+'paraId') or '').startswith(('700C60','700C61')) for tbl in r.iter(W+'tbl') for p in tbl.iter(W+'p'))
        ids=[p.get(W14+'paraId') for p in r.iter(W+'p') if p.get(W14+'paraId')]
        assert len(ids)==len(set(ids)), 'duplicate paragraph identifier'
        def original_tables(doc):
            return [E.tostring(t,with_tail=False) for t in doc.iter(W+'tbl') if not any((p.get(W14+'paraId') or '').startswith(('700C60','700C61')) for p in t.iter(W+'p'))]
        assert original_tables(old)==original_tables(r),'unrelated table changed'
        old_starts=list(old.iter(W+'bookmarkStart'));new_starts=list(r.iter(W+'bookmarkStart'))
        old_names={x.get(W+'name') for x in old_starts};new_names={x.get(W+'name') for x in new_starts}
        required={'FrontIndex'+key for _,key,_ in LABELS}
        assert old_names<=new_names and required<=new_names
        assert new_names-old_names<=required
        old_end_ids={x.get(W+'id') for x in old.iter(W+'bookmarkEnd')}
        new_end_ids={x.get(W+'id') for x in r.iter(W+'bookmarkEnd')}
        assert old_end_ids<=new_end_ids
        for x in new_starts:
            if x.get(W+'name') in required:assert x.get(W+'id') in new_end_ids
        for tag in (W+'footnoteReference','{http://schemas.openxmlformats.org/officeDocument/2006/math}oMath'):
            assert [E.tostring(x,with_tail=False) for x in old.iter(tag)]==[E.tostring(x,with_tail=False) for x in r.iter(tag)],tag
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
