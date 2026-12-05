#!/usr/bin/env python3
"""Add chapter-specific running heads and continuous PAGE fields, preserving text."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from copy import copy
from xml.sax.saxutils import escape
import re
import xml.etree.ElementTree as ET

DOC='word/document.xml'
RELS='word/_rels/document.xml.rels'
TYPES='[Content_Types].xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
R='{http://schemas.openxmlformats.org/officeDocument/2006/relationships}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
SECT=re.compile(rb'<w:sectPr\b[^>]*>.*?</w:sectPr>',re.S)
ENDS=('700B5014','7797A281','6BD3321C','2ABCA979','05BA5ED2','7CAB0D4F','3617BD30','18BD28BE')
STARTS=('68CE48BF','40BC3025','2533AD67','2DF4A8D8','421FE9E6','3E56F3E9','7E455330')
LABELS=('', 'المقدمة وتوضيح المصطلحات', 'الباب صفر — القبليات', 'الباب الأول — الأسس والمبادئ', 'الباب الثاني — المبرهنات', 'الباب الثاني ونصف — التناقضات الناشئة عن فرض العلة', 'الملحق الجدلي — الإلزامات ومباحث النبوة', 'الباب الثالث — الأخلاق', 'الفهرس')
MARK='word/header20.xml'

def has_running(z): return MARK in z.namelist()

def paragraph_pattern(pid):
    return re.compile(rb'<w:p\b[^>]*\bw14:paraId="'+pid.encode()+rb'"[^>]*>.*?</w:p>',re.S)

def refs(index):
    h=f'rIdRunningHeader{index}'; f='rIdRunningFooterBlank' if index==0 else 'rIdRunningFooterPage'
    return ''.join(f'<w:headerReference w:type="{t}" r:id="{h}"/>' for t in ('default','even','first')).encode()+''.join(f'<w:footerReference w:type="{t}" r:id="{f}"/>' for t in ('default','even','first')).encode()

def section(base,index):
    s=re.sub(rb'<w:(?:headerReference|footerReference)\b[^>]*/>',b'',base)
    s=re.sub(rb'<w:titlePg\b[^>]*/>',b'',s)
    s=re.sub(rb'<w:type\b[^>]*/>',b'',s)
    s=s.replace(b'<w:pgSz ',b'<w:type w:val="nextPage"/><w:pgSz ',1)
    s=s.replace(b'w:footer="0"',b'w:footer="288"',1)
    s=re.sub(rb'(<w:pgNumType\b[^>]*?)\s+w:start="\d+"',rb'\1',s)
    if index==1:
        s=s.replace(b'<w:pgNumType ',b'<w:pgNumType w:start="1" w:fmt="decimal" ',1)
    p=s.index(b'>')+1
    return s[:p]+refs(index)+s[p:]

def running_document(raw):
    old=list(SECT.finditer(raw)); assert len(old)==3
    body=ET.fromstring(raw).find(W+'body'); children=list(body)
    positions={p.get(W14+'paraId'):i for i,p in enumerate(children) if p.get(W14+'paraId')}
    for end,start in zip(ENDS,STARTS): assert positions[start]==positions[end]+1,(end,start)
    base=old[1][0]
    for i,pid in enumerate(ENDS):
        pat=paragraph_pattern(pid); matches=list(pat.finditer(raw)); assert len(matches)==1,pid
        p=matches[0][0]; new=section(base,i)
        if i==0:
            assert p.count(b'<w:br w:type="page"/>')==1
            p=p.replace(b'<w:br w:type="page"/>',b'',1)
        if i==7:
            assert base in p; p=p.replace(base,new,1)
        else:
            assert b'</w:pPr>' in p and b'<w:sectPr' not in p
            p=p.replace(b'</w:pPr>',new+b'</w:pPr>',1)
        raw=raw[:matches[0].start()]+p+raw[matches[0].end():]
    assert raw.count(old[2][0])==1
    raw=raw.replace(old[2][0],section(old[2][0],8),1)
    assert len(list(SECT.finditer(raw)))==10
    return raw

def page_part(kind,label=None):
    font='<w:rFonts w:ascii="Traditional Arabic" w:hAnsi="Traditional Arabic" w:cs="Traditional Arabic" w:eastAsia="Traditional Arabic"/>'
    rpr=f'<w:rPr>{font}<w:b w:val="0"/><w:bCs w:val="0"/><w:color w:val="000000"/><w:sz w:val="24"/><w:szCs w:val="24"/>' + ('<w:rtl/>' if kind=='hdr' else '<w:rtl w:val="0"/>')+'</w:rPr>'
    prop='<w:pPr><w:spacing w:before="0" w:after="0" w:line="240" w:lineRule="auto"/><w:jc w:val="center"/></w:pPr>'
    if label:
        run=f'<w:r>{rpr}<w:t>{escape(label)}</w:t></w:r>'
    elif kind=='ftr' and label is None:
        run=f'<w:fldSimple w:instr=" PAGE "><w:r>{rpr}<w:t>1</w:t></w:r></w:fldSimple>'
    else: run=''
    return f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?><w:{kind} xmlns:w="{W[1:-1]}"><w:p>{prop}{run}</w:p></w:{kind}>'.encode()

def running_parts(rels,types):
    parts={}; links=[]; overrides=[]
    def add(name,rid,kind,data):
        path='word/'+name; parts[path]=data
        links.append(f'<Relationship Id="{rid}" Type="{R[1:-1]}/{kind}" Target="{name}"/>')
        overrides.append(f'<Override PartName="/{path}" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.{kind}+xml"/>')
    for i,label in enumerate(LABELS): add(f'header{20+i}.xml',f'rIdRunningHeader{i}','header',page_part('hdr',label))
    add('footer20.xml','rIdRunningFooterBlank','footer',page_part('ftr',''))
    add('footer21.xml','rIdRunningFooterPage','footer',page_part('ftr'))
    assert b'rIdRunningHeader' not in rels and b'/word/header20.xml' not in types
    parts[RELS]=rels.replace(b'</Relationships>',''.join(links).encode()+b'</Relationships>',1)
    parts[TYPES]=types.replace(b'</Types>',''.join(overrides).encode()+b'</Types>',1)
    return parts

def expected_changes(z):
    d=running_parts(z.read(RELS),z.read(TYPES)); d[DOC]=running_document(z.read(DOC)); return d

def verify_running(before,after):
    changes=expected_changes(before)
    assert set(after.namelist())==set(before.namelist())|set(changes)
    for k in after.namelist():
        assert after.read(k)==(changes[k] if k in changes else before.read(k)),k
        if k in changes: ET.fromstring(after.read(k))
    a,b=[ET.fromstring(z.read(DOC)) for z in (before,after)]
    def paragraphs(root): return [(p.get(W14+'paraId'),tuple(t.text or '' for t in p.iter(W+'t'))) for p in root.iter(W+'p')]
    assert paragraphs(a)==paragraphs(b)
    m='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    assert [ET.tostring(x) for x in a.iter(m+'oMath')]==[ET.tostring(x) for x in b.iter(m+'oMath')]
    secs=list(b.iter(W+'sectPr')); assert len(secs)==10
    assert ET.tostring(secs[0])==ET.tostring(next(a.iter(W+'sectPr')))
    for i,s in enumerate(secs[1:]):
        assert {x.get(R+'id') for x in s.findall(W+'headerReference')}=={f'rIdRunningHeader{i}'}
        assert {x.get(R+'id') for x in s.findall(W+'footerReference')}=={'rIdRunningFooterBlank' if i==0 else 'rIdRunningFooterPage'}
        assert s.find(W+'pgNumType').get(W+'start')==('1' if i==1 else None)
    assert ET.fromstring(after.read('word/footer21.xml')).find('.//'+W+'fldSimple').get(W+'instr').strip()=='PAGE'
    print('Verified 10 sections, blank cover and inner title, eight named running heads, continuous automatic PAGE footer starting at 1.')
    print('Preserved',len(paragraphs(b)),'paragraphs, all math objects, cover, fonts, page dimensions and all unrelated package parts.')

def patch_running(path):
    path=Path(path); assert path.name!='r2.docx'
    tmp=path.with_name(path.name+'.running-tmp')
    try:
        with ZipFile(path) as before:
            if has_running(before): return
            changes=expected_changes(before)
            with ZipFile(tmp,'w',ZIP_DEFLATED) as out:
                out.comment=before.comment
                for i in before.infolist(): out.writestr(copy(i),changes[i.filename] if i.filename in changes else before.read(i.filename))
                for k,v in changes.items():
                    if k not in before.namelist(): out.writestr(k,v)
            with ZipFile(tmp) as after:
                assert after.testzip() is None; verify_running(before,after)
        tmp.replace(path)
    finally: tmp.unlink(missing_ok=True)

if __name__=='__main__':
    import sys
    patch_running(Path(sys.argv[1]))
