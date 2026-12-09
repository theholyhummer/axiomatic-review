#!/usr/bin/env python3
"""Apply the author's +2 pt book-wide type scale exactly once, retaining cover and content."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
import re
import xml.etree.ElementTree as ET

DOC = 'word/document.xml'
STYLES = 'word/styles.xml'
W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14 = '{http://schemas.microsoft.com/office/word/2010/wordml}'
SIZE = re.compile(rb'(<w:sz(?:Cs)?\b[^>]*?\bw:val=")(\d+)(")')
ETHICS = re.compile(rb'<w:p\b[^>]*\bw14:paraId="700B500F"[^>]*>.*?</w:p>', re.S)
FONTS = re.compile(rb'(<w:rFonts\b[^>]*?)\s*/>')

def eligible(name):
    return name in (DOC, STYLES, 'word/stylesWithEffects.xml', 'word/numbering.xml', 'word/footnotes.xml', 'word/endnotes.xml', 'word/comments.xml', 'word/glossary/document.xml', 'word/glossary/styles.xml') or re.fullmatch(r'word/(?:header|footer)\d+\.xml', name) is not None

def scale_xml(name, data):
    if not eligible(name):
        return data
    def size(m):
        n=int(m[2])
        # One-point invisible layout and separator marks retain their exact size.
        return m[0] if n==2 else m[1]+str(n+4).encode('ascii')+m[3]
    result=SIZE.sub(size, data)
    if name==DOC:
        def ethics(m):
            s=m[0]
            assert 'الأخلاق (الباب 3)'.encode('utf-8') in s
            return FONTS.sub(lambda f: f[0].replace(b'="Amiri"', b'="Traditional Arabic"'),s)
        result=ETHICS.sub(ethics,result)
    return result

def normal_size(z):
    root=ET.fromstring(z.read(STYLES))
    normal=next(x for x in root.findall(W+'style') if x.get(W+'styleId')=='Normal')
    return tuple(int(normal.find(W+'rPr/'+W+tag).get(W+'val')) for tag in ('sz','szCs'))

def is_scaled(z):
    return normal_size(z)==(28,28)

def verify_parts(before, after):
    assert before.namelist()==after.namelist()
    assert normal_size(before)==(24,24) and is_scaled(after)
    count=0
    for k in before.namelist():
        old=before.read(k); new=after.read(k)
        assert new==scale_xml(k,old),k
        if old==new: continue
        ET.fromstring(new)
        a=SIZE.findall(old); b=SIZE.findall(new)
        assert len(a)==len(b),k
        assert all(int(y[1])==int(x[1])+(0 if int(x[1])==2 else 4) for x,y in zip(a,b)),k
        count += sum(int(x[1])!=2 for x in a)
    oldroot=ET.fromstring(before.read(DOC)); root=ET.fromstring(after.read(DOC))
    def para_text(r):
        return [(p.get(W14+'paraId'),tuple(t.text or '' for t in p.iter(W+'t'))) for p in r.iter(W+'p')]
    assert para_text(oldroot)==para_text(root)
    m='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    def math_content(r):
        return [tuple(t.text or '' for t in o.iter(m+'t')) for o in r.iter(m+'oMath')]
    assert math_content(oldroot)==math_content(root)
    labels=[p for p in root.iter(W+'p') if p.get(W14+'paraId') in {f'700B50{i:02X}' for i in (5,7,9,11,13,15)}]
    assert len(labels)==6
    for p in labels:
        f=p.find(W+'r/'+W+'rPr/'+W+'rFonts')
        assert all(f.get(W+k)=='Traditional Arabic' for k in ('ascii','hAnsi','cs','eastAsia'))
        assert p.find(W+'r/'+W+'rPr/'+W+'szCs').get(W+'val')=='38'
    print('Verified +2 pt in',count,'font size attributes, Normal 12 -> 14 pt.')
    print('Verified six title labels: Traditional Arabic 19 pt; preserved other fonts, all paragraph IDs, text, equations, images and page dimensions.')
    print('Preserved paragraphs:',len(para_text(root)),'equations:',len(math_content(root)))

def patch_typography(path):
    path=Path(path)
    assert path.name!='r2.docx', 'Original is immutable'
    temp=path.with_name(path.name+'.type-tmp')
    try:
        with ZipFile(path) as before:
            if is_scaled(before):
                print('Type scale already applied; unchanged.')
                return
            assert normal_size(before)==(24,24), 'Unexpected baseline type scale'
            with ZipFile(temp,'w') as out:
                out.comment=before.comment
                for info in before.infolist():
                    out.writestr(copy(info),scale_xml(info.filename,before.read(info.filename)))
            with ZipFile(temp) as after:
                assert after.testzip() is None
                verify_parts(before,after)
        temp.replace(path)
    finally:
        temp.unlink(missing_ok=True)

if __name__=='__main__':
    import sys
    patch_typography(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'edits/r2-reviewed.docx')
