#!/usr/bin/env python3
"""Final RTL index, short running rules and true Arabic introduction footnotes."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.sax.saxutils import escape
import re
import xml.etree.ElementTree as ET
from apply_front_index import ENTRIES, match_para, HEADERS

DOC='word/document.xml'
FN='word/footnotes.xml'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
FONT='<w:rFonts w:ascii="Traditional Arabic" w:hAnsi="Traditional Arabic" w:eastAsia="Traditional Arabic" w:cs="Traditional Arabic"/>'
LANG='<w:lang w:bidi="ar-SA"/>'
NOTE_PR='<w:pPr><w:pStyle w:val="FootnoteText"/><w:bidi/><w:spacing w:before="0" w:after="40" w:line="240" w:lineRule="auto"/><w:ind w:left="0" w:right="0" w:firstLine="0"/><w:jc w:val="right"/></w:pPr>'
REF_PR='<w:rPr><w:rStyle w:val="FootnoteReference"/>'+FONT+'<w:b w:val="0"/><w:bCs w:val="0"/><w:color w:val="000000"/><w:sz w:val="24"/><w:szCs w:val="24"/><w:vertAlign w:val="superscript"/><w:rtl/>'+LANG+'</w:rPr>'
NOTES=(
('220B465D','مناط الإلزام هنا جهة صلاحية المعيار للاحتجاج به، ويبحث أصل حق القبول في قبلي ٢. فلا يحمل مجرد تعين معيار داخل النسق على ثبوت حجيته.'),
('16B5E661','وأعني بالتقدم هنا التقدم في رتبة الاستناد لا التقدم الزماني في حصول المعرفة؛ إذ قد يتأخر فحص الشرط في تاريخ البحث عن استعماله.'),
('20893A6F','الاشتراك الجهوي متعلق بشرط صدق الحمل ومنشأ الانتزاع مع حفظ تعدد الجهات العينية بالعدد. راجع الوصلين ٦ و٦٫٥ في تحرير هذه الجهة.'),
('264D26FD','لاحظ أن الوحدة الظهورية تتعلق بجهة الظهور والانكشاف، ويبقى تمايز المتحققات في مرتبته العينية؛ فلكل واحد من الحكمين موضوعه وجهته.'),
('5E116A53','المفهوم من جهة دلالته، وجهة الفعلية والتحصل من جهة الحكم الوجودي، والمتحقق العيني من جهة الانطباق. وعلى هذا التمييز يبتني تعيين موضوع المحمول في القضية ٨٫٨.'),
('588433D8','وأعني بالبناء من الصفر هنا استقلال مادة الإلزام في هذا الباب عن النتائج التي يراد امتحان فرض العلة بإزائها؛ فيراجع كل فرض بحسب المسلمات والتعريفات المعتمدة في موضعه.'),
('0B2E6C93','المقصود من نسبة الأسلوب إلى Fitch صورة عرض الاشتقاق من حيث الفروض المؤقتة وإغلاقها والإحالة إلى الأسطر. أما حجية قواعد الانتقال المستعملة فمحلها بحث القبليات.'),
('49FE65F5','لاحظ الفرق بين لزوم النتيجة عن المقدمات وثبوت مادة المقدمات نفسها وجهة انطباق المحمول. وإنما يطلب في كل رتبة دليل ما يختص بها.'),
('4F8C3580','وأعني بالخلف هنا ما يبتدئ بفرض نقيض المطلوب ويقتضي فحص لوازمه. وتفصيل شروط الحصر وإبطال الفروع واسترداد الموجب في قبلي ناقص ١.'),
)
def done(raw): return b'w14:paraId="700C6103"' in raw

def tx(txt,size=18,bold=False,rtl=True):
    return ('<w:r><w:rPr>'+FONT+f'<w:b w:val="{int(bold)}"/><w:bCs w:val="{int(bold)}"/><w:color w:val="000000"/><w:sz w:val="{2*size}"/><w:szCs w:val="{2*size}"/><w:u w:val="none"/><w:rtl w:val="{int(rtl)}"/>'+LANG+'</w:rPr><w:t xml:space="preserve">'+escape(txt)+'</w:t></w:r>')
def link(key,text,size=18):
    return f'<w:hyperlink w:anchor="FrontIndex{key}" w:history="1">'+tx(text,size)+'</w:hyperlink>'
def p(pid,content,align='right',before=0,after=0,extra='',sect='',rtl=True):
    return (f'<w:p w14:paraId="{pid}" w14:textId="77777777"><w:pPr><w:pStyle w:val="Normal"/><w:keepNext w:val="0"/><w:keepLines/>'+extra+
            f'<w:bidi w:val="{int(rtl)}"/><w:snapToGrid w:val="0"/><w:spacing w:before="{before}" w:after="{after}" w:line="300" w:lineRule="auto"/><w:ind w:left="0" w:right="0" w:firstLine="0"/><w:jc w:val="{align}"/><w:outlineLvl w:val="9"/>'+sect+'</w:pPr>'+content+'</w:p>')
def cell(width,body):
    return f'<w:tc><w:tcPr><w:tcW w:w="{width}" w:type="dxa"/><w:vAlign w:val="center"/></w:tcPr>{body}</w:tc>'
def index(raw):
    note_pid=f'{0x700C6000+len(ENTRIES)+2:08X}'
    start=match_para(raw,'700C6001'); end=match_para(raw,note_pid)
    section=re.search(rb'<w:sectPr\b[^>]*>.*?</w:sectPr>',end[0],re.S)[0].decode()
    assert 'rIdRunningFooterBlank' in section
    # Retain the independent front-matter section and the exact destination bookmarks.
    title=p('700C6001',tx('الفهرس الابتدائي',26,True),'center',1000,540,'<w:pageBreakBefore/>')
    table='<w:tbl><w:tblPr><w:bidiVisual/><w:tblW w:w="9500" w:type="dxa"/><w:jc w:val="center"/><w:tblBorders>'+''.join(f'<w:{x} w:val="nil"/>' for x in ('top','left','bottom','right','insideH','insideV'))+'</w:tblBorders><w:tblLayout w:type="fixed"/><w:tblCellMar><w:top w:w="0" w:type="dxa"/><w:left w:w="60" w:type="dxa"/><w:bottom w:w="0" w:type="dxa"/><w:right w:w="60" w:type="dxa"/></w:tblCellMar></w:tblPr><w:tblGrid><w:gridCol w:w="8100"/><w:gridCol w:w="1400"/></w:tblGrid>'
    for i,(_,key,label) in enumerate(ENTRIES[:-1],3):
        number='<w:fldSimple w:instr=" PAGEREF FrontIndex'+key+' \\h " w:dirty="true">'+tx('1' if key=='Terms' else '—',18,rtl=False)+'</w:fldSimple>'
        table+='<w:tr><w:trPr><w:cantSplit/></w:trPr>'+cell(8100,p(f'700C60{i:02X}',link(key,label),'right',100,100))+cell(1400,p(f'700C61{i:02X}',number,'left',100,100,rtl=False))+'</w:tr>'
    table+='</w:tbl>'
    note=p(note_pid,tx('ملحوظة: ',15,True)+tx('يوجد ',15)+link('Detailed','الفهرس التفصيلي',15)+tx(' في نهاية الكتاب.',15),'right',480,0,sect=section)
    return raw[:start.start()]+(title+table+note).encode()+raw[end.end():]
def note_props(raw,cover=False):
    pat=rb'<w:footnotePr\b[^>]*>.*?</w:footnotePr>'
    count=0
    def f(m):
        nonlocal count
        count+=1
        if cover and count==1: return m[0]
        return m[0].replace(b'w:val="upperRoman"',b'w:val="decimal"').replace(b'w:val="beneathText"',b'w:val="pageBottom"')
    return re.sub(pat,f,raw,flags=re.S)
RUN=re.compile(rb'<w:r(?:\s[^>]*)?>.*?</w:r>',re.S)
def ref(n): return ('<w:r>'+REF_PR+f'<w:footnoteReference w:id="{n}"/></w:r>').encode()
def document(raw):
    if done(raw): return raw
    raw=index(raw)
    # Preserve the cover fragment verbatim; its empty section has no footnotes.
    raw=note_props(raw,cover=True)
    def f(m):
        r=m[0]
        mark=re.search(rb'<w:footnoteReference\b[^>]*/>',r)
        if not mark:return r
        assert len(re.findall(rb'<w:footnoteReference\b',r))==1 and b'<w:t' not in r
        return b'<w:r>'+REF_PR.encode()+mark[0]+b'</w:r>'
    raw=RUN.sub(f,raw)
    for n,(pid,_) in enumerate(NOTES,4):
        m=match_para(raw,pid); assert b'<w:footnoteReference' not in m[0]
        raw=raw[:m.end()-6]+ref(n)+raw[m.end()-6:]
    ET.fromstring(raw)
    return raw
def note_ref(): return ('<w:r>'+REF_PR+'<w:footnoteRef/></w:r>'+tx(' ',12)).encode()
def footnotes(raw):
    if b'w:id="12"' in raw:return raw
    def f(m):
        n=m[0]
        if b'w:type="separator"' in n or b'w:type="continuationSeparator"' in n:
            return re.sub(rb'(<w:p\b[^>]*>)',rb'\1'+b'<w:pPr><w:bidi/><w:spacing w:before="0" w:after="60"/><w:ind w:left="0" w:right="0"/><w:jc w:val="right"/></w:pPr>',n,count=1)
        n=RUN.sub(lambda r:b'' if b'<w:footnoteRef' in r[0] else r[0],n)
        n=re.sub(rb'<w:pPr>.*?</w:pPr>',NOTE_PR.encode(),n,flags=re.S)
        # Ensure each real note has one reference at its beginning, including note 1 and 3.
        n=n.replace(NOTE_PR.encode(),NOTE_PR.encode()+note_ref(),1)
        return n
    raw=re.sub(rb'<w:footnote\b[^>]*>.*?</w:footnote>',f,raw,flags=re.S)
    for n,(_,t) in enumerate(NOTES,4):
        note=f'<w:footnote w:id="{n}"><w:p w14:paraId="{0x700D6000+n:08X}" w14:textId="77777777">'+NOTE_PR+note_ref().decode()+tx(t,12)+'</w:p></w:footnote>'
        raw=raw.replace(b'</w:footnotes>',note.encode()+b'</w:footnotes>',1)
    return raw
def styles(raw):
    def f(m):
        st=m[0]; sid=m[1]
        if sid==b'FootnoteReference':
            return re.sub(rb'<w:rPr>.*?</w:rPr>',('<w:rPr>'+FONT+'<w:b w:val="0"/><w:bCs w:val="0"/><w:sz w:val="24"/><w:szCs w:val="24"/><w:vertAlign w:val="superscript"/><w:rtl/>'+LANG+'</w:rPr>').encode(),st,flags=re.S)
        if sid==b'FootnoteText':
            st=re.sub(rb'<w:pPr>.*?</w:pPr>',NOTE_PR.replace('<w:pStyle w:val="FootnoteText"/>','').encode(),st,flags=re.S)
            return re.sub(rb'<w:rPr>.*?</w:rPr>',('<w:rPr>'+FONT+'<w:b w:val="0"/><w:bCs w:val="0"/><w:sz w:val="24"/><w:szCs w:val="24"/><w:rtl/>'+LANG+'</w:rPr>').encode(),st,flags=re.S)
        return st
    return re.sub(rb'<w:style\b[^>]*w:styleId="(FootnoteText|FootnoteReference)"[^>]*>.*?</w:style>',f,raw,flags=re.S)
def part(k,raw):
    if k==DOC:return document(raw)
    if k==FN:return footnotes(raw)
    if k in ('word/styles.xml','word/stylesWithEffects.xml'):return styles(raw)
    if k=='word/settings.xml':
        raw=note_props(raw)
        if b'<w:updateFields' in raw:raw=re.sub(rb'<w:updateFields\b[^>]*/>',b'<w:updateFields w:val="true"/>',raw)
        else:raw=raw.replace(b'<w:compat>',b'<w:updateFields w:val="true"/><w:compat>',1)
        return raw
    if k in HEADERS:
        # Keep the title width; use a separate thin border paragraph with fixed short rule.
        if b'w:right="8504"' in raw:return raw
        assert b'w:right="3532"' in raw
        raw=re.sub(rb'<w:pBdr>.*?</w:pBdr>',b'',raw,flags=re.S)
        raw=raw.replace(b'<w:ind w:left="-720" w:right="3532" w:firstLine="720"/>',b'<w:ind w:left="0" w:right="0" w:firstLine="0"/>')
        rule=b'<w:p><w:pPr><w:pBdr><w:bottom w:val="single" w:sz="4" w:space="0" w:color="000000"/></w:pBdr><w:bidi w:val="0"/><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:ind w:left="-720" w:right="8504" w:firstLine="0"/><w:jc w:val="left"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr></w:pPr><w:r><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr><w:t xml:space="preserve"> </w:t></w:r></w:p>'
        # 11906 - 720 - 720 + 720 - 8504 = 2682 twips (4.73 cm).
        return raw.replace(b'</w:hdr>',rule+b'</w:hdr>')
    return raw
def verify(before,after):
    assert before.namelist()==after.namelist() and after.testzip() is None
    for k in before.namelist():
        assert after.read(k)==part(k,before.read(k)),k
    a,b=[ET.fromstring(z.read(DOC)) for z in (before,after)]
    def paras(r):return [(p.get(W14+'paraId'),tuple(t.text or '' for t in p.iter(W+'t'))) for p in r.iter(W+'p') if not p.get(W14+'paraId','').startswith(('700C60','700C61'))]
    assert paras(a)==paras(b)
    math='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
    assert [ET.tostring(x) for x in a.iter(math+'oMath')]==[ET.tostring(x) for x in b.iter(math+'oMath')]
    assert len(list(a.iter(W+'sectPr')))==len(list(b.iter(W+'sectPr')))==10
    fields=[f for f in b.iter(W+'fldSimple') if 'PAGEREF FrontIndex' in f.get(W+'instr','')]
    assert len(fields)==8
    bookmarks={x.get(W+'name') for x in b.iter(W+'bookmarkStart')}
    assert all(f.get(W+'instr').split()[1] in bookmarks for f in fields)
    f=ET.fromstring(after.read(FN)); ids=[n.get(W+'id') for n in f if int(n.get(W+'id'))>0]
    refs=[n.get(W+'id') for n in b.iter(W+'footnoteReference')]
    assert sorted(ids)==sorted(refs) and len(ids)==12
    for n in f:
        if int(n.get(W+'id'))>0: assert len(list(n.iter(W+'footnoteRef')))==1
    for old in ET.fromstring(before.read(FN)):
        if int(old.get(W+'id'))>0:
            new=next(x for x in f if x.get(W+'id')==old.get(W+'id'))
            assert ''.join(t.text or '' for t in old.iter(W+'t')).strip()==''.join(t.text or '' for t in new.iter(W+'t')).strip()
    body=list(b.find(W+'body')); intro=next(i for i,x in enumerate(body) if x.get(W14+'paraId')=='5502E895'); end=next(i for i,x in enumerate(body) if x.get(W14+'paraId')=='40BC3025')
    assert all(any(x.get(W14+'paraId')==pid for x in body[intro:end]) for pid,_ in NOTES)
    for k in HEADERS:
        root=ET.fromstring(after.read(k)); assert root.find('.//'+W+'u') is None
        assert root.find('.//'+W+'pBdr/'+W+'bottom') is not None
        assert any(x.get(W+'right')=='8504' for x in root.iter(W+'ind'))
    print('Verified black RTL preliminary index, eight clickable dynamic PAGEREF fields; detailed TOC preserved, update on open.')
    print('Verified eight short fixed 4.73 cm running rules and unchanged page footers.')
    print('Verified three existing footnotes preserved; nine new native introduction footnotes; right-to-left notes, right-aligned separators, decimal numbering with Arabic language, all references linked.')
    print('Verified unchanged original text and equations, ten sections, cover and unrelated ZIP parts.')
def patch(path):
    path=Path(path); assert path.name!='r2.docx'
    temp=path.with_name(path.name+'.arabic-layout-tmp')
    try:
        with ZipFile(path) as before:
            if done(before.read(DOC)):return
            with ZipFile(temp,'w') as out:
                out.comment=before.comment
                for i in before.infolist():out.writestr(copy(i),part(i.filename,before.read(i.filename)))
            with ZipFile(temp) as after:verify(before,after)
        temp.replace(path)
    finally:temp.unlink(missing_ok=True)
if __name__=='__main__':
    import sys
    patch(Path(sys.argv[1]))
