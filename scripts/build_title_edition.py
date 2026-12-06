#!/usr/bin/env python3
"""Generate the editable inner title page in the reviewed manuscript without moving source anchors."""
from pathlib import Path
from zipfile import ZipFile
from copy import copy
from xml.etree import ElementTree as ET
from xml.sax.saxutils import escape
import hashlib
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'edits/r2-reviewed.docx'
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

def para(text, font, size, alignment='center', rtl=True, after=0, before=0, new_page=False, italic=False):
    page = '<w:pageBreakBefore/>' if new_page else ''
    # Explicit paragraph/run properties override manuscript theme and direction.
    bidi = '<w:bidi w:val="1"/>' if rtl and alignment=='center' else '<w:bidi w:val="0"/>'
    direction = '<w:rtl w:val="1"/>' if rtl else '<w:rtl w:val="0"/>'
    italics = '<w:i/><w:iCs/>' if italic else '<w:i w:val="0"/><w:iCs w:val="0"/>'
    fonts = ''.join(' w:'+k+'="'+font+'"' for k in ('ascii','hAnsi','cs','eastAsia'))
    return (f'<w:p><w:pPr><w:pStyle w:val="Normal"/><w:keepNext w:val="0"/>'
            f'<w:keepLines/>{page}{bidi}<w:spacing w:before="{before}" w:after="{after}" w:line="252" w:lineRule="auto"/>'
            f'<w:ind w:left="0" w:right="0" w:firstLine="0"/><w:jc w:val="{alignment}"/><w:outlineLvl w:val="9"/></w:pPr>'
            f'<w:r><w:rPr><w:rFonts{fonts}/><w:b w:val="0"/><w:bCs w:val="0"/>{italics}<w:color w:val="000000"/>'
            f'<w:sz w:val="{size*2}"/><w:szCs w:val="{size*2}"/>{direction}</w:rPr>'
            f'<w:t xml:space="preserve">{escape(text)}</w:t></w:r></w:p>')

def cell(width, p):
    return f'<w:tc><w:tcPr><w:tcW w:type="dxa" w:w="{width}"/><w:vAlign w:val="center"/></w:tcPr>{p}</w:tc>'

def rtl_list_marker(roman):
    # Keep the Latin numeral LTR but put its separator on the text-facing
    # (left) side of the numeral in this right-to-left list.
    assert roman.endswith('.')
    # Plain ASCII in an explicitly LTR paragraph: Word must never receive
    # Unicode isolate controls, which can display as boxes and wrap the cell.
    return '.' + roman[:-1]

def title_page(start_new_page, end_new_page, available_width, available_height, *, old_markers=False, isolated_markers=False, epigraph=True, legacy_fonts=False):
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
    p += para('المنظومة في المعرفة والوجود والأخلاق','Qahiri',20,after=80)
    p += para('Systema axiomaticum','EB Garamond',13,rtl=False,after=360,italic=True)
    borders = ''.join(f'<w:{k} w:val="nil"/>' for k in ('top','left','bottom','right','insideH','insideV'))
    margins = ''.join(f'<w:{k} w:w="{v}" w:type="dxa"/>' for k,v in [('top',0),('bottom',0),('left',30),('right',30)])
    p += (f'<w:tbl><w:tblPr><w:bidiVisual w:val="0"/><w:tblW w:w="{w1+w2}" w:type="dxa"/>'
          f'<w:jc w:val="center"/><w:tblBorders>{borders}</w:tblBorders><w:tblLayout w:type="fixed"/>'
          f'<w:tblCellMar>{margins}</w:tblCellMar></w:tblPr><w:tblGrid><w:gridCol w:w="{w1}"/><w:gridCol w:w="{w2}"/></w:tblGrid>')
    for roman,label in TITLES:
        marker = roman if old_markers else rtl_list_marker(roman)
        if isolated_markers:
            marker = '\u2066' + rtl_list_marker(roman) + '\u2069'
        p += '<w:tr><w:trPr><w:cantSplit/></w:trPr>'+cell(w1,para(label,'Amiri' if legacy_fonts or roman=='VI.' else 'Traditional Arabic',body_size,'right',after=60))+cell(w2,para(marker,'EB Garamond',16,'right',False,after=60))+'</w:tr>'
    p += '</w:tbl>'
    if epigraph:
        p += para("„Weil die systematische Einheit dasjenige ist, was gemeine Erkenntnis allererst zur Wissenschaft, d. i. aus einem bloßen Aggregat derselben ein System macht, …“",'EB Garamond',13,rtl=False,before=520,after=140,italic=True)
        p += para("«لأن الوحدة النسقية هي التي ترتقي بالمعرفة العادية إلى مرتبة العلم، أي تجعل من مجرد تجمعها سيستمًا…»",'Amiri' if legacy_fonts else 'Traditional Arabic',14,after=120)
        p += para("Immanuel Kant — Kritik der reinen Vernunft, A 832 / B 860",'EB Garamond',11,rtl=False)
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

def add_title_to_review(raw, *, legacy=False, old_markers=False, isolated_markers=False, epigraph=True, legacy_fonts=False):
    """Insert exactly one title page; source proof text and identifiers are untouched."""
    from apply_verified_edits import source_paragraphs
    # The dimensions and breaks were verified on the preserved manuscript in
    # review/title-edition-verification.txt. Keep them independent of its ledger.
    if b'w14:paraId="525B613A"' not in raw:
        return raw  # non-book fixtures
    root = ET.fromstring(raw)
    body = root.find(W+'body')
    children = list(body)
    ix = next(i for i,p in enumerate(children) if p.get(W14+'paraId')==ANCHOR)
    assert ix == 2, ('Unexpected cover/first heading layout',ix)
    assert children[0].get(W14+'paraId')=='525B613A'
    assert children[1].get(W14+'paraId')=='22DA8C88'
    assert ''.join(t.text or '' for t in children[ix].iter(W+'t')).startswith('توضيح المصطلحات')
    # The cover already occupies page 1 and leaves page 2 available in Word.
    # Starting another page here leaves page 2 empty. Retain only the trailing
    # break so the original first heading begins on the following page.
    addition,count = title_page(legacy,True,10466,15398,old_markers=old_markers,isolated_markers=isolated_markers,epigraph=epigraph,legacy_fonts=legacy_fonts)
    ids={f'{0x700B5000+i:08X}' for i in range(1,count+1)}
    assert not source_paragraphs(raw,ids)
    offset=source_paragraphs(raw,{ANCHOR})[ANCHOR].start
    result=raw[:offset]+addition+raw[offset:]
    assert result[:offset]+result[offset+len(addition):]==raw
    assert len(source_paragraphs(result,ids))==count
    ET.fromstring(result)
    return result

def main():
    """One-time migration, and reproducible refreshes from the original ledger."""
    # The deployed reviewed Word can be newer than the historical title migration
    # because the explanatory/preliminaries pipeline preserves and extends it.
    # If the full-page cover structure is already deployed, a cover refresh must
    # be strictly local: replace only the embedded JPEG and preserve every other
    # package part byte-for-byte.
    from apply_cover import MEDIA, NEW as COVER_XML, fragment as cover_fragment, PREVIOUS_IMAGE, EXPECTED_IMAGE, patch_cover
    if SOURCE.exists():
        with ZipFile(SOURCE) as deployed:
            if MEDIA in deployed.namelist() and cover_fragment(deployed.read(DOC)) == COVER_XML:
                current_cover = hashlib.sha256(deployed.read(MEDIA)).hexdigest()
                if current_cover in (PREVIOUS_IMAGE, EXPECTED_IMAGE):
                    before = {k: hashlib.sha256(deployed.read(k)).hexdigest() for k in deployed.namelist() if k != MEDIA}
                    before_names = deployed.namelist()
                    patch_cover(SOURCE)
                    with ZipFile(SOURCE) as refreshed:
                        assert refreshed.namelist() == before_names
                        assert hashlib.sha256(refreshed.read(MEDIA)).hexdigest() == EXPECTED_IMAGE
                        assert all(hashlib.sha256(refreshed.read(k)).hexdigest() == v for k,v in before.items())
                    print('Verified cover-only refresh on deployed reviewed Word; all non-cover parts preserved byte-for-byte.')
                    print('Review SHA256:',hashlib.sha256(SOURCE.read_bytes()).hexdigest())
                    return
    from apply_verified_edits import apply_edits
    import json
    from normalize_proof_prose import normalize_proof_prose
    source = ROOT/'source/r2.docx'
    assert hashlib.sha256(source.read_bytes()).hexdigest() == '326899c9f7ae7e29626873a8daceaca2f9f4600cb5141f373e23a992204ffd02'
    edits=json.loads((ROOT/'edits/approved.json').read_text(encoding='utf-8'))
    with ZipFile(source) as original, ZipFile(SOURCE) as existing:
        raw=original.read(DOC)
        prior=apply_edits(raw,edits,include_title=False)
        revised=apply_edits(raw,edits)
        from apply_cover import MEDIA, cover_xml, restore_cover, verify_existing_parts
        from apply_type_scale import is_scaled, scale_xml
        old=restore_cover(existing.read(DOC), prior)
        if is_scaled(existing):
            expected_scaled = scale_xml(DOC, cover_xml(revised) if MEDIA in existing.namelist() else revised)
            from apply_running_heads import has_running, running_document
            if has_running(existing): expected_scaled=running_document(expected_scaled)
            from apply_front_index import has_front, front_document
            if has_front(existing.read(DOC)): expected_scaled=front_document(expected_scaled)
            from apply_arabic_layout import done, document
            if done(existing.read(DOC)): expected_scaled=document(expected_scaled)
            from normalize_arabic_parentheses import transform
            assert transform(existing.read(DOC))==transform(expected_scaled), 'Unexpected scaled manuscript'
            old=revised
        legacy = add_title_to_review(prior, legacy=True)
        previous = add_title_to_review(prior, old_markers=True)
        previous_legacy = add_title_to_review(prior, legacy=True, old_markers=True)
        isolated_previous = add_title_to_review(prior, isolated_markers=True)
        before_epigraph = add_title_to_review(prior, epigraph=False)
        previous_fonts = add_title_to_review(prior, legacy_fonts=True)
        assert old in (prior,legacy,previous,previous_legacy,isolated_previous,before_epigraph,previous_fonts,revised), 'Prior review differs from approved ledger'
        # Verify that the six title markers are the only changes from the
        # immediately preceding publication. Never replace text in the body.
        previous_page,_ = title_page(False,True,10466,15398,old_markers=True)
        current_page,_ = title_page(False,True,10466,15398)
        expected_page = previous_page
        for roman,_ in TITLES:
            prefix = b'<w:t xml:space="preserve">'
            old_marker = prefix + roman.encode('utf-8') + b'</w:t>'
            new_marker = prefix + rtl_list_marker(roman).encode('utf-8') + b'</w:t>'
            assert expected_page.count(old_marker)==1
            expected_page = expected_page.replace(old_marker,new_marker,1)
        assert expected_page == current_page
        assert previous.count(previous_page)==1
        assert revised == previous.replace(previous_page,current_page,1)
        isolated_page,_ = title_page(False,True,10466,15398,isolated_markers=True)
        cleaned = isolated_page
        for roman,_ in TITLES:
            bad = ('\u2066' + rtl_list_marker(roman) + '\u2069').encode('utf-8')
            assert cleaned.count(bad)==1
            cleaned = cleaned.replace(bad,rtl_list_marker(roman).encode('ascii'),1)
        assert cleaned == current_page
        assert revised == isolated_previous.replace(isolated_page,current_page,1)
        # Verify that the epigraph is the only content addition, and that
        # the prior page-break paragraph alone receives its new ordinal ID.
        before_page,_ = title_page(False,True,10466,15398,epigraph=False)
        epigraph_root = ET.fromstring(b'<root xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml">'+current_page+b'</root>')
        previous_root = ET.fromstring(b'<root xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml">'+before_page+b'</root>')
        added = list(epigraph_root)[-4:-1]
        assert len(added)==3
        expected = ["„Weil die systematische Einheit dasjenige ist, was gemeine Erkenntnis allererst zur Wissenschaft, d. i. aus einem bloßen Aggregat derselben ein System macht, …“","«لأن الوحدة النسقية هي التي ترتقي بالمعرفة العادية إلى مرتبة العلم، أي تجعل من مجرد تجمعها سيستمًا…»","Immanuel Kant — Kritik der reinen Vernunft, A 832 / B 860"]
        assert [''.join(t.text or '' for t in p.iter(W+'t')) for p in added] == expected
        for p in added: epigraph_root.remove(p)
        list(epigraph_root)[-1].set(W14+'paraId',list(previous_root)[-1].get(W14+'paraId'))
        assert ET.tostring(epigraph_root)==ET.tostring(previous_root)
        assert before_epigraph.count(before_page)==1
        assert revised==before_epigraph.replace(before_page,current_page,1)
        for control in range(0x2066,0x206A):
            assert chr(control).encode('utf-8') not in current_page
        title_root = ET.fromstring(b'<root xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml">'+current_page+b'</root>')
        old_font_page,_ = title_page(False,True,10466,15398,legacy_fonts=True)
        font_root = ET.fromstring(b'<root xmlns:w="http://schemas.openxmlformats.org/wordprocessingml/2006/main" xmlns:w14="http://schemas.microsoft.com/office/word/2010/wordml">'+old_font_page+b'</root>')
        changed = 0
        targets = {label for _,label in TITLES[:5]}
        targets.add(expected[1])
        for pp in font_root.iter(W+'p'):
            if ''.join(t.text or '' for t in pp.iter(W+'t')) in targets:
                for ff in pp.iter(W+'rFonts'):
                    for key in ('ascii','hAnsi','cs','eastAsia'):
                        assert ff.get(W+key)=='Amiri'
                        ff.set(W+key,'Traditional Arabic')
                    changed += 1
        assert changed == 6
        assert ET.tostring(font_root)==ET.tostring(title_root)
        assert previous_fonts.count(old_font_page)==1
        assert revised==previous_fonts.replace(old_font_page,current_page,1)
        print('Verified Traditional Arabic in five Arabic list labels and Arabic epigraph; all other XML unchanged.')
        for row,(roman,label) in zip(title_root.iter(W+'tr'),TITLES,strict=True):
            marker_p = row.findall(W+'tc')[1].find(W+'p')
            assert ''.join(t.text or '' for t in marker_p.iter(W+'t')) == rtl_list_marker(roman)
            assert marker_p.find(W+'pPr/'+W+'bidi').get(W+'val')=='0'
            assert marker_p.find(W+'r/'+W+'rPr/'+W+'rtl').get(W+'val')=='0'
        # The pagination migration removes exactly the extra leading break.
        # No other text, formatting, or source anchor may change.
        assert revised == legacy.replace(b'<w:keepNext w:val="0"/><w:pageBreakBefore/><w:spacing w:before="0" w:after="0" w:line="2720"', b'<w:keepNext w:val="0"/><w:spacing w:before="0" w:after="0" w:line="2720"', 1), 'Unexpected title migration difference'
        assert revised==add_title_to_review(prior)
        assert normalize_proof_prose(revised)==revised, 'Proof prose normalization changed the title edition'
        verify_existing_parts(original, existing)
        staging=SOURCE.with_suffix('.tmp')
        with ZipFile(staging,'w') as out:
            out.comment=original.comment
            for info in original.infolist():
                out.writestr(copy(info),revised if info.filename==DOC else original.read(info.filename))
        with ZipFile(staging) as out:
            assert out.testzip() is None
            assert out.namelist()==original.namelist()
            assert all(out.read(k)==original.read(k) for k in original.namelist() if k!=DOC)
            assert out.read(DOC)==revised
        old_root=ET.fromstring(prior)
        new_root=ET.fromstring(revised)
        m='{http://schemas.openxmlformats.org/officeDocument/2006/math}'
        assert [ET.tostring(x) for x in old_root.iter(m+'oMath')]==[ET.tostring(x) for x in new_root.iter(m+'oMath')]
        print('Preserved original review paragraphs:',sum(1 for x in old_root.iter(W+'p')))
        print('Removed redundant leading title page break; preserved trailing page break.')
        print('Verified six plain ASCII Roman numerals with left-side separators and explicit LTR; removed all isolate controls from title.')
        print('Verified German Kant epigraph, Arabic translation using manuscript term سيستم, and reference; only title page changed.')
        print('Inserted title paragraphs:',sum(1 for x in new_root.iter(W+'p'))-sum(1 for x in old_root.iter(W+'p')))
        print('Preserved math objects:',sum(1 for x in old_root.iter(m+'oMath')))
    from apply_cover import ASSET, patch_cover
    if ASSET.exists():
        patch_cover(staging)
    from apply_type_scale import patch_typography
    patch_typography(staging)
    from apply_running_heads import patch_running
    patch_running(staging)
    from apply_front_index import patch_front
    patch_front(staging)
    from apply_arabic_layout import patch
    patch(staging)
    from normalize_arabic_parentheses import patch as patch_parentheses
    patch_parentheses(staging)
    staging.replace(SOURCE)
    print('Integrated title into edits/r2-reviewed.docx; sole reviewed Word output.')
    print('Review SHA256:',hashlib.sha256(SOURCE.read_bytes()).hexdigest())

if __name__=='__main__':
    main()
