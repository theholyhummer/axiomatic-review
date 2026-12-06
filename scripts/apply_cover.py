#!/usr/bin/env python3
"""Apply the author's exact cover, preserving the rest of the Word package."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED
from copy import copy
import hashlib
import re
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
ASSET = ROOT / 'edits/cover.jpg'
DOC = 'word/document.xml'
RELS = 'word/_rels/document.xml.rels'
TYPES = '[Content_Types].xml'
MEDIA = 'word/media/new-cover.jpg'
EXPECTED_IMAGE = 'f7ff9ace98635719319b6ae8deadb0bb3f244d2d56cbb13b0e9527f40c4852fe'
PREVIOUS_IMAGE = '85bd48536de15db93256b137871194fb9b8dc85ffb84158fe13efc3f0144a330'
EXPECTED_OLD = '47b533f6ab68ec720bf834437a47c5119a64daf7268001a6085f393cfc9c5c46'
NEW = '''<w:p w14:paraId="525B613A" w14:textId="1DCFF732" w:rsidR="00413F2B" w:rsidRPr="00E44153" w:rsidRDefault="00F460C9" w:rsidP="00955BDA"><w:pPr><w:keepNext w:val="0"/><w:keepLines w:val="0"/><w:pageBreakBefore w:val="0"/><w:widowControl w:val="0"/><w:snapToGrid w:val="0"/><w:spacing w:before="0" w:after="0" w:line="20" w:lineRule="exact"/><w:jc w:val="center"/><w:rPr><w:sz w:val="2"/><w:szCs w:val="2"/></w:rPr><w:sectPr w:rsidR="00413F2B" w:rsidRPr="00E44153" w:rsidSect="00413F2B"><w:headerReference w:type="even" r:id="rId9"/><w:headerReference w:type="default" r:id="rId10"/><w:footnotePr><w:pos w:val="beneathText"/><w:numFmt w:val="upperRoman"/><w:numRestart w:val="eachPage"/></w:footnotePr><w:pgSz w:w="10004" w:h="16523"/><w:pgMar w:top="0" w:right="0" w:bottom="0" w:left="0" w:header="0" w:footer="0" w:gutter="0"/><w:pgNumType w:chapSep="emDash"/><w:cols w:space="720"/><w:titlePg/></w:sectPr></w:pPr><w:r><w:drawing><wp:anchor distT="0" distB="0" distL="0" distR="0" simplePos="0" relativeHeight="251909120" behindDoc="0" locked="0" layoutInCell="1" allowOverlap="1" wp14:anchorId="4E4AF87A" wp14:editId="6B821AA2"><wp:simplePos x="0" y="0"/><wp:positionH relativeFrom="page"><wp:posOffset>0</wp:posOffset></wp:positionH><wp:positionV relativeFrom="page"><wp:posOffset>0</wp:posOffset></wp:positionV><wp:extent cx="6352540" cy="10492105"/><wp:effectExtent l="0" t="0" r="0" b="0"/><wp:wrapNone/><wp:docPr id="1295046266" name="Book cover" descr="الوصل والفصل"/><wp:cNvGraphicFramePr><a:graphicFrameLocks xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main" noChangeAspect="1"/></wp:cNvGraphicFramePr><a:graphic xmlns:a="http://schemas.openxmlformats.org/drawingml/2006/main"><a:graphicData uri="http://schemas.openxmlformats.org/drawingml/2006/picture"><pic:pic xmlns:pic="http://schemas.openxmlformats.org/drawingml/2006/picture"><pic:nvPicPr><pic:cNvPr id="1295046266" name="Picture 1295046266"/><pic:cNvPicPr/></pic:nvPicPr><pic:blipFill><a:blip r:embed="rId11"/><a:stretch><a:fillRect/></a:stretch></pic:blipFill><pic:spPr><a:xfrm><a:off x="0" y="0"/><a:ext cx="6352540" cy="10492105"/></a:xfrm><a:prstGeom prst="rect"><a:avLst/></a:prstGeom></pic:spPr></pic:pic></a:graphicData></a:graphic></wp:anchor></w:drawing></w:r></w:p>'''.encode('utf-8')


def bounds(raw):
    start = re.search(rb'<w:p\b[^>]*w14:paraId="525B613A"[^>]*>', raw)
    end = re.search(rb'<w:p\b[^>]*w14:paraId="22DA8C88"[^>]*>', raw)
    if not start or not end or start.start() >= end.start():
        raise ValueError('Expected cover anchors missing')
    return start.start(), end.start()


def fragment(raw):
    a, b = bounds(raw)
    return raw[a:b]


def cover_xml(raw):
    a, b = bounds(raw)
    old = raw[a:b]
    if old == NEW:
        return raw
    if hashlib.sha256(old).hexdigest() != EXPECTED_OLD:
        raise ValueError('Unexpected original cover paragraph')
    revised = raw[:a] + NEW + raw[b:]
    ET.fromstring(revised)
    return revised


def restore_cover(raw, reference):
    """For the title migration's validation, recover its old XML view."""
    if fragment(raw) != NEW:
        return raw
    old = fragment(reference)
    if hashlib.sha256(old).hexdigest() != EXPECTED_OLD:
        raise ValueError('Unexpected reference cover')
    a, b = bounds(raw)
    return raw[:a] + old + raw[b:]


def image_bytes():
    data = ASSET.read_bytes()
    if hashlib.sha256(data).hexdigest() != EXPECTED_IMAGE:
        raise ValueError('Cover is not the exact supplied JPEG')
    return data


def changed_parts(z):
    rels = z.read(RELS)
    old_target = b'Target="media/image1.png"'
    new_target = b'Target="media/new-cover.jpg"'
    if rels.count(old_target) != 1:
        raise ValueError('Unexpected original image relationship')
    rels = rels.replace(old_target, new_target, 1)
    ct = z.read(TYPES)
    node = b'<Default Extension="jpg" ContentType="image/jpeg"/>'
    if b'Extension="jpg"' not in ct:
        at = ct.index(b'<Default ')
        ct = ct[:at] + node + ct[at:]
    ET.fromstring(rels)
    ET.fromstring(ct)
    return {RELS: rels, TYPES: ct, MEDIA: image_bytes()}


def verify_existing_parts(original, existing):
    from apply_type_scale import is_scaled, scale_xml
    scaled = is_scaled(existing)
    from apply_running_heads import has_running, running_parts
    if has_running(existing):
        changes = changed_parts(original) if MEDIA in existing.namelist() else {}
        parts = {k:scale_xml(k,changes.get(k,original.read(k))) if scaled else changes.get(k,original.read(k)) for k in original.namelist() if k!=DOC}
        if MEDIA in changes: parts[MEDIA]=changes[MEDIA]
        parts.update(running_parts(parts[RELS],parts[TYPES]))
        from apply_front_index import has_front, header_style
        if has_front(existing.read(DOC)):
            parts={k:header_style(k,v) for k,v in parts.items()}
        from apply_arabic_layout import done, part
        arabic_layout=done(existing.read(DOC))
        if arabic_layout: parts={k:part(k,v) for k,v in parts.items()}
        assert set(existing.namelist())==set(parts)|{DOC}
        for k,v in parts.items():
            if k==MEDIA: assert hashlib.sha256(existing.read(k)).hexdigest() in (EXPECTED_IMAGE,PREVIOUS_IMAGE)
            elif arabic_layout:
                if k in ('word/footnotes.xml','word/endnotes.xml'):
                    from normalize_arabic_parentheses import transform
                    assert transform(existing.read(k))==transform(v),k
                else:
                    assert existing.read(k)==v,k
            elif has_front(existing.read(DOC)):
                assert header_style(k,existing.read(k))==v,k
            else: assert existing.read(k)==v,k
        if MEDIA in existing.namelist(): assert fragment(existing.read(DOC))==NEW
        return
    def expected_part(k, raw):
        return scale_xml(k, raw) if scaled else raw
    if MEDIA in existing.namelist():
        changes = changed_parts(original)
        assert set(existing.namelist()) == set(original.namelist()) | {MEDIA}
        for k in existing.namelist():
            if k == MEDIA:
                assert hashlib.sha256(existing.read(k)).hexdigest() in (EXPECTED_IMAGE, PREVIOUS_IMAGE), k
            elif k != DOC:
                assert existing.read(k) == expected_part(k, changes[k] if k in changes else original.read(k)), k
        assert fragment(existing.read(DOC)) == NEW
    else:
        assert existing.namelist() == original.namelist()
        assert all(existing.read(k) == expected_part(k, original.read(k)) for k in original.namelist() if k != DOC)


def patch_cover(path):
    path = Path(path)
    staging = path.with_name(path.name + '.cover-tmp')
    if path.resolve() == (ROOT / 'source/r2.docx').resolve():
        raise ValueError('The original must never be changed')
    try:
        with ZipFile(path) as old:
            raw = old.read(DOC)
            already_covered = MEDIA in old.namelist()
            if already_covered:
                assert fragment(raw) == NEW
                current = image_bytes()
                previous = old.read(MEDIA)
                if previous == current:
                    return
                assert hashlib.sha256(previous).hexdigest() == PREVIOUS_IMAGE
                changes = {MEDIA: current}
            else:
                changes = changed_parts(old)
                changes[DOC] = cover_xml(raw)
                assert restore_cover(changes[DOC], raw) == raw
            with ZipFile(staging, 'w', ZIP_DEFLATED) as out:
                out.comment = old.comment
                for info in old.infolist():
                    out.writestr(copy(info), changes[info.filename] if info.filename in changes else old.read(info.filename))
                if not already_covered:
                    out.writestr(MEDIA, changes[MEDIA])
            with ZipFile(staging) as new:
                assert new.testzip() is None
                assert set(new.namelist()) == set(old.namelist()) | {MEDIA}
                for k in new.namelist():
                    assert new.read(k) == (changes[k] if k in changes else old.read(k)), k
                if already_covered:
                    assert new.read(DOC) == raw
                else:
                    assert restore_cover(new.read(DOC), raw) == raw
        staging.replace(path)
        print('Verified exact JPEG SHA256:', EXPECTED_IMAGE)
        print('Verified full-page cover: 10004 x 16523 twips, zero margins, exact 976:1612 aspect ratio.')
        print('All non-cover document XML and unrelated package parts preserved byte-for-byte.')
    finally:
        staging.unlink(missing_ok=True)


if __name__ == '__main__':
    import sys
    patch_cover(Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / 'edits/r2-reviewed.docx')
