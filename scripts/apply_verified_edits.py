#!/usr/bin/env python3
"""Apply explicitly approved Word edits by source paragraph ID."""

import argparse
import hashlib
import json
import os
import re
import tempfile
from copy import copy
from dataclasses import dataclass, field
from pathlib import Path
from xml.parsers import expat
from xml.sax.saxutils import escape
from zipfile import ZipFile


DOCUMENT = 'word/document.xml'
WORD = 'http://schemas.openxmlformats.org/wordprocessingml/2006/main '
PARA_ID = 'http://schemas.microsoft.com/office/word/2010/wordml paraId'


@dataclass
class Paragraph:
    ordinal: int
    start: int
    stop: int = 0
    runs: list[tuple[int, int]] = field(default_factory=list)


def source_paragraphs(xml, selected):
    parser = expat.ParserCreate(namespace_separator=' ')
    element_stack = []
    paragraph_stack = []
    by_paragraph = {}
    ordinal = 0

    def start(tag, attributes):
        nonlocal ordinal
        element_stack.append((tag, parser.CurrentByteIndex))
        if tag != WORD + 'p':
            return
        ordinal += 1
        native_id = attributes.get(PARA_ID)
        paragraph_stack.append(native_id)
        if native_id in selected:
            if native_id in by_paragraph:
                raise ValueError(f'Duplicate source paragraph ID {native_id}')
            by_paragraph[native_id] = Paragraph(ordinal, parser.CurrentByteIndex)

    def end(tag):
        _, offset = element_stack.pop()
        if tag == WORD + 'p':
            native_id = paragraph_stack.pop()
            if native_id in selected:
                closing = parser.CurrentByteIndex
                if not xml.startswith(b'</w:p>', closing):
                    raise ValueError(f'Unexpected ending for source paragraph {native_id}')
                by_paragraph[native_id].stop = closing + len(b'</w:p>')
        if tag != WORD + 't' or not paragraph_stack:
            return
        native_id = paragraph_stack[-1]
        if native_id not in selected:
            return
        values_start = xml.index(b'>', offset) + 1
        values_end = parser.CurrentByteIndex
        by_paragraph[native_id].runs.append((values_start, values_end))

    parser.StartElementHandler = start
    parser.EndElementHandler = end
    parser.Parse(xml, True)
    return by_paragraph


def inserted_paragraph(xml, template, insertion):
    native_id = insertion['para_id']
    if not re.fullmatch('[0-7][0-9A-F]{7}', native_id):
        raise ValueError(f'Invalid inserted paragraph ID {native_id}')
    prefix = xml[template.start:template.runs[0][0]]
    if not re.fullmatch(
        rb'<w:p\s[^>]+>(<w:pPr>.*?</w:pPr>)?<w:r(?:\s[^>]*)?>'
        rb'(<w:rPr>.*?</w:rPr>)?<w:t(?:\s[^>]*)?>',
        prefix, re.DOTALL,
    ) or b'<w:sectPr' in prefix:
        raise ValueError('Paragraph insertion requires a plain text formatting template')
    head = prefix.rsplit(b'<w:t', 1)[0]
    head = re.sub(rb'w14:paraId="[0-9A-F]{8}"', b'w14:paraId="' + native_id.encode() + b'"', head)
    head = re.sub(rb'w14:textId="[0-9A-F]{8}"', b'w14:textId="77777777"', head)
    run_start = re.search(rb'<w:r(?=[\s>])', head).start()
    paragraph = [head[:run_start]]
    if ('text' in insertion) == ('parts' in insertion):
        raise ValueError('An insertion needs either text or a sequence of text and math parts')
    if 'text' in insertion:
        if not isinstance(insertion['text'], str):
            raise ValueError(f'Expected text in inserted paragraph {native_id}')
        parts = [insertion['text']]
    else:
        parts = insertion['parts']
        if not isinstance(parts, list) or not parts:
            raise ValueError(f'Expected inline content in inserted paragraph {native_id}')
    for part in parts:
        if isinstance(part, str):
            paragraph.extend((head[run_start:], b'<w:t xml:space="preserve">',
                              escape(part).encode('utf-8'), b'</w:t></w:r>'))
        elif (isinstance(part, dict) and set(part) == {'math'}
              and isinstance(part['math'], str) and part['math'].strip()):
            paragraph.extend((
                b'<m:oMath xmlns:m="http://schemas.openxmlformats.org/officeDocument/2006/math">'
                b'<m:r><m:rPr><m:sty m:val="p"/></m:rPr><w:rPr>'
                b'<w:rFonts w:ascii="Cambria Math" w:hAnsi="Cambria Math"/>'
                b'<w:rtl w:val="0"/></w:rPr><m:t xml:space="preserve">',
                escape(part['math']).encode('utf-8'), b'</m:t></m:r></m:oMath>',
            ))
        else:
            raise ValueError(f'Invalid inline content in inserted paragraph {native_id}')
    paragraph.append(b'</w:p>')
    return b''.join(paragraph)


def paragraph_insertions(edit):
    insertion = edit.get('insert_after', [])
    return insertion if isinstance(insertion, list) else [insertion]


def set_paragraph_styles(xml, styles):
    if not styles:
        return xml
    anchors = source_paragraphs(xml, set(styles))
    if anchors.keys() != styles.keys():
        raise ValueError('Missing paragraph style anchor')
    changes = []
    for pid, style in styles.items():
        if style != 'Heading3':
            raise ValueError('Unsupported original-title paragraph style')
        anchor = anchors[pid]
        block = xml[anchor.start:anchor.stop]
        opening = re.match(rb'<w:p(?=[\s>])[^>]*>', block)
        assert opening
        at = opening.end()
        prop = re.match(rb'<w:pPr(?:\s[^>]*)?(?:/>|>.*?</w:pPr>)', block[at:], re.S)
        tag = b'<w:pStyle w:val="Heading3"/>'
        if prop is None:
            replacement = block[:at] + b'<w:pPr>' + tag + b'</w:pPr>' + block[at:]
        else:
            old = prop.group()
            if old.endswith(b'/>') and b'</w:pPr>' not in old:
                new = b'<w:pPr>' + tag + b'</w:pPr>'
            else:
                inside = old[old.index(b'>')+1:-len(b'</w:pPr>')]
                inside = re.sub(rb'<w:(?:pStyle|outlineLvl)(?=[\s/>])[^>]*/>', b'', inside)
                new = b'<w:pPr>' + tag + inside + b'</w:pPr>'
            replacement = block[:at] + new + block[at+len(old):]
        changes.append((anchor.start, anchor.stop, replacement))
    result, end = [], 0
    for start, stop, replacement in sorted(changes):
        assert start >= end
        result.extend((xml[end:start], replacement))
        end = stop
    return b''.join([*result, xml[end:]])


def apply_edits(xml, edits, *, include_title=True):
    native_ids = {edit['para_id'] for edit in edits}
    inserted_ids = [p['para_id'] for edit in edits for p in paragraph_insertions(edit)]
    source = source_paragraphs(xml, native_ids | set(inserted_ids))
    if len(set(inserted_ids)) != len(inserted_ids) or source.keys() & set(inserted_ids):
        raise ValueError('Inserted paragraph IDs must be unique')
    changes = []
    removed_ids = set()
    for edit in edits:
        if edit['status'] != 'approved' or not all(edit.get(field) for field in (
            'evidence', 'inference_effect', 'dependent_review', 'locator',
        )):
            raise ValueError('Only evidenced and approved edits may be applied')
        paragraph = source[edit['para_id']]
        if edit['locator'] != f'document:{paragraph.ordinal:05d}':
            raise ValueError(f"Source anchor does not match {edit['locator']}")
        if 'remove_paragraph_sha256' in edit:
            raw = xml[paragraph.start:paragraph.stop]
            if hashlib.sha256(raw).hexdigest() != edit['remove_paragraph_sha256']:
                raise ValueError(f"Unexpected paragraph to remove at {edit['locator']}")
            if edit['runs'] or 'insert_after' in edit:
                raise ValueError('A removed paragraph cannot also be edited')
            changes.append((paragraph.start, paragraph.stop, b''))
            removed_ids.add(edit['para_id'])
            continue
        if 'insert_after' in edit:
            insertion = b''.join(inserted_paragraph(xml, paragraph, p) for p in paragraph_insertions(edit))
            changes.append((paragraph.stop, paragraph.stop, insertion))
        for change in edit['runs']:
            index = change['run']
            if index < 1:
                raise ValueError('Text run numbers begin at 1')
            start, end = paragraph.runs[index - 1]
            original = escape(change['old']).encode('utf-8')
            replacement = escape(change['new']).encode('utf-8')
            if start >= end or xml[start:end] != original or original == replacement:
                raise ValueError(f"Unexpected text in {edit['locator']} run {index}")
            changes.append((start, end, replacement))

    end = 0
    pieces = []
    for start, stop, replacement in sorted(changes):
        if start < end:
            raise ValueError('Overlapping approved edits')
        pieces.extend((xml[end:start], replacement))
        end = stop
    edited = b''.join([*pieces, xml[end:]])
    expected = (native_ids - removed_ids) | set(inserted_ids)
    if source_paragraphs(edited, expected | removed_ids).keys() != expected:
        raise ValueError('Unexpected edited paragraph IDs')
    styles = {}
    for edit in edits:
        if 'paragraph_style' in edit:
            styles[edit['para_id']] = edit['paragraph_style']
        for insertion in paragraph_insertions(edit):
            if 'paragraph_style' in insertion:
                styles[insertion['para_id']] = insertion['paragraph_style']
    edited = set_paragraph_styles(edited, styles)
    if any(edit.get('formatting_policy') == 'regular-proof-prose-v1' for edit in edits):
        from normalize_proof_prose import normalize_proof_prose
        edited = normalize_proof_prose(edited)
    if include_title:
        from build_title_edition import add_title_to_review
        edited = add_title_to_review(edited)
    from normalize_arabic_parentheses import transform
    return transform(edited)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source', type=Path)
    cli.add_argument('edits', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--sha256', required=True)
    options = cli.parse_args()
    if not re.fullmatch('[0-9a-f]{64}', options.sha256):
        cli.error('--sha256 must be a lowercase SHA-256 hex digest')
    if options.source.resolve() == options.output.resolve():
        cli.error('Outputs must be separate from the original')
    if options.edits.resolve() == options.output.resolve():
        cli.error('Output must be separate from the approved edit manifest')
    if hashlib.sha256(options.source.read_bytes()).hexdigest() != options.sha256:
        cli.error('Source fingerprint differs from the preserved manuscript')
    edits = json.loads(options.edits.read_text(encoding='utf-8'))
    if not edits:
        cli.error('The manifest contains no approved edits')

    with ZipFile(options.source) as original:
        revised = apply_edits(original.read(DOCUMENT), edits)
        with tempfile.NamedTemporaryFile(dir=options.output.parent, delete=False) as staging:
            staging_path = Path(staging.name)
        try:
            with ZipFile(staging_path, 'w') as output:
                output.comment = original.comment
                for member in original.infolist():
                    data = revised if member.filename == DOCUMENT else original.read(member)
                    output.writestr(copy(member), data)
            with ZipFile(staging_path) as output:
                if output.testzip() is not None or output.namelist() != original.namelist():
                    raise ValueError('Revised Word package failed integrity checks')
                for name in output.namelist():
                    expected = revised if name == DOCUMENT else original.read(name)
                    if output.read(name) != expected:
                        raise ValueError(f'Unexpected package change in {name}')
            from apply_cover import ASSET, patch_cover
            if ASSET.exists() and b'w14:paraId="525B613A"' in revised:
                patch_cover(staging_path)
            if b'w14:paraId="525B613A"' in revised:
                from apply_type_scale import patch_typography
                patch_typography(staging_path)
                from apply_running_heads import patch_running
                patch_running(staging_path)
                from apply_front_index import patch_front
                patch_front(staging_path)
                from apply_arabic_layout import patch
                patch(staging_path)
            from normalize_arabic_parentheses import patch as patch_parentheses
            patch_parentheses(staging_path)
            from apply_explanatory_sections import MANIFEST, patch as patch_explanations
            if MANIFEST.exists():
                patch_explanations(staging_path)
            os.replace(staging_path, options.output)
        finally:
            staging_path.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
