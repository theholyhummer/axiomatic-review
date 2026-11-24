#!/usr/bin/env python3
"""Apply explicitly approved edits to Word text runs by source paragraph ID."""

import argparse
import hashlib
import json
import os
import re
import tempfile
from copy import copy
from pathlib import Path
from xml.parsers import expat
from xml.sax.saxutils import escape
from zipfile import ZipFile


DOCUMENT = 'word/document.xml'
WORD = 'http://schemas.openxmlformats.org/wordprocessingml/2006/main '
PARA_ID = 'http://schemas.microsoft.com/office/word/2010/wordml paraId'


def text_runs(xml, selected):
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
            by_paragraph[native_id] = (ordinal, [])

    def end(tag):
        _, offset = element_stack.pop()
        if tag == WORD + 'p':
            paragraph_stack.pop()
        if tag != WORD + 't' or not paragraph_stack:
            return
        native_id = paragraph_stack[-1]
        if native_id not in selected:
            return
        values_start = xml.index(b'>', offset) + 1
        values_end = parser.CurrentByteIndex
        by_paragraph[native_id][1].append((values_start, values_end))

    parser.StartElementHandler = start
    parser.EndElementHandler = end
    parser.Parse(xml, True)
    return by_paragraph


def apply_edits(xml, edits):
    native_ids = {edit['para_id'] for edit in edits}
    source = text_runs(xml, native_ids)
    changes = []
    for edit in edits:
        if edit['status'] != 'approved' or not all(edit.get(field) for field in (
            'evidence', 'inference_effect', 'dependent_review', 'locator',
        )):
            raise ValueError('Only evidenced and approved edits may be applied')
        ordinal, runs = source[edit['para_id']]
        if edit['locator'] != f'document:{ordinal:05d}':
            raise ValueError(f"Source anchor does not match {edit['locator']}")
        for change in edit['runs']:
            index = change['run']
            if index < 1:
                raise ValueError('Text run numbers begin at 1')
            start, end = runs[index - 1]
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
    text_runs(edited, native_ids)
    return edited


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
            os.replace(staging_path, options.output)
        finally:
            staging_path.unlink(missing_ok=True)


if __name__ == '__main__':
    main()
