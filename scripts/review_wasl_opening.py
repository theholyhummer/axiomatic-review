"""Exact reversible editing of the opening connections, 0–20."""
from copy import copy
from io import BytesIO
from pathlib import Path
from zipfile import ZipFile
import json
from lxml import etree as ET

SOURCE = Path(__file__).resolve().parents[1] / 'review/wasl-0-9-authorial.json'
DOC = 'word/document.xml'
W = '{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
PID = '{http://schemas.microsoft.com/office/word/2010/wordml}paraId'


def apply_text(root, reverse=False, *, continuation=False):
    source = SOURCE.with_name('wasl-9-20-authorial.json') if continuation else SOURCE
    start, end = ('0631F1F9', '79701067') if continuation else ('2DF4A8D8', '6C2E0220')
    rows = json.loads(source.read_text(encoding='utf8'))['rows']
    by = {r['paraId']: r for r in rows}
    assert len(by) == len(rows) > 0
    # The previous publication predates the philosophical prose overlay.
    # During rebuild the overlay is installed before this pass and removed after it.
    paragraphs = list(root.iter(W+'p'))
    at = {p.get(PID): n for n, p in enumerate(paragraphs) if p.get(PID)}
    targets = [(n, p, by[p.get(PID)]) for n, p in enumerate(paragraphs) if p.get(PID) in by]
    # Comparative notes are already installed at this point in a rebuild.
    # The old prose marker itself is now edited by this pass.
    staged = len(list(paragraphs[at['76E900A1']].iter(W+'t'))) == 2
    if staged:
        targets = [(n, p, r) for n, p, r in targets
                   if r.get('staged_slots', r['old_slots']) != r['new_slots']]
        rows = [r for r in rows if r.get('staged_slots', r['old_slots']) != r['new_slots']]
    # An earlier build step already supplies some final readings (e.g.
    # heading 45B9A059). Only unique edits establish that this pass ran.
    # Once detected, the full set is still checked before writing anything.
    if reverse and not any(r.get('staged_slots') != r['new_slots']
                           and [x.text or '' for x in p.iter(W+'t')][:len(r['new_slots'])] == r['new_slots']
                           for _, p, r in targets):
        return 0
    assert len(targets) == len(rows) == len({p.get(PID) for _, p, _ in targets})
    comparisons = json.loads(SOURCE.with_name('comparative-philosophy-notes.json').read_text(encoding='utf8'))
    extras = {r['para_id']: ' '+r['comparison'] for r in comparisons['rows']}
    pending = []
    for n, p, row in targets:
        key = p.get(PID)
        assert at[start] < n < at[end], key
        assert not any(p.find('.//'+W+k) is not None for k in ('instrText','fldChar','drawing')), key
        old = row['staged_slots'] if staged and 'staged_slots' in row else row['old_slots']
        new = row['new_slots']
        assert len(old) == len(new)
        nodes = list(p.iter(W+'t'))
        actual = [x.text or '' for x in nodes]
        suffix = [extras[key]] if staged and key in extras else []
        before, after = (new, old) if reverse else (old, new)
        if actual == after + suffix:
            continue
        if actual != before + suffix:
            raise ValueError(('Unexpected wording in opening connections', key, actual))
        pending.append((nodes[:len(old)], after))
    if pending and len(pending) != len(rows):
        raise ValueError('Partial opening revision')
    for nodes, after in pending:
        for node, val in zip(nodes, after, strict=True):
            if (node.text or '') != val:
                node.text = val
    return len(pending)


def apply(root, reverse=False):
    from wasl_opening_notes import apply_notes, check_notes
    if reverse:
        return (apply_notes(root, True) + apply_text(root, True, continuation=True)
                + apply_text(root, True))
    # The second pass revises Wasl 9 again. Validate the underlying readings
    # without treating an already published second pass as a mixed first pass.
    if check_notes(root):
        if apply_text(root, continuation=True):
            raise ValueError('Explanations present without their revision')
        return 0
    return apply_text(root) + apply_text(root, continuation=True) + apply_notes(root)


def convert(src, reverse=False):
    with ZipFile(src) as z:
        raw = z.read(DOC)
        root = ET.fromstring(raw)
        count = apply(root, reverse)
        if not count:
            return None
        body = ET.tostring(root, encoding='UTF-8', xml_declaration=True, standalone=True)
        assert apply(root, not reverse) == count
        assert ET.tostring(root, encoding='UTF-8', xml_declaration=True, standalone=True) == raw
        result = BytesIO()
        with ZipFile(result, 'w') as out:
            out.comment = z.comment
            for it in z.infolist():
                out.writestr(copy(it), body if it.filename == DOC else z.read(it.filename))
        result.seek(0)
        return result
