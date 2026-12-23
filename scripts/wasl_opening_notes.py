"""Explanations at the unit boundaries, after the upstream text passes."""
import json
from pathlib import Path
from collections import defaultdict
from apply_wasl_ten import paragraph, W, P

SOURCE = Path(__file__).resolve().parents[1] / 'review/wasl-ten-explanatory-fitch.json'


def packets():
    groups = defaultdict(list)
    proof_units = []
    opening = json.loads(SOURCE.read_text(encoding='utf8'))['opening_explanations']
    continuation = SOURCE.with_name('wasl-9-20-explanations.json')
    revised = json.loads(continuation.read_text(encoding='utf8'))['opening_explanations']
    units = [r for r in opening if r['unit'] < 9] + revised
    digits = str.maketrans('0123456789', '٠١٢٣٤٥٦٧٨٩')
    for rec in units:
        u = rec['unit']
        if rec['title'] == 'إشارة توضيح برهان':
            proof_units.append(u)
            assert rec['paras'][0] == 'الموضع: الوصل ' + str(u).translate(digits)
        else:
            assert rec['title'] == 'إشارة - توضيح' and rec['background']['url']
        key = rec['owner'], rec['before']
        for j, s in enumerate([rec['title'], *rec['paras']]):
            groups[key].append((f"{int(rec['id'],16)+j:08X}", s, j == 0))
    assert proof_units == list(range(21)) and len(groups) == 21
    return groups


def check_notes(root):
    groups = packets()
    expected = [k for items in groups.values() for k, _, _ in items]
    wanted = set(expected)
    assert len(expected) == len(wanted)
    present = [p for p in root.iter(W+'p') if p.get(P) in wanted]
    if not present:
        return []
    if [p.get(P) for p in present] != expected:
        raise ValueError('Incomplete, duplicate or reordered Wasl explanations')
    body = root.find(W+'body')
    at = {p.get(P): i for i, p in enumerate(body) if p.get(P)}
    for (owner, edge), items in groups.items():
        start = at[edge] - len(items)
        assert at[owner] < start
        for i, (key, value, heading) in enumerate(items, start):
            p = body[i]
            if p.get(P) != key or ''.join(t.text or '' for t in p.iter(W+'t')) != value:
                raise ValueError(('Modified or misplaced Wasl explanation', key))
            assert p.find(W+'pPr/'+W+'pStyle').get(W+'val') == ('Heading3' if heading else 'Normal')
    return present


def apply_notes(root, reverse=False):
    present = check_notes(root)
    body = root.find(W+'body')
    if reverse:
        for p in present:
            body.remove(p)
        return len(present)
    if present:
        return 0
    by = {p.get(P): p for p in body if p.get(P)}
    for (_, edge), items in packets().items():
        ordinary = False
        for key, value, heading in items:
            p = paragraph(key, value, heading)
            if heading:
                ordinary = value == 'إشارة - توضيح'
            if ordinary:
                from repair_early_fitch import notice
                notice(p, heading)
            if value.startswith('الموضع: '):
                p.find(W+'pPr').insert(1, p.makeelement(W+'keepNext'))
            by[edge].addprevious(p)
    return len(check_notes(root))
