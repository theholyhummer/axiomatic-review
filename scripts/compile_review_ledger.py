#!/usr/bin/env python3
"""Build reproducible per-step citation and coverage ledgers from the source index."""

import argparse
import csv
import json
import re
from collections import Counter, defaultdict
from pathlib import Path


def records(path):
    with path.open(encoding='utf-8') as source:
        yield from (json.loads(line) for line in source)


def collect_references(path):
    citations = defaultdict(Counter)
    for row in records(path):
        if row['classification'] not in {'declared_citation', 'parenthetical_label'}:
            continue
        counts = citations[row['source_paragraph']]
        counts[row['address_status']] += 1
        counts['forward'] += bool(row['forward_targets'])
        counts['self'] += bool(row['self_targets'])
    return citations


def source_role(text):
    return '|'.join(name for name, pattern in {
        'reductio_hypothesis_mention': r'فرض (?:الخلف|خلف)|لنفرض نقيض',
        'partition_mention': r'\(حصر\)|خطوة حصر',
        'contradiction_mention': r'تناقض|يلزم المحال|يخالف م[\s0-9٠-٩]',
        'conclusion_mention': r'إذن|اذن|فثبت|فقد ثبت',
    }.items() if re.search(pattern, text))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('root', type=Path, nargs='?', default=Path('.'))
    args = cli.parse_args()
    root = args.root
    data = root / 'data'
    review = root / 'review'
    paragraphs = {row['id']: row for row in records(data / 'paragraphs.jsonl')}
    citations = collect_references(data / 'dependencies/references.jsonl')
    changes = {row['locator']: row['kind'] for row in json.loads(
        (root / 'edits/approved.json').read_text(encoding='utf-8'),
    )}
    section_counts = defaultdict(Counter)
    outputs = ('unique_address', 'unresolved', 'ambiguous', 'candidate_target', 'forward', 'self')

    with (review / 'proof-steps.tsv').open('w', encoding='utf-8', newline='') as target:
        writer = csv.writer(target, delimiter='\t', lineterminator='\n')
        writer.writerow(('unit', 'original_anchor', 'scope', 'step', 'lexical_cues', *outputs, 'applied_edit'))
        for unit in records(data / 'units.jsonl'):
            scope = unit['scope']
            section_counts[scope][unit['kind']] += 1
            if unit['kind'] != 'numbered_step':
                continue
            anchor = unit['start']
            counts = citations[anchor]
            lexical = source_role(paragraphs[anchor]['text'])
            edit = changes.get(anchor, 'none')
            writer.writerow((unit['id'], anchor, scope, unit['step'], lexical, *(counts[key] for key in outputs), edit))

    kinds = ('axiom', 'premise', 'definition', 'subproof', 'numbered_step', 'result', 'objection', 'reply')
    with (review / 'scope-inventory.tsv').open('w', encoding='utf-8', newline='') as target:
        writer = csv.writer(target, delimiter='\t', lineterminator='\n')
        writer.writerow(('scope', 'heading', 'start', 'end', 'dialectical', *kinds))
        for section in records(data / 'sections.jsonl'):
            scope = section['id']
            counts = section_counts[scope]
            writer.writerow((scope, section['heading'], section['start'], section['end'],
                             bool(section.get('dialectical')), *(counts[kind] for kind in kinds)))


if __name__ == '__main__':
    main()
