#!/usr/bin/env python3
"""Locate repeated proof material across the manuscript for direct review."""

import argparse
import json
import re
from collections import Counter, defaultdict
from difflib import SequenceMatcher
from itertools import combinations
from pathlib import Path


NUMBER = r'[+−–-]?\s*[0-9٠-٩]+(?:[.٫][0-9٠-٩]+)?'
UNIT_TITLE = re.compile(rf'^(?:القضية|الوصل\s*(?:/\s*المبرهنة\s*)?|قبلي)\s*{NUMBER}\b')
DIACRITICS = re.compile(r'[\u0610-\u061a\u0640\u064b-\u065f\u0670\u06d6-\u06ed]')
TOKEN = re.compile(r'[^\W\d_]+', re.UNICODE)
ALEF = str.maketrans('أإآٱى', 'ااااي')
PROOF_MARKER = re.compile(r'^البرهان\s*[:：]?\s*$')
PLACEHOLDER = re.compile(r'\[\.\.\.\]|\b(?:لم نبرهن|لم يثبت بعد|ساضيف|سأضيف|يحتاج برهانا)\b')


def words(text):
    return TOKEN.findall(DIACRITICS.sub('', text).translate(ALEF).casefold())


def is_unit_title(text):
    return UNIT_TITLE.match(DIACRITICS.sub('', text).translate(ALEF))


def group_units(paragraphs):
    units = []
    current = None
    for row in paragraphs:
        if row['part'] != 'word/document.xml' or row.get('role') != 'body':
            continue
        text = row['text'].strip()
        style = row.get('style') or ''
        if text in {'جدول المحتويات', 'المحتويات', 'الفهرس'} and style in {'TOCHeading', 'Heading1'}:
            break
        if style == 'Heading1' or (style.startswith('Heading') and is_unit_title(text)):
            current = {'anchor': row['id'], 'title': text, 'rows': []}
            units.append(current)
        if current is not None and text:
            current['rows'].append((row['id'], text))
    return units


def find_repeated(units):
    postings = defaultdict(list)
    features = []
    for index, unit in enumerate(units):
        tokens = [word for _, text in unit['rows'] for word in words(text)]
        shingles = set(zip(*(tokens[start:] for start in range(8))))
        features.append(shingles)
        for shingle in shingles:
            postings[shingle].append(index)

    shared = Counter()
    boilerplate = {shingle for shingle, owners in postings.items() if len(owners) > 7}
    unique_counts = [len(shingles - boilerplate) for shingles in features]
    for shingle, owners in postings.items():
        if shingle not in boilerplate:
            shared.update(combinations(owners, 2))

    candidates = []
    for (left_index, right_index), overlap in shared.most_common():
        coverage = overlap / min(unique_counts[left_index], unique_counts[right_index])
        if overlap < 140 or coverage < 0.25:
            continue
        left, right = units[left_index], units[right_index]
        left_paragraphs, right_paragraphs = [
            [(anchor, ' '.join(words(text))) for anchor, text in item['rows'] if len(words(text)) >= 6]
            for item in (left, right)
        ]
        matches = SequenceMatcher(
            None,
            [value for _, value in left_paragraphs],
            [value for _, value in right_paragraphs],
            autojunk=False,
        ).get_matching_blocks()
        spans = [
            {
                'left_start': left_paragraphs[a][0], 'left_end': left_paragraphs[a + n - 1][0],
                'right_start': right_paragraphs[b][0], 'right_end': right_paragraphs[b + n - 1][0],
                'matched_paragraphs': n,
            }
            for a, b, n in matches if n >= 3
        ]
        candidates.append({
            'left': {key: left[key] for key in ('anchor', 'title')},
            'right': {key: right[key] for key in ('anchor', 'title')},
            'shared_eight_word_sequences': overlap,
            'fraction_of_smaller_unit': round(coverage, 4),
            'matching_paragraph_spans': spans,
        })
    return sorted(candidates, key=lambda item: item['fraction_of_smaller_unit'], reverse=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('paragraphs', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    with args.paragraphs.open(encoding='utf-8') as source:
        units = group_units(json.loads(line) for line in source)
    result = {
        'method': 'Lexical screening. Repetition, proof labels and open-language hits require reading in context.',
        'heading_delimited_units': len(units),
        'repeated_material': find_repeated(units),
        'open_language': [
            {'anchor': anchor, 'unit': unit['anchor'], 'match': match.group()}
            for unit in units for anchor, text in unit['rows']
            for match in PLACEHOLDER.finditer(DIACRITICS.sub('', text))
        ],
        'units_without_standalone_proof_label': [
            {'anchor': unit['anchor'], 'title': unit['title']}
            for unit in units if is_unit_title(unit['title'])
            and not any(PROOF_MARKER.fullmatch(text) for _, text in unit['rows'])
        ],
    }
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
