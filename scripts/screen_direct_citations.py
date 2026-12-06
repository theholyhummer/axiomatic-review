#!/usr/bin/env python3
"""Screen the full reviewed manuscript; findings are candidates, not proven errors."""
import json, re
from pathlib import Path
from zipfile import ZipFile
from normalize_arabic_parentheses import inspect, arabic, balance, PARTS
root = Path(__file__).resolve().parents[1]
out = {}
hamza = re.compile(r'(?<![\w])(?:[وفبلك])?(?:الى|اذا|اذن|او|اثبات|اضافة|اعمال|ابقاء|اخر|ماخوذ|الاثبات|الاضافة|الاعمال|الابقاء|ان|انه)(?![\w])')
punct = re.compile(r'\s+[،؛؟]|[،؛؟](?=[^\s،؛؟)\]])|(?<=[\u0600-\u06ff]),(?=\s*[\u0600-\u06ff])')
step = re.compile(r'^\s*[0-9٠-٩۰-۹]+\s')
tail = re.compile(r'\(([^()]*)\)\s*[.،؛]?\s*$')
range_ref = re.compile(r'[0-9٠-٩]+\s*(?:إلى|الى|–|-)\s*[0-9٠-٩]+')
with ZipFile(root / 'edits/r2-reviewed.docx') as z:
    for part in sorted(PARTS.intersection(z.namelist())):
        rows = []
        checked = 0
        for p in inspect(z.read(part)):
            s = p['text']
            if p['field'] or p['protected'] or not arabic(s):
                continue
            checked += 1
            issues = {}
            if not balance(s):
                issues['paragraph_balance'] = True
            for label, pattern in [('hamza_candidates',hamza),('punctuation_candidates',punct)]:
                hits = list(dict.fromkeys(m.group() for m in pattern.finditer(s)))
                if hits:
                    issues[label] = hits
            m = tail.search(s)
            if m and step.match(s) and (range_ref.search(m.group(1)) or len(re.findall(r'[0-9٠-٩]+',m.group(1))) >= 3):
                issues['terminal_reference_to_review'] = m.group(1)
            if issues:
                rows.append({'para_id':p['id'], **issues})
        out[part] = {'checked':checked,'candidates':rows}
target = root / 'review/direct-citation-screen.json'
target.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print('Full manuscript screening (heuristic, not a semantic verdict):')
for part, data in out.items():
    print(part, data['checked'], 'paragraphs;', len(data['candidates']), 'candidate paragraphs')
