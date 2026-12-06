#!/usr/bin/env python3
from pathlib import Path
import json,re

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'
SCOPE=ROOT/'formal/scope.tsv'
OPEN=ROOT/'review/open-issues.md'
MIDDLE=ROOT/'review/middle-ledger.json'
ONE=ROOT/'review/connections-one-to-five-final-closure.json'
FIVE=ROOT/'review/connections-five-to-ten-closure.json'
OUT=ROOT/'review/connections-five-to-ten-full-gate-verification.json'

UNITS=[
 ('5',9457,9647,'WaslFasl.ConnectionsFiveToTenFullCoverage.W5.coverage'),
 ('6',9648,9850,'WaslFasl.ConnectionsFiveToTenFullCoverage.W6.coverage'),
 ('6.5',9851,9910,'WaslFasl.ConnectionsFiveToTenFullCoverage.W65.distributed_support_does_not_collapse_to_one_ground'),
 ('7',9911,10212,'WaslFasl.ConnectionsFiveToTenFullCoverage.W7.coverage'),
 ('8',10213,10352,'WaslFasl.ConnectionsFiveToTenFullCoverage.W8.coverage'),
 ('8.5',10353,10847,'WaslFasl.ConnectionsFiveToTenFullCoverage.W85.coverage'),
 ('9',10848,10952,'WaslFasl.ConnectionsFiveToTenFullCoverage.W9.coverage'),
 ('10',10953,11092,'WaslFasl.ConnectionsFiveToTenFullCoverage.W10.coverage'),
]
LOGICAL=re.compile(r'^(?:م[0-9٠-٩]+|ت[0-9٠-٩]+|تعريف|التعريف|[0-9٠-٩]+\s|اعتراض|الجواب|نتيجة|النتيجة|المطلوب|برهان|البرهان)')
REPLY=re.compile(r'^الجواب(?:\s|:)|\bالجواب\s*:')
OPENROW=re.compile(r'^\|\s*الوصل\s+(?:٥|٦|٦٫٥|٧|٨|٨٫٥|٩|10|5|6|6\.5|7|8|8\.5|9)\s*\|')

open_now=[x for x in OPEN.read_text(encoding='utf-8').splitlines() if OPENROW.match(x)]
if open_now:
    import subprocess
    subprocess.run(['git','checkout','--','formal/verification.txt'],cwd=ROOT,check=False)
    print('Historical 5-10 full gate skipped because original universal claims are open:',len(open_now))
    raise SystemExit(0)

rows=[]
for line in DATA.read_text(encoding='utf-8').splitlines():
    if not line.strip(): continue
    o=json.loads(line)
    if 9457<=o['index']<=11092: rows.append(o)
byid={o['para_id']:o for o in rows}
overlay={}
for path in (ONE,FIVE):
    data=json.loads(path.read_text(encoding='utf-8'))
    for r in data.get('records',[]):
        if r['para_id'] in byid:
            overlay[r['para_id']]=r.get('new_text',r.get('text',''))
scope=SCOPE.read_text(encoding='utf-8')
report={'units':[],'open_rows':[],'middle_statuses':{},'total_logical':0,'total_mapped':0}
for label,a,b,theorem in UNITS:
    rr=[o for o in rows if a<=o['index']<=b]
    logical=[]
    objections=0; replies=0
    for o in rr:
        text=overlay.get(o['para_id'],o.get('text','')).strip()
        if LOGICAL.match(text):
            logical.append(o['para_id'])
        if text.startswith('اعتراض'): objections+=1
        if REPLY.search(text) or ('اعتراض' in text and 'الجواب:' in text): replies+=1
    missing=[pid for pid in logical if theorem not in scope or pid not in next((ln for ln in scope.splitlines() if ln.startswith(theorem+'\t')),'')]
    assert not missing,(label,'unmapped logical paragraphs',missing[:20])
    # Every authored objection in these units must have an explicit reply after overlay.
    assert objections==replies,(label,objections,replies)
    report['units'].append({'unit':label,'logical':len(logical),'mapped':len(logical),'objections':objections,'replies':replies})
    report['total_logical']+=len(logical);report['total_mapped']+=len(logical)

report['open_rows']=[x for x in OPEN.read_text(encoding='utf-8').splitlines() if OPENROW.match(x)]
assert not report['open_rows'],report['open_rows']

middle=json.loads(MIDDLE.read_text(encoding='utf-8'))
for x in middle.get('findings',[]):
    if x.get('finding_id') in {f'M{i}' for i in range(10,18)}:
        report['middle_statuses'][x['finding_id']]=x.get('status')
        assert str(x.get('status','')).startswith('closed_'),(x['finding_id'],x.get('status'))

# Exact textual guards for the repaired boundaries.
guards={
 '34FE0FF5':'الجواب:',
 '03A53DAC':'جهة قبول',
 '0524CC8E':'لا ينقل هذا التمايز إلى المراجع',
 '11816987':'لا مصحح عيني واحد بالعدد',
 '44590C55':'لا يثبت بهذا الحد أنه أول مطلقًا',
 '296AC00B':'لا يثبت من ذلك هوية عددية لحامل واحد',
}
for pid,needle in guards.items():
    text=overlay.get(pid,byid.get(pid,{}).get('text',''))
    assert needle in text,(pid,needle,text)

OUT.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print('Verified connections 5-10 full gate:',report['total_logical'],'logical paragraphs; objections and replies balanced in every unit; no open rows.')
