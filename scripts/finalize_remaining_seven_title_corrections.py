#!/usr/bin/env python3
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET
import json,re
ROOT=Path(__file__).resolve().parents[1]
OPEN=ROOT/'review/open-issues.md';ACC=ROOT/'review/accepted-edits.md';CONT=ROOT/'review/CONTINUATION.md'
WORD=ROOT/'edits/r2-reviewed.docx';MAN=ROOT/'review/remaining-seven-final-closure.json';VER=ROOT/'formal/verification.txt'
OUT=ROOT/'review/remaining-seven-title-correction-certificates.json'
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}';W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
targets=['الوصل صفر','الوصل 11','الوصل 14','الوصل 14.7','الوصل 15','الوصل 16']
theorems=[
'WaslFasl.RemainingSevenFinalClosure.W0.corrected_scope',
'WaslFasl.RemainingSevenFinalClosure.W11.corrected_scope',
'WaslFasl.RemainingSevenFinalClosure.W14.corrected_scope_preserves_motion_core_and_causal_boundary',
'WaslFasl.RemainingSevenFinalClosure.W147.corrected_scope',
'WaslFasl.RemainingSevenFinalClosure.W15.corrected_scope',
'WaslFasl.RemainingSevenFinalClosure.W16.corrected_internal_scope',
'WaslFasl.RemainingSevenFinalClosure.W16.external_ground_is_outside_internal_hylomorphic_exhaustion']
log=VER.read_text(encoding='utf-8')
for name in theorems:assert name in log,name
with ZipFile(WORD) as z:
 assert z.testzip() is None
 root=ET.fromstring(z.read('word/document.xml'))
texts={p.get(W14+'paraId'):''.join(t.text or '' for t in p.iter(W+'t')) for p in root.iter(W+'p') if p.get(W14+'paraId')}
records=json.loads(MAN.read_text(encoding='utf-8'))['records']
for r in records:assert texts[r['para_id']]==r['new_text'],r['para_id']
lines=OPEN.read_text(encoding='utf-8').splitlines()
removed=[]
kept=[]
for line in lines:
 hit=next((name for name in targets if line.startswith('| '+name+' |')),None)
 if hit:removed.append({'name':hit,'row':line})
 else:kept.append(line)
assert sorted(x['name'] for x in removed)==sorted(targets),removed
assert not any(line.startswith('| الوصل 10 |') for line in kept),'W10 must be closed by closure gate first'
OPEN.write_text('\n'.join(kept)+'\n',encoding='utf-8')
summary='\n'.join([
'- الوصل صفر اغلق بعد تصحيح العنوان الى فصل مجرد الظهور عن الدلالة العينية بالحكم الصادق',
'- الوصل 11 اغلق بعد تصحيح العنوان الى شرطية الهيولى بحسب مادة القبول او الحركة في جهة الوجود او الظهور',
'- الوصل 14 اغلق بعد تثبيت نواة الحركة وفصلها عن دعوى نفي كل علة مغايرة',
'- الوصل 14.7 اغلق بعد تصحيح العنوان الى ابطال طرق الاثبات مع فصل ذلك عن نفي المصداق',
'- الوصل 15 اغلق بعد تصحيح العنوان الى التضايف المقترن بالحركة الاخص',
'- الوصل 16 اغلق بعد تصحيح العنوان الى الحصر الهيولاني الصوري الداخلي'])
ACC.write_text(ACC.read_text(encoding='utf-8').rstrip()+'\n\n## تصحيح العناوين من النتائج الجامعة\n\n'+summary+'\n\n[التقرير](remaining-seven-final-closure.md)\n',encoding='utf-8')
marker='## الحالة الحالية المعتمدة\n\n'
cont=CONT.read_text(encoding='utf-8');assert marker in cont
CONT.write_text(cont.replace(marker,marker+summary+'\n\n',1),encoding='utf-8')
OUT.write_text(json.dumps({'closed':removed,'theorems':theorems,'word_records':len(records)},ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
print('Finalized title-correction closures:',len(removed))
