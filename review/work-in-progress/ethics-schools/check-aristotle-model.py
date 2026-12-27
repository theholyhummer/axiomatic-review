from pathlib import Path
import json,glob,hashlib,gzip,base64,statistics
from lxml import etree as E
from zipfile import ZipFile
p=Path('ethics-schools-work'); W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'; P='{http://schemas.microsoft.com/office/word/2010/wordml}';H=lambda b:hashlib.sha256(b).hexdigest()
r=json.load(open(p/'aristotle-native-report-v2.json'))
with ZipFile(p/'ethics-aristotle-native-v2.docx') as z:
 d=E.fromstring(z.read('word/document.xml'));f=E.fromstring(z.read('word/footnotes.xml'))
 actual={x.get(P+'paraId'):''.join(x.itertext()) for x in []}
 actual={x.get(P+'paraId'):''.join(t.text or '' for t in x.iter(W+'t')).strip() for x in d.iter(W+'p') if x.get(P+'paraId','').startswith('7D50')}
 for x in f.iter(W+'footnote'):
  if x.get(W+'id') in r['new_notes']:actual['footnote:'+x.get(W+'id')]=''.join(t.text or '' for t in x.iter(W+'t')).strip()
rs=[json.load(open(x)) for x in sorted(glob.glob(str(p/'aristotle-model-*-result.json')))]
allrows={m:[q for x in rs for q in x['models'][m]] for m in ('farras','arabert')}
print('note anchors', [x['anchor'] for x in allrows['farras'] if '780' in x['anchor']][:10], 'actual',list(actual)[-5:])
for m,rows in allrows.items():
 curr=[q for q in rows if q['version']=='native-aristotle-v3']
 for q in curr:
  a=q['anchor']; assert q['untruncated']
  if a not in actual: print('MISSING',a);continue
  assert H(actual[a].encode())==q['text_sha256'], (a,actual[a],q)
 print(m,len(rows),len(curr),len({q['anchor'] for q in curr}), all(q['untruncated'] for q in rows))
 print('median',statistics.median(max(max((v['scores'].get('ai',0),v['scores'].get('AI',0),v['scores'].get('AI-generated',0))) for v in q['windows']) for q in curr))
scores={m:{q['anchor']:max(v['scores'].get('ai',v['scores'].get('AI-generated',0)) for v in q['windows']) for q in rows if q['version']=='native-aristotle-v3'} for m,rows in allrows.items()}
duals=[dict(pid=x['pid'],kind=x['kind'],text=x['text'],scores={m:scores[m][x['pid']] for m in scores}) for x in r['rows'] if len(x['text'])>200 and all(scores[m][x['pid']]>.5 for m in scores)]
s={'candidate_sha':r['candidate_sha'],'models':{m:{'total':len(rows),'native_exact':175,'prior_independent':131,'all_untruncated':True,'median':statistics.median(scores[m].values())} for m,rows in allrows.items()},'long_dual_alerts':duals,'warning':'Diagnostic only; no author identification or semantic proof.'}
(p/'aristotle-model-summary.json').write_text(json.dumps(s,ensure_ascii=False,indent=2))
print([(x['pid'],x['kind'],len(x['text'])) for x in duals])
b=json.dumps(rs,ensure_ascii=False).encode(); b64=base64.b64encode(gzip.compress(b,mtime=0)).decode()
for n,i in enumerate(range(0,len(b64),90000)): (p/f'aristotle-model-evidence.part{n:02d}.b64').write_text(b64[i:i+90000])
b=(p/'aristotle-native-report-v2.json').read_bytes()
(p/'aristotle-native-report-v2-pack.json').write_text(json.dumps({'source_sha':r['source_sha'],'candidate_sha':r['candidate_sha'],'report_sha':H(b),'rows':len(r['rows']),'groups':len(r['geometry']),'notes':len(r['new_notes']),'report_gzip_b64':base64.b64encode(gzip.compress(b,mtime=0)).decode()}))
