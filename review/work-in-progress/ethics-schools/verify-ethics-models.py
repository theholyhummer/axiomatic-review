"""Validate output from pinned dual-model runner against actual native model input.
Use: python verify-ethics-models.py INPUT_JSON OUTPUT_JSON
Does not infer authorship or argument validity from predictions.
"""
from pathlib import Path
import json,hashlib,sys,statistics
p=Path(sys.argv[1]);q=Path(sys.argv[2]);H=lambda x:hashlib.sha256(x).hexdigest()
inp=json.loads(p.read_text());out=json.loads(q.read_text())
assert H(p.read_bytes())==out['input_sha256']
index={(x['anchor'],x['version']):x['text'] for x in inp};assert len(index)==len(inp)
summary={'input_sha256':H(p.read_bytes()),'version_count':len(inp),'models':{},'current_dual_long_alerts':[],'warning':'scores are diagnostic only; review actual arguments and language instead of automated rewriting'}
scores={}
for m,rows in out['models'].items():
 assert len(rows)==len(inp)
 assert {(r['anchor'],r['version']) for r in rows}==set(index)
 scores[m]={}
 for r in rows:
  key=(r['anchor'],r['version']);t=index[key]
  assert H(t.encode())==r['text_sha256'] and len(t)==r['characters'] and r['untruncated'],(m,key)
  scores[m][key]=max(float(w['scores'].get('ai',w['scores'].get('AI-generated',0))) for w in r['windows'])
 current=[k for k in scores[m] if k[1]=='native-exact']
 summary['models'][m]={'current_exact':len(current),'prior':len(rows)-len(current),'all_untruncated':True,'median_current':statistics.median(scores[m][k] for k in current)}
assert set(scores)=={'farras','arabert'}
for k,t in index.items():
 if k[1]=='native-exact' and len(t)>200 and all(scores[m][k]>.5 for m in scores):
  summary['current_dual_long_alerts'].append({'anchor':k[0],'length':len(t),'score':{m:scores[m][k] for m in scores},'text':t})
print(json.dumps(summary,ensure_ascii=False,indent=2))
