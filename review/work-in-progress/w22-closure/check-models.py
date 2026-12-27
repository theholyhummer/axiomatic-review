import json,glob,hashlib,statistics
from pathlib import Path
D=Path('w22-recovery'); inp=json.load(open(D/'model-priority-input.json'));a={(r['anchor'],r['version']):hashlib.sha256(r['text'].encode()).hexdigest() for r in inp};assert len(a)==604
rdata={};dig={};
for f in sorted(D.glob('model-output-*.json')):
 j=json.load(open(f));ii=f.stem.split('-')[-1];i=D/f'model-input-{ii}.json';assert hashlib.sha256(i.read_bytes()).hexdigest()==j['input_sha256'];dig[f.name]=hashlib.sha256(f.read_bytes()).hexdigest();
 for model,rs in j['models'].items():
  d=rdata.setdefault(model,{});
  for r in rs:
   k=(r['anchor'],r['version']);assert k not in d and k in a;assert r['untruncated'] and a[k]==r['text_sha256'];d[k]=r
output={};audit=json.load(open(D/'actual-audit.json'));status={r['id']:r['status'] for r in audit['coverage']}
for name,d in rdata.items():
 assert set(d)==set(a);label='ai' if name=='farras' else 'AI-generated';
 def probs(rs):return [statistics.mean(w['scores'][label] for w in r['windows']) for r in rs]
 actual=[r for k,r in d.items() if k[1]=='actual_candidate']; rew=[r for r in actual if status[r['anchor']]=='candidate local native'];protected=[r for r in actual if status[r['anchor']]=='protected heading or claim'];hold=[r for r in actual if status[r['anchor']].startswith('scientific hold')];
 output[name]={'versions':len(d),'actual_visible':len(actual),'all_hashes_match':True,'untruncated':True,'median_actual':statistics.median(probs(actual)),'median_candidate_local':statistics.median(probs(rew)),'median_original_protected':statistics.median(probs(protected)),'median_held_original_broad':statistics.median(probs(hold)),'windows_actual':sum(len(r['windows']) for r in actual),'raw_chunks_sha256':dig}
report={'candidate_sha256':audit['candidate_sha256'],'model_evidence':output,'note':'diagnostic only; not evidence of authorship, semantic correctness or approval; held rows tested only for coverage and no acceptance'};(D/'model-evidence.json').write_text(json.dumps(report,ensure_ascii=False,indent=1));print(json.dumps(report,ensure_ascii=False,indent=1))
