#!/usr/bin/env python3
"""Verify local detector receipts against exact UTF-8 input bytes; never judge authorship."""
import collections,hashlib,json,pathlib,sys
def fsha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def sha(t):return hashlib.sha256(t.encode('utf-8')).hexdigest()
MODELS={
'farras':('6d42980a1da9d879b195d35e55d44e671404176b','288da0366ba34462ab1cf0cbbfc9b2ebf628edb0768de6f5e189771c831d8c2b'),
'arabert':('c6378eec16e00ff496765a08edeed27e0f030aab','09b9c696070c49b0ee6364228d26f3d81aa5481a0bb1754f1710d541200f94a8')}
def verify(inp,outputs):
 rows=json.loads(pathlib.Path(inp).read_bytes()); keyed={(r['anchor'],r['version'],sha(r['text'])):r['text'] for r in rows};assert len(keyed)==len(rows)
 report={'input_sha256':fsha(inp),'counts':{},'files':{},'gate':'diagnostic only; not a validity or authorship conclusion'}
 for file in outputs:
  data=json.loads(pathlib.Path(file).read_bytes());model=data['model'];assert model in MODELS and model not in report['counts']
  m=next(x for x in data['model_manifest'] if x['name']==model);assert (m['revision'],m['sha256'])==MODELS[model]
  assert data['input_sha256']==report['input_sha256'] and data['complete'] is True and data['count']==len(rows)
  occur=collections.Counter();windows=0;maximum=0
  for r in data['results']:
   k=(r['anchor'],r['version'],r['text_sha256']);txt=keyed[k];occur[k]+=1;assert r['characters']==len(txt) and r['untruncated'] is True
   w=r['windows'];assert w[0]['start_char']==0 and w[-1]['end_char']==len(txt) and w[0]['start_token']==0 and w[-1]['end_token']==r['body_tokens']
   for a,b in zip(w,w[1:]):assert a['end_token']>=b['start_token'] and a['end_char']>=b['start_char']
   for z in w:
    assert 0<=z['start_char']<=z['end_char']<=len(txt) and 0<=z['start_token']<=z['end_token']<=r['body_tokens'];assert z['segment_sha256']==sha(txt[z['start_char']:z['end_char']])
    assert z['input_tokens']<=512 and abs(sum(z['scores'].values())-1)<1e-5
    maximum=max(maximum,z['input_tokens']);windows+=1
  assert set(occur)==set(keyed) and all(v==1 for v in occur.values())
  report['counts'][model]={'exact_versions':len(occur),'windows':windows,'max_input_tokens':maximum,'untruncated':True}
  report['files'][model]={'path':str(file),'sha256':fsha(file)}
 assert set(report['counts'])==set(MODELS)
 return report
if __name__=='__main__': print(json.dumps(verify(sys.argv[1],sys.argv[2:]),ensure_ascii=False,indent=2))
