#!/usr/bin/env python3
"""Offline pinned exact Arabic text-version diagnostics. Run on local inputs only."""
import argparse,fcntl,hashlib,json,os,pathlib,sys
ROOT=pathlib.Path(__file__).resolve().parent; MODELROOT=ROOT/'detector-runtime'
MODELS={
'farras':{'repo':'Rashidbm/farras-xlmr-arabic-ai-detector','revision':'6d42980a1da9d879b195d35e55d44e671404176b','sha256':'288da0366ba34462ab1cf0cbbfc9b2ebf628edb0768de6f5e189771c831d8c2b'},
'arabert':{'repo':'nawaf11570/arabic-ai-arabert','revision':'c6378eec16e00ff496765a08edeed27e0f030aab','sha256':'09b9c696070c49b0ee6364228d26f3d81aa5481a0bb1754f1710d541200f94a8'}}
def sha(b):return hashlib.sha256(b).hexdigest()
def fsha(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for b in iter(lambda:f.read(2**20),b''): h.update(b)
 return h.hexdigest()
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('input',type=pathlib.Path); ap.add_argument('output',type=pathlib.Path)
 ap.add_argument('--model',choices=MODELS,required=True);ap.add_argument('--threads',type=int,default=2);ap.add_argument('--batch',type=int,default=4)
 args=ap.parse_args(); assert args.threads>0 and args.batch>0
 rows=json.loads(args.input.read_bytes()); assert isinstance(rows,list) and rows
 expected=[]
 for row in rows:
  assert isinstance(row.get('anchor'),str) and isinstance(row.get('version'),str) and isinstance(row.get('text'),str)
  assert len(row['text'])>0
  expected.append((row['anchor'],row['version'],sha(row['text'].encode('utf-8'))))
 assert len(set(expected))==len(expected),'Duplicate text version keys'
 base={'input_sha256':fsha(args.input),'model_manifest':[{'name':k,**v} for k,v in MODELS.items()],'model':args.model,'count':len(rows),'complete':False,'results':[]}
 if args.output.exists():
  report=json.loads(args.output.read_bytes())
  for k in ('input_sha256','model_manifest','model','count'):assert base[k]==report[k],(k,'resume mismatch')
 else:report=base
 def validate(r,t):
  a,v,h=t;assert (r['anchor'],r['version'],r['text_sha256'])==(a,v,h)
  assert r['untruncated'] and r['windows']; w=r['windows'];assert w[0]['start_token']==0 and w[-1]['end_token']==r['body_tokens']
  assert w[0]['start_char']==0 and w[-1]['end_char']==r['characters']
  assert all(x['input_tokens']<=512 for x in w)
  assert all(a['end_token']>=b['start_token'] and a['end_char']>=b['start_char'] for a,b in zip(w,w[1:]))
 done={}
 for r in report['results']:
  k=(r['anchor'],r['version'],r['text_sha256']);assert k in expected and k not in done;validate(r,k);done[k]=r
 def save():
  args.output.parent.mkdir(parents=True,exist_ok=True)
  tmp=args.output.with_suffix(args.output.suffix+'.tmp')
  tmp.write_text(json.dumps(report,ensure_ascii=False,indent=1),encoding='utf-8'); os.replace(tmp,args.output)
 if len(done)==len(rows):
  report['complete']=True;save();print('Already complete',args.model,len(done));return
 # Lock before importing torch; a single model process at a time in this runtime.
 with (ROOT/'model.lock').open('a') as lock:
  fcntl.flock(lock,fcntl.LOCK_EX)
  os.environ.update(HF_HUB_OFFLINE='1',TRANSFORMERS_OFFLINE='1',TOKENIZERS_PARALLELISM='false',OMP_NUM_THREADS=str(args.threads),MKL_NUM_THREADS=str(args.threads))
  import torch
  from transformers import AutoTokenizer,AutoModelForSequenceClassification
  torch.set_num_threads(args.threads);path=MODELROOT/args.model
  assert fsha(path/'model.safetensors')==MODELS[args.model]['sha256'],'Pinned weights hash mismatch'
  tok=AutoTokenizer.from_pretrained(path,local_files_only=True,use_fast=True,trust_remote_code=False)
  model=AutoModelForSequenceClassification.from_pretrained(path,local_files_only=True,trust_remote_code=False,use_safetensors=True).eval()
  max_input=min(512,int(getattr(model.config,'max_position_embeddings',512))-(2 if model.config.model_type=='xlm-roberta' else 0))
  max_body=min(420,max_input-tok.num_special_tokens_to_add(pair=False));assert max_body>60
  for source,k in zip(rows,expected):
   if k in done:continue
   text=source['text'];enc=tok(text,add_special_tokens=False,return_offsets_mapping=True,truncation=False)
   ids,offsets=enc['input_ids'],enc['offset_mapping'];n=len(ids)
   spans=[];start=0
   while True:
    end=min(n,start+max_body)
    # Retain exact token IDs rather than re-tokenizing each source slice.
    cs=0 if start==0 else offsets[start][0]
    ce=len(text) if end==n else offsets[end][0]
    iv=tok.build_inputs_with_special_tokens(ids[start:end])
    assert len(iv)<=max_input and cs<=ce
    spans.append((start,end,cs,ce,iv)); 
    if end==n:break
    start=end-60
   w=[]
   for i in range(0,len(spans),args.batch):
    batch=spans[i:i+args.batch];m=max(len(z[4]) for z in batch);pad=tok.pad_token_id
    b_ids=torch.tensor([z[4]+[pad]*(m-len(z[4])) for z in batch])
    mask=torch.tensor([[1]*len(z[4])+[0]*(m-len(z[4])) for z in batch])
    with torch.inference_mode():scores=model(input_ids=b_ids,attention_mask=mask).logits.softmax(-1).cpu().tolist()
    for (a,b,cs,ce,iv),score in zip(batch,scores):
     w.append({'start_token':a,'end_token':b,'start_char':cs,'end_char':ce,'segment_sha256':sha(text[cs:ce].encode('utf-8')),'input_ids_sha256':sha(json.dumps(iv,separators=(',',':')).encode('utf-8')),'input_tokens':len(iv),'scores':{model.config.id2label[j]:v for j,v in enumerate(score)}})
   rec={'anchor':k[0],'version':k[1],'text_sha256':k[2],'characters':len(text),'body_tokens':n,'windows':w,'untruncated':True}
   validate(rec,k);report['results'].append(rec);done[k]=rec
   if len(done)%10==0 or len(done)==len(rows):save();print(args.model,len(done),'/',len(rows),flush=True)
 report['complete']=len(done)==len(rows);save();assert report['complete']
if __name__=='__main__':main()
