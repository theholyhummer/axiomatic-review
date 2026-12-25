#!/usr/bin/env python3
"""Local-only pinned model inference, exact before/after prose with complete windows."""
import argparse, hashlib, json, os, pathlib, re, zipfile, xml.etree.ElementTree as ET
os.environ.update(HF_HUB_OFFLINE="1",TRANSFORMERS_OFFLINE="1",TOKENIZERS_PARALLELISM="false")
import torch
from transformers import AutoTokenizer, AutoModelForSequenceClassification
P=pathlib.Path
W="{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
W14="{http://schemas.microsoft.com/office/word/2010/wordml}"
MODELS={"farras":("6d42980a1da9d879b195d35e55d44e671404176b","288da0366ba34462ab1cf0cbbfc9b2ebf628edb0768de6f5e189771c831d8c2b"),"arabert":("c6378eec16e00ff496765a08edeed27e0f030aab","09b9c696070c49b0ee6364228d26f3d81aa5481a0bb1754f1710d541200f94a8")}
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def fsha(p):
 h=hashlib.sha256()
 with open(p,'rb') as f:
  for block in iter(lambda:f.read(2**20),b''):h.update(block)
 return h.hexdigest()
def doc(path):
 with zipfile.ZipFile(path) as z: root=ET.fromstring(z.read("word/document.xml"))
 rows={}
 for p in root.iter(W+"p"):
  id=p.get(W14+"paraId")
  if not id:continue
  text="".join(x.text or "" for x in p.iter(W+"t"))
  if id in rows: raise ValueError("duplicate paragraph id "+id)
  rows[id]=text
 return rows
def windows(tok,text):
 enc=tok(text,add_special_tokens=False,return_offsets_mapping=True,truncation=False)
 n=len(enc["input_ids"]); offsets=enc['offset_mapping']
 if n<=460:return n,[(0,len(text),text)]
 result=[];i=0
 while i<n:
  j=min(i+420,n)
  start=0 if i==0 else offsets[i][0]
  end=len(text) if j==n else offsets[j][0]
  if not start<end:raise ValueError((i,j,start,end))
  result.append((start,end,text[start:end]))
  if j==n:break
  i=j-60
 assert result[0][0]==0 and result[-1][1]==len(text) and all(a[1]>=b[0] for a,b in zip(result,result[1:]))
 return n,result
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--current',type=P,required=True);ap.add_argument('--base',type=P)
 ap.add_argument('--start');ap.add_argument('--end');ap.add_argument('--anchors',type=P);ap.add_argument('--reuse',type=P)
 ap.add_argument('--output',type=P,required=True);ap.add_argument('--models',nargs='+',choices=MODELS,default=list(MODELS))
 ap.add_argument('--threads',type=int,default=5);ap.add_argument('--batch',type=int,default=6)
 a=ap.parse_args(); torch.set_num_threads(a.threads)
 current=doc(a.current); base=doc(a.base) if a.base else {}; ids=list(current)
 if a.start:ids=ids[ids.index(a.start):]
 if a.end:ids=ids[:ids.index(a.end)]
 if a.anchors:ids=[i for i in ids if i in set(a.anchors.read_text().split())]
 work=[];excluded=[]
 for id in ids:
  t=current[id]
  if not re.search(r'[\u0600-\u06ff]',t): excluded.append(id);continue
  if id in base and base[id]!=t and base[id].strip():work.append((id,'old',base[id]))
  work.append((id,'new',t))
 report={'current_sha':fsha(a.current),'base_sha':fsha(a.base) if a.base else None,'requested_ids':len(ids),'non_arabic_or_empty':excluded,'text_versions':len(work),'models':{}}
 if a.reuse and not a.output.exists():
  prior=json.loads(a.reuse.read_text()); valid={(id,side,sha(text)) for id,side,text in work}
  for name,m in prior.get('models',{}).items():
   if name in MODELS and (m.get('revision'),m.get('weights_sha256'))==MODELS[name]:
    report['models'][name]={**m,'rows':[r for r in m['rows'] if (r['id'],r['side'],r['sha256']) in valid and r.get('truncated') is False and r.get('segments')]}
  report['reuse_source_sha']=fsha(a.reuse)
 if a.output.exists():
  prev=json.loads(a.output.read_text())
  for k in ('current_sha','base_sha','requested_ids','text_versions'):assert prev[k]==report[k],k
  report=prev
 def save():
  tmp=a.output.with_suffix('.tmp');tmp.write_text(json.dumps(report,ensure_ascii=False,indent=1));tmp.replace(a.output)
 for name in a.models:
  rev,weights=MODELS[name]; path=P(__file__).parent/'detector-runtime'/name
  assert fsha(path/'model.safetensors')==weights,name
  tok=AutoTokenizer.from_pretrained(path,local_files_only=True,use_fast=True,trust_remote_code=False)
  model=AutoModelForSequenceClassification.from_pretrained(path,local_files_only=True,trust_remote_code=False,use_safetensors=True).eval()
  m=report['models'].setdefault(name,{'revision':rev,'weights_sha256':weights,'rows':[]})
  done={(r['id'],r['side'],r['sha256']) for r in m['rows']}
  pending=[]; rowmap={}
  for id,side,text in work:
   k=(id,side,sha(text))
   if k in done:continue
   n,segments=windows(tok,text)
   row={'id':id,'side':side,'sha256':k[2],'n_tokens_full':n,'segments':[],'truncated':False,'short':len(text.split())<50}
   rowmap[k]=row
   for start,end,part in segments:pending.append((k,start,end,part))
  counts={k:sum(x[0]==k for x in pending) for k in rowmap}
  for i in range(0,len(pending),a.batch):
   batch=pending[i:i+a.batch]; texts=[x[3] for x in batch]
   ins=tok(texts,padding=True,truncation=False,return_tensors='pt')
   lengths=ins['attention_mask'].sum(1).tolist()
   assert max(lengths)<=512,(name,max(lengths))
   with torch.inference_mode(): probs=model(**ins).logits.softmax(-1).tolist()
   for (k,start,end,part),length,prob in zip(batch,lengths,probs):
    r=rowmap[k]; r['segments'].append({'start':start,'end':end,'sha256':sha(part),'n_tokens':length,'scores':{model.config.id2label[j]:v for j,v in enumerate(prob)},'truncated':False})
    if len(r['segments'])==counts[k]:m['rows'].append(r)
   if i%(a.batch*5)==0: save(); print(name,len(m['rows']),"/",len(work),flush=True)
  save(); print(name,'complete',len(m['rows']),flush=True)
  del model,tok
 assert all(len(report['models'][name]['rows'])==len(work) for name in a.models)
 report['status']='complete';save()
if __name__=='__main__':main()
