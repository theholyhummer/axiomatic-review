from pathlib import Path
import argparse,hashlib,json,os,fcntl,gc
p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--threads',type=int,default=3);args=p.parse_args()
R=Path(__file__).resolve().parent
os.environ['TRANSFORMERS_OFFLINE']='1';os.environ['HF_HUB_OFFLINE']='1';os.environ['TOKENIZERS_PARALLELISM']='false'
H=lambda x:hashlib.sha256(x).hexdigest(); M=[dict(name='farras',repo='Rashidbm/farras-xlmr-arabic-ai-detector',revision='6d42980a1da9d879b195d35e55d44e671404176b',sha256='288da0366ba34462ab1cf0cbbfc9b2ebf628edb0768de6f5e189771c831d8c2b'),dict(name='arabert',repo='nawaf11570/arabic-ai-arabert',revision='c6378eec16e00ff496765a08edeed27e0f030aab',sha256='09b9c696070c49b0ee6364228d26f3d81aa5481a0bb1754f1710d541200f94a8')]
raw=args.input.read_bytes();rows=json.loads(raw);assert isinstance(rows,list)
result=dict(input_sha256=H(raw),model_manifest=M,count=len(rows),models={})
with open(R/'.models.lock','w') as f:
 fcntl.flock(f,fcntl.LOCK_EX)
 import torch
 from transformers import AutoTokenizer,AutoModelForSequenceClassification
 torch.set_num_threads(args.threads);torch.set_num_interop_threads(1)
 for m in M:
  name=m['name'];d=R/'models'/name;assert H((d/'model.safetensors').read_bytes())==m['sha256']
  tok=AutoTokenizer.from_pretrained(d,local_files_only=True,use_fast=True);model=AutoModelForSequenceClassification.from_pretrained(d,local_files_only=True).eval()
  limit=512-tok.num_special_tokens_to_add(pair=False);recs=[]
  for row in rows:
   s=row['text'];x=tok(s,add_special_tokens=False,return_offsets_mapping=True,truncation=False);ids=x['input_ids'];offsets=x['offset_mapping'];wins=[]
   for start in range(0,max(1,len(ids)),limit):
    end=min(len(ids),start+limit);seq=tok.build_inputs_with_special_tokens(ids[start:end]);inp=torch.tensor([seq]);assert len(seq)<=512
    with torch.inference_mode():probs=model(input_ids=inp,attention_mask=torch.ones_like(inp)).logits.softmax(-1)[0].tolist()
    wins.append(dict(start_token=start,end_token=end,start_char=offsets[start][0] if ids else 0,end_char=offsets[end-1][1] if ids else 0,input_tokens=len(seq),scores={model.config.id2label[i]:v for i,v in enumerate(probs)},token_ids_sha256=H(json.dumps(ids[start:end],separators=(',',':')).encode())))
   recs.append(dict(anchor=row['anchor'],version=row['version'],text_sha256=H(s.encode()),characters=len(s),body_tokens=len(ids),windows=wins,untruncated=True));assert wins[-1]['end_token']==len(ids)
   if len(recs)%10==0:print(name,len(recs),len(rows),flush=True)
  result['models'][name]=recs;tmp=args.output.with_suffix(args.output.suffix+'.tmp');tmp.write_text(json.dumps(result,ensure_ascii=False,indent=2));tmp.replace(args.output);print(name,len(recs),'complete',flush=True)
  del model,tok; gc.collect()
