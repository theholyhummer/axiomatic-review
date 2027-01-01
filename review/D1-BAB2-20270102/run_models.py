"""Pinned local models. Scores are editorial signals, not authorship proof."""
from pathlib import Path
import hashlib, json, os, sys
os.environ.update(TRANSFORMERS_OFFLINE='1',HF_HUB_OFFLINE='1',TOKENIZERS_PARALLELISM='false')
import torch
from transformers import AutoModelForSequenceClassification, AutoTokenizer
R=Path(__file__).resolve().parent
H=lambda x:hashlib.sha256(x if isinstance(x,bytes) else x.encode()).hexdigest()
manifest=json.loads((R/'models-manifest.json').read_text())
source=Path(sys.argv[1]); out=Path(sys.argv[2]); rows=json.loads(source.read_text())
threads=int(sys.argv[3]) if len(sys.argv)>3 else 3
torch.set_num_threads(threads);torch.set_num_interop_threads(1)
res=dict(input_sha256=H(source.read_bytes()),model_manifest=manifest,count=len(rows),models={})
for m in manifest:
 name=m['name']; p=R/'models'/name; assert H((p/'model.safetensors').read_bytes())==m['sha256']
 tok=AutoTokenizer.from_pretrained(str(p),local_files_only=True)
 model=AutoModelForSequenceClassification.from_pretrained(str(p),local_files_only=True).eval().cpu()
 max_body=512-tok.num_special_tokens_to_add()
 labels=model.config.id2label
 results=[]
 for i,row in enumerate(rows):
  txt=row['text']; enc=tok(txt,add_special_tokens=False,return_offsets_mapping=True,truncation=False)
  tokens=enc['input_ids'];offset=enc['offset_mapping']
  ws=[]
  for a in range(0,max(1,len(tokens)),max_body):
   b=min(a+max_body,len(tokens)); ids=tok.build_inputs_with_special_tokens(tokens[a:b]); assert len(ids)<=512
   tt=torch.tensor([ids],dtype=torch.long)
   with torch.inference_mode():
    prob=torch.softmax(model(input_ids=tt,attention_mask=torch.ones_like(tt)).logits,dim=-1)[0].tolist()
   ws.append(dict(start_token=a,end_token=b,start_char=offset[a][0] if b>a else 0,end_char=offset[b-1][1] if b>a else 0,input_tokens=len(ids),scores={labels[j]:p for j,p in enumerate(prob)}))
  assert ws[0]['start_token']==0 and ws[-1]['end_token']==len(tokens) and all(x['end_token']==y['start_token'] for x,y in zip(ws,ws[1:]))
  results.append(dict(anchor=row['anchor'],version=row['version'],text_sha256=H(txt),characters=len(txt),body_tokens=len(tokens),windows=ws,untruncated=True))
  if (i+1)%20==0:print(name,i+1,len(rows),flush=True)
 res['models'][name]=results;out.write_text(json.dumps(res,ensure_ascii=False,indent=2)+'\n'); del model
 print(name,len(rows),'complete',flush=True)
