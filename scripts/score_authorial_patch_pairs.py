#!/usr/bin/env python3
"""Score old/new authorial prose patch pairs with the same real Arabic detectors."""
from __future__ import annotations
import argparse,json
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data/paragraphs.jsonl'

def source_texts():
    out={}
    for line in DATA.read_text(encoding='utf-8').splitlines():
        if not line: continue
        x=json.loads(line);pid=x.get('para_id')
        if pid and x.get('text'): out[pid]=x['text']
    return out

def parse_model_specs():
    from audit_arabic_ai_models import DEFAULT_MODELS
    return list(DEFAULT_MODELS)

def score(model_id, ai_index, texts, batch_size=32, max_length=256):
    import torch
    from transformers import AutoModelForSequenceClassification,AutoTokenizer
    tok=AutoTokenizer.from_pretrained(model_id)
    model=AutoModelForSequenceClassification.from_pretrained(model_id)
    model.eval()
    dev=torch.device('cuda' if torch.cuda.is_available() else 'cpu')
    model.to(dev)
    out=[]
    with torch.inference_mode():
        for i in range(0,len(texts),batch_size):
            enc=tok(texts[i:i+batch_size],return_tensors='pt',padding=True,truncation=True,max_length=max_length)
            enc={k:v.to(dev) for k,v in enc.items()}
            probs=torch.softmax(model(**enc).logits,dim=-1)[:,ai_index].detach().cpu().tolist()
            out.extend(float(x) for x in probs)
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('patches',type=Path)
    ap.add_argument('--report',type=Path,required=True)
    ap.add_argument('--max-model-regression',type=float,default=0.015)
    ap.add_argument('--min-ensemble-drop',type=float,default=0.0)
    a=ap.parse_args()
    payload=json.loads(a.patches.read_text(encoding='utf-8'))
    records=payload['records'] if isinstance(payload,dict) else payload
    source=source_texts()
    texts=[]
    for r in records:
        old=r.get('old') or source.get(r['para_id'])
        if not old: raise SystemExit('missing source text for '+r['para_id'])
        r['_resolved_old']=old
        texts.extend([old,r['new']])
    raw={}
    for model_id,ai_index in parse_model_specs():
        raw[model_id]=score(model_id,ai_index,texts)
    rows=[]
    for i,r in enumerate(records):
        before={};after={};deltas={};fail=[]
        for m,vals in raw.items():
            b=vals[2*i];n=vals[2*i+1]
            before[m]=round(b,6);after[m]=round(n,6);deltas[m]=round(n-b,6)
            if n-b>a.max_model_regression:fail.append('model_regression:'+m)
        be=sum(before.values())/len(before);ae=sum(after.values())/len(after)
        drop=be-ae
        if drop<a.min_ensemble_drop:fail.append('insufficient_ensemble_drop')
        rows.append({
          'para_id':r['para_id'],'genre':r.get('genre'),'before':before,'after':after,'model_deltas':deltas,
          'before_ensemble':round(be,6),'after_ensemble':round(ae,6),'ensemble_drop':round(drop,6),
          'accepted_by_detector':not fail,'failures':fail,'old':r['_resolved_old'],'new':r['new']
        })
    rows.sort(key=lambda x:x['ensemble_drop'],reverse=True)
    result={
      'status':'scored','patch_count':len(rows),
      'accepted_count':sum(x['accepted_by_detector'] for x in rows),
      'improved_count':sum(x['ensemble_drop']>0 for x in rows),
      'worsened_count':sum(x['ensemble_drop']<0 for x in rows),
      'mean_ensemble_drop':round(sum(x['ensemble_drop'] for x in rows)/len(rows),6) if rows else 0,
      'records':rows,
      'policy':'pair triage only; final acceptance still requires semantic gate temporary Word application and full scoped before-after audit'
    }
    a.report.parent.mkdir(parents=True,exist_ok=True)
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps({k:result[k] for k in ('status','patch_count','accepted_count','improved_count','worsened_count','mean_ensemble_drop')},ensure_ascii=False))
    for x in rows: print(json.dumps({k:x[k] for k in ('para_id','ensemble_drop','model_deltas','accepted_by_detector')},ensure_ascii=False))

if __name__=='__main__':main()
