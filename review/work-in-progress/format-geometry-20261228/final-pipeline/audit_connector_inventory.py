#!/usr/bin/env python3
"""Direct raw source inventory of verified native blank DivisionConnector tables.
Compare generations before any formatting: prove changed connector count originates
in actual merged source, not arrow presentation transformation."""
import argparse,hashlib,json,sys,collections
from pathlib import Path
from zipfile import ZipFile
sys.path.insert(0,str(Path(__file__).parents[1]/'geometry-work'))
from connector_arrows import sig,SPLIT,RETURN
from structural_audit_streaming import top_blocks,q,IDs,txt
def inspect(f):
 rec=[];other=[];prev=None;pending=[]
 with ZipFile(f)as z:
  for i,b in enumerate(top_blocks(z)):
   ids=IDs(b)
   if ids:
    for k in pending:k['next_anchored_block']=ids[0]
    pending=[]
   for t in b.iter(q('tbl')):
    cap=t.find(q('tblPr')+'/'+q('tblCaption'));name=cap.get(q('val'),'')if cap is not None else ''
    if 'DivisionConnector'not in name:continue
    s=sig(t);ok=s in [SPLIT,RETURN] and not txt(t).strip() and not IDs(t)and not any(True for _ in t.iter(q('drawing')))and sum(1 for _ in t.iter(q('tbl')))==1
    r={'top_level_index':i,'caption':name,'kind':'split'if s==SPLIT else'return'if s==RETURN else'other','previous_anchored_block':prev,'containing_anchor':ids[0]if ids else None,'next_anchored_block':None}
    (rec if ok else other).append(r);pending.append(r)
   if ids:prev=ids[-1]
 return rec,other
def main(a):
 x,xo=inspect(a.old);y,yo=inspect(a.new)
 def key(r):return (r['kind'],r['previous_anchored_block'],r['containing_anchor'],r['next_anchored_block'])
 xc=collections.Counter(key(r)for r in x);yc=collections.Counter(key(r)for r in y)
 report={'old_raw_source_sha':hashlib.sha256(a.old.read_bytes()).hexdigest(),'new_raw_source_sha':hashlib.sha256(a.new.read_bytes()).hexdigest(),'old_raw_verified_blank_connector_count':len(x),'new_raw_verified_blank_connector_count':len(y),'delta_before_formatting':len(y)-len(x),'old_other_division_connectors':xo,'new_other_division_connectors':yo,'old_kind_counts':dict(collections.Counter(r['kind']for r in x)),'new_kind_counts':dict(collections.Counter(r['kind']for r in y)),'contexts_only_old':[(str(k),v)for k,v in (xc-yc).items()],'contexts_only_new':[(str(k),v)for k,v in (yc-xc).items()],'old_records':x,'new_records':y}
 a.report.write_text(json.dumps(report,ensure_ascii=False,indent=2));print(json.dumps({k:v for k,v in report.items()if k not in ['old_records','new_records','contexts_only_old','contexts_only_new','old_other_division_connectors','new_other_division_connectors']},ensure_ascii=False))
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('old',type=Path);p.add_argument('new',type=Path);p.add_argument('report',type=Path);main(p.parse_args())
