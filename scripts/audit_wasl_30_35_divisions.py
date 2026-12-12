#!/usr/bin/env python3
import argparse,importlib.util,json
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
spec=importlib.util.spec_from_file_location("div",HERE/"apply_remaining_exhaustive_divisions.py")
div=importlib.util.module_from_spec(spec);spec.loader.exec_module(div)
W=div.W;PID=div.PID
LABELS=['30','31','31.5','32','33','34','35']

def source_ranges():
 sections=[json.loads(x) for x in (ROOT/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
 wanted=[x for x in sections if x.get('kind')=='connection' and str(x.get('label')) in LABELS]
 assert [str(x['label']) for x in wanted]==LABELS,[x.get('label') for x in wanted]
 nexts={}
 for i,x in enumerate(sections[:-1]):
  if x in wanted:nexts[x['start']]=sections[i+1]['start']
 needed={x['start'] for x in wanted}|set(nexts.values());anchors={}
 for line in (ROOT/'data/paragraphs.jsonl').open(encoding='utf-8'):
  r=json.loads(line)
  if r['id'] in needed:anchors[r['id']]=r['para_id']
 return [(str(x['label']),anchors[x['start']],anchors[nexts[x['start']]]) for x in wanted]

def pos(kids,pid):
 for i,ch in enumerate(kids):
  if any(p.get(PID)==pid for p in ch.iter(W+'p')):return i
 raise ValueError('missing boundary '+pid)

def scoped_tables(root):
 body=root.find(W+'body');kids=list(body);out=[]
 for label,lo,hi in source_ranges():
  a=pos(kids,lo);b=pos(kids,hi)
  out.append((label,[ch for ch in kids[a:b] if ch.tag==W+'tbl' and div.cap(ch) in div.TARGET_CAPS]))
 return out

def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
 with ZipFile(a.word) as z:root=E.fromstring(z.read('word/document.xml'))
 existing={k:0 for k in LABELS};tables={k:0 for k in LABELS}
 for label,ts in scoped_tables(root):
  tables[label]=len(ts)
  existing[label]=sum(1 for t in ts for x in t.iter(W+'tbl') if div.cap(x)=='ContinuationExhaustiveDivision')
 work=deepcopy(root);removed=div.strip_empty_fitch_shells(work);stripped=div.strip_existing(work)
 result={'status':'audit','range':'connections-30-through-35-including-31.5','connections':LABELS,'tables_by_connection':tables,'existing_divisions_by_connection':existing,'empty_shells_removed_in_memory':removed,'existing_divisions_stripped_in_memory':stripped,'candidates':[]}
 for label,ts in scoped_tables(work):
  for t in ts:
   rs=div.rows(t)
   for pi,r in enumerate(rs):
    if r['n'] is None or not div.explicit_candidate(r):continue
    st=div.structure(rs,pi)
    item={'connection':label,'caption':div.cap(t),'pid':r['pid'],'step':r['n'],'depth':r['depth'],'text':r['text'],'structure':None}
    if st is not None:
     m=div.parallel_metrics(rs,st,r['depth'])
     item['structure']={'kind':st['kind'],'merge':st['merge'],'branch1_first':rs[st['a']]['n'],'branch2_first':rs[st['b']]['n'],'common_step':rs[st['e']]['n'] if st['e']<len(rs) else None,**m}
    else:
     item['context']=[{'step':x['n'],'pid':x['pid'],'depth':x['depth'],'opening':x['opening'],'case_start':div.case_start(x['text']),'synthesis':div.synthesis(x['text']),'text':x['text']} for x in rs[pi:min(len(rs),pi+18)]]
    result['candidates'].append(item)
 result['candidate_count']=len(result['candidates'])
 result['structured_count']=sum(x['structure'] is not None for x in result['candidates'])
 result['unstructured_count']=sum(x['structure'] is None for x in result['candidates'])
 result['structured_by_connection']={k:sum(x['connection']==k and x['structure'] is not None for x in result['candidates']) for k in LABELS}
 result['unstructured_by_connection']={k:sum(x['connection']==k and x['structure'] is None for x in result['candidates']) for k in LABELS}
 a.out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:v for k,v in result.items() if k!='candidates'},ensure_ascii=False))
if __name__=='__main__':main()
