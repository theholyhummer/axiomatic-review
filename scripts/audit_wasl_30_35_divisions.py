#!/usr/bin/env python3
import argparse,importlib.util,json,re
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("div",HERE/"apply_remaining_exhaustive_divisions.py")
div=importlib.util.module_from_spec(spec);spec.loader.exec_module(div)
W=div.W;PID=div.PID
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
LABELS=['30','31','31.5','32','33','34','35']
CANONICAL={'30':40,'31':41,'31.5':42,'32':43,'33':44,'34':45,'35':46}
def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def style(p):
 q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val','') if q is not None else ''
def canonical_ranges(root):
 body=root.find(W+'body');kids=list(body);heads={}
 for i,ch in enumerate(kids):
  for p in ch.iter(W+'p'):
   if style(p)!='Heading3':continue
   m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
   if not m:continue
   n=int(m.group(1).translate(DIG))
   if 40<=n<=47 and n not in heads:heads[n]=i
 missing=[n for n in range(40,48) if n not in heads]
 assert not missing,('missing canonical boundaries',missing)
 return kids,[(label,heads[CANONICAL[label]],heads[CANONICAL[label]+1]) for label in LABELS]
def scoped_tables(root):
 kids,ranges=canonical_ranges(root);out=[]
 for label,a,b in ranges:
  out.append((label,[ch for ch in kids[a:b] if ch.tag==W+'tbl' and div.cap(ch) in div.TARGET_CAPS]))
 return out
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
 with ZipFile(a.word) as z:assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 existing={k:0 for k in LABELS};tables={k:0 for k in LABELS}
 for label,ts in scoped_tables(root):
  tables[label]=len(ts);existing[label]=sum(1 for t in ts for x in t.iter(W+'tbl') if div.cap(x)=='ContinuationExhaustiveDivision')
 work=deepcopy(root);removed=div.strip_empty_fitch_shells(work);stripped=div.strip_existing(work)
 result={'status':'audit','range':'canonical-connections-40-through-46-formerly-legacy-30-through-35','legacy_connections':LABELS,'canonical_connections':[CANONICAL[x] for x in LABELS],'tables_by_legacy_connection':tables,'existing_divisions_by_legacy_connection':existing,'empty_shells_removed_in_memory':removed,'existing_divisions_stripped_in_memory':stripped,'candidates':[]}
 for label,ts in scoped_tables(work):
  for t in ts:
   rs=div.rows(t)
   for pi,row in enumerate(rs):
    if row['n'] is None or not div.explicit_candidate(row):continue
    st=div.structure(rs,pi)
    item={'legacy_connection':label,'canonical_connection':CANONICAL[label],'caption':div.cap(t),'pid':row['pid'],'step':row['n'],'depth':row['depth'],'text':row['text'],'structure':None}
    if st is not None:
     m=div.parallel_metrics(rs,st,row['depth']);item['structure']={'kind':st['kind'],'merge':st['merge'],'branch1_first':rs[st['a']]['n'],'branch2_first':rs[st['b']]['n'],'common_step':rs[st['e']]['n'] if st['e']<len(rs) else None,**m}
    else:item['context']=[{'step':x['n'],'pid':x['pid'],'depth':x['depth'],'opening':x['opening'],'case_start':div.case_start(x['text']),'synthesis':div.synthesis(x['text']),'text':x['text']} for x in rs[pi:min(len(rs),pi+18)]]
    result['candidates'].append(item)
 result['candidate_count']=len(result['candidates']);result['structured_count']=sum(x['structure'] is not None for x in result['candidates']);result['unstructured_count']=sum(x['structure'] is None for x in result['candidates'])
 result['structured_by_legacy_connection']={k:sum(x['legacy_connection']==k and x['structure'] is not None for x in result['candidates']) for k in LABELS}
 result['unstructured_by_legacy_connection']={k:sum(x['legacy_connection']==k and x['structure'] is None for x in result['candidates']) for k in LABELS}
 a.out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps({k:v for k,v in result.items() if k!='candidates'},ensure_ascii=False))
if __name__=='__main__':main()
