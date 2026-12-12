#!/usr/bin/env python3
import argparse,importlib.util,json,re
from copy import deepcopy
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E

HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("div",HERE/"apply_remaining_exhaustive_divisions.py")
div=importlib.util.module_from_spec(spec);spec.loader.exec_module(div)
W=div.W;M=div.M;PID=div.PID
DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩۰۱۲۳۴۵۶۷۸۹','01234567890123456789')
WANTED=set(range(45,56))

def txt(x): return ''.join((n.text or '') for n in x.iter() if n.tag in (W+'t',M+'t'))
def style(p):
 x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val','') if x is not None else ''
def heading_number(s):
 m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)', ' '.join(s.split()))
 return int(m.group(1).translate(DIG)) if m else None
def body_heads(root):
 body=root.find(W+'body');kids=list(body);out=[]
 for i,ch in enumerate(kids):
  if ch.tag!=W+'p':continue
  s=' '.join(txt(ch).split());st=style(ch);n=heading_number(s)
  if st.startswith('Heading') and s:
   out.append({'index':i,'style':st,'pid':ch.get(PID),'text':s,'wasl':n})
 return kids,out
def scoped_bounds(kids,heads):
 wasl=[h for h in heads if h['style']=='Heading3' and h['wasl'] is not None]
 out={}
 for h in wasl:
  n=h['wasl']
  if n not in WANTED:continue
  end=len(kids)
  for q in heads:
   if q['index']<=h['index']:continue
   if q['style'] in ('Heading1','Heading2','Heading3'):
    end=q['index'];break
  out[n]=(h['index'],end,h)
 return out
def selected_tables(kids,a,b):
 return [ch for ch in kids[a:b] if ch.tag==W+'tbl' and div.cap(ch) in div.TARGET_CAPS]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
 main_report=json.loads(a.report.read_text(encoding='utf-8'))
 with ZipFile(a.word) as z:root=E.fromstring(z.read('word/document.xml'))
 kids,heads=body_heads(root);bounds=scoped_bounds(kids,heads)
 visible=[h for h in heads if h['style']=='Heading3' and h['wasl'] is not None]
 result={
  'status':'audit',
  'boundary_source':'actual Word Heading3 titles',
  'range':'word-connections-45-through-55',
  'requested_connections':list(range(45,56)),
  'available_word_connections':[h['wasl'] for h in visible if 40<=h['wasl']<=60],
  'missing_requested_connections':[n for n in range(45,56) if n not in bounds],
  'per_connection':[],
  'candidates':[]
 }
 formatted={x['pid']:x for x in main_report['formatted']}
 for n in range(45,56):
  if n not in bounds:
   result['per_connection'].append({'connection':n,'present':False});continue
  a0,b0,h=bounds[n];ts=selected_tables(kids,a0,b0)
  pids={p.get(PID) for ch in kids[a0:b0] for p in ch.iter(W+'p') if p.get(PID)}
  existing=sum(1 for t in ts for q in t.iter(W+'tbl') if div.cap(q)=='ContinuationExhaustiveDivision')
  current=sorted(pid for pid in pids if pid in formatted)
  result['per_connection'].append({'connection':n,'present':True,'heading_pid':h['pid'],'heading_text':h['text'],'table_count':len(ts),'existing_divisions':existing,'formatted_pids_from_report':current})
 work=deepcopy(root);div.strip_empty_fitch_shells(work);div.strip_existing(work)
 wkids,wheads=body_heads(work);wbounds=scoped_bounds(wkids,wheads)
 for n in range(45,56):
  if n not in wbounds:continue
  a0,b0,_=wbounds[n]
  for t in selected_tables(wkids,a0,b0):
   rs=div.rows(t)
   for pi,r in enumerate(rs):
    if r['n'] is None or not div.explicit_candidate(r):continue
    st=div.structure(rs,pi);item={'connection':n,'caption':div.cap(t),'pid':r['pid'],'step':r['n'],'depth':r['depth'],'text':r['text'],'structure':None}
    if st is not None:
     item['structure']={'kind':st['kind'],'merge':st['merge'],'branch1_first':rs[st['a']]['n'],'branch2_first':rs[st['b']]['n'],'common_step':rs[st['e']]['n'] if st['e']<len(rs) else None,**div.parallel_metrics(rs,st,r['depth'])}
    else:
     item['context']=[{'step':x['n'],'pid':x['pid'],'depth':x['depth'],'opening':x['opening'],'case_start':div.case_start(x['text']),'synthesis':div.synthesis(x['text']),'text':x['text']} for x in rs[pi:min(len(rs),pi+18)]]
    result['candidates'].append(item)
 result['candidate_count']=len(result['candidates'])
 result['structured_count']=sum(x['structure'] is not None for x in result['candidates'])
 result['unstructured_count']=sum(x['structure'] is None for x in result['candidates'])
 result['structured_by_connection']={str(n):sum(x['connection']==n and x['structure'] is not None for x in result['candidates']) for n in range(45,56)}
 result['unstructured_by_connection']={str(n):sum(x['connection']==n and x['structure'] is None for x in result['candidates']) for n in range(45,56)}
 a.out.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
 print(json.dumps({k:v for k,v in result.items() if k!='candidates'},ensure_ascii=False))
if __name__=='__main__':main()
