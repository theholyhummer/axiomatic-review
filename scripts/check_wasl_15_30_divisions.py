#!/usr/bin/env python3
import argparse,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
LABELS=['15','16','17','18','19','20','21','21.5','22','23','24','25','26','27','27.5','28','29','30']
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--repo',type=Path,default=Path('.'));a=ap.parse_args()
 report=json.loads(a.report.read_text(encoding='utf-8'))
 sections=[json.loads(x) for x in (a.repo/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
 wanted=[x for x in sections if x.get('kind')=='connection' and str(x.get('label')) in LABELS]
 assert [str(x['label']) for x in wanted]==LABELS,[x.get('label') for x in wanted]
 starts={x['start'] for x in wanted};nexts={}
 for i,x in enumerate(sections[:-1]):
  if x in wanted:nexts[x['start']]=sections[i+1]['start']
 needed=starts|set(nexts.values());anchors={}
 for line in (a.repo/'data/paragraphs.jsonl').open(encoding='utf-8'):
  r=json.loads(line)
  if r['id'] in needed:anchors[r['id']]=r['para_id']
 with ZipFile(a.word) as z:assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 body=root.find(W+'body');kids=list(body)
 def pos(pid):
  for i,ch in enumerate(kids):
   if any(p.get(PID)==pid for p in ch.iter(W+'p')):return i
  raise ValueError('missing boundary '+pid)
 formatted={x['pid']:x for x in report['formatted']};skipped={x['pid']:x for x in report['skipped']};nested={x['pid']:x for x in report.get('nested_linear',[])}
 rows=[]
 for x in wanted:
  label=str(x['label']);a0=pos(anchors[x['start']]);b0=pos(anchors[nexts[x['start']]]);region=kids[a0:b0]
  pids={p.get(PID) for ch in region for p in ch.iter(W+'p') if p.get(PID)}
  actual=sum(1 for ch in region for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision')
  expected=sum(pid in pids for pid in formatted)
  assert actual==expected,(label,actual,expected)
  reasons={}
  for pid in pids:
   if pid in skipped:reasons[skipped[pid]['reason']]=reasons.get(skipped[pid]['reason'],0)+1
   if pid in nested:reasons['nested_inside_half_page_branch_kept_linear']=reasons.get('nested_inside_half_page_branch_kept_linear',0)+1
  rows.append({'connection':label,'divisions':actual,'linear_candidates_by_reason':reasons})
 out={'status':'verified','range':'connections-15-through-30-including-fractional-connections','connections':LABELS,'division_count':sum(x['divisions'] for x in rows),'per_connection':rows,'page_safe_max_region_rows':report.get('page_safe_max_region_rows')}
 assert out['division_count']>0
 a.out.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
