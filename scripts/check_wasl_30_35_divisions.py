#!/usr/bin/env python3
import argparse,json
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
LABELS=['30','31','31.5','32','33','34','35']
EXPECTED={
 '30':{'5DB879AE','0DD1A450','6F12CB2D'},
 '31':{'34517200','43B57654','666B21D0'},
 '31.5':{'60A087D4','03C69636','2E15EE9D','52486754','36783825','5CDB23E6','15161A42'},
 '32':{'1EE78980'},
 '33':set(),
 '34':{'79A37CB9','66E8D4E3'},
 '35':{'3ADAD092'},
}
FORCE_LINEAR={'025B54D6','0377A339','6FED1ED0','5D89FDEC','11DF2F6A','2E4B59FB','01C8FE31','1F47D282','10348DA5','3470A4E1','14DC4A2B','032C2F79'}
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--repo',type=Path,default=Path('.'));a=ap.parse_args()
 report=json.loads(a.report.read_text(encoding='utf-8'))
 sections=[json.loads(x) for x in (a.repo/'data/sections.jsonl').read_text(encoding='utf-8').splitlines() if x.strip()]
 wanted=[x for x in sections if x.get('kind')=='connection' and str(x.get('label')) in LABELS]
 assert [str(x['label']) for x in wanted]==LABELS,[x.get('label') for x in wanted]
 nexts={}
 for i,x in enumerate(sections[:-1]):
  if x in wanted:nexts[x['start']]=sections[i+1]['start']
 needed={x['start'] for x in wanted}|set(nexts.values());anchors={}
 for line in (a.repo/'data/paragraphs.jsonl').open(encoding='utf-8'):
  r=json.loads(line)
  if r['id'] in needed:anchors[r['id']]=r['para_id']
 with ZipFile(a.word) as z:assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 body=root.find(W+'body');kids=list(body)
 def pos(pid):
  for i,ch in enumerate(kids):
   if any(p.get(PID)==pid for p in ch.iter(W+'p')):return i
  raise ValueError('missing boundary '+pid)
 formatted={x['pid']:x for x in report['formatted']}
 skipped={x['pid']:x for x in report['skipped']}
 rows=[];all_actual=set()
 for x in wanted:
  label=str(x['label']);a0=pos(anchors[x['start']]);b0=pos(anchors[nexts[x['start']]]);region=kids[a0:b0]
  pids={p.get(PID) for ch in region for p in ch.iter(W+'p') if p.get(PID)}
  actual={pid for pid in pids if pid in formatted}
  assert actual==EXPECTED[label],(label,sorted(actual),sorted(EXPECTED[label]))
  table_count=sum(1 for ch in region for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision')
  assert table_count==len(actual),(label,table_count,len(actual))
  all_actual|=actual
  rows.append({'connection':label,'divisions':len(actual),'formatted_pids':sorted(actual)})
 expected_all=set().union(*EXPECTED.values())
 assert all_actual==expected_all,(sorted(all_actual),sorted(expected_all))
 assert sum(len(v) for v in EXPECTED.values())==17
 for pid in FORCE_LINEAR:
  assert pid not in formatted,pid
  assert skipped.get(pid,{}).get('reason')=='authorial_multibranch_or_inline_case_kept_linear',(pid,skipped.get(pid))
 out={'status':'verified','range':'connections-30-through-35-including-31.5','connections':LABELS,'division_count':17,'per_connection':rows,'forced_linear_pids':sorted(FORCE_LINEAR),'page_safe_max_region_rows':report.get('page_safe_max_region_rows')}
 a.out.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
