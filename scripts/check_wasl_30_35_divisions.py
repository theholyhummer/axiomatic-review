#!/usr/bin/env python3
import argparse,json,re
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId';DIG=str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')
LABELS=['30','31','31.5','32','33','34','35'];CANONICAL={'30':40,'31':41,'31.5':42,'32':43,'33':44,'34':45,'35':46}
EXPECTED={
 '30':{'5DB879AE','0DD1A450','6F12CB2D'},'31':{'34517200','43B57654','666B21D0'},'31.5':{'60A087D4','03C69636','2E15EE9D','52486754','36783825','5CDB23E6','15161A42'},'32':{'1EE78980'},'33':set(),'34':{'79A37CB9','66E8D4E3'},'35':{'3ADAD092'}}
FORCE_LINEAR={'025B54D6','0377A339','6FED1ED0','5D89FDEC','11DF2F6A','2E4B59FB','01C8FE31','1F47D282','10348DA5','3470A4E1','14DC4A2B','032C2F79'}
def txt(x):return ''.join(t.text or '' for t in x.iter(W+'t')).strip()
def style(p):
 q=p.find(W+'pPr/'+W+'pStyle');return q.get(W+'val','') if q is not None else ''
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);ap.add_argument('--repo',type=Path,default=Path('.'));a=ap.parse_args()
 report=json.loads(a.report.read_text(encoding='utf-8'))
 with ZipFile(a.word) as z:assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 body=root.find(W+'body');kids=list(body);heads={}
 for i,ch in enumerate(kids):
  for p in ch.iter(W+'p'):
   if style(p)!='Heading3':continue
   m=re.fullmatch(r'الوصل\s+([٠-٩0-9]+)',txt(p))
   if m:
    n=int(m.group(1).translate(DIG))
    if 40<=n<=47 and n not in heads:heads[n]=i
 missing=[n for n in range(40,48) if n not in heads];assert not missing,('missing canonical boundaries',missing)
 formatted={x['pid']:x for x in report['formatted']};skipped={x['pid']:x for x in report['skipped']}
 rows=[];all_actual=set()
 for label in LABELS:
  n=CANONICAL[label];region=kids[heads[n]:heads[n+1]]
  pids={p.get(PID) for ch in region for p in ch.iter(W+'p') if p.get(PID)}
  actual={pid for pid in pids if pid in formatted}
  assert actual==EXPECTED[label],(label,n,sorted(actual),sorted(EXPECTED[label]))
  table_count=sum(1 for ch in region for t in ch.iter(W+'tbl') if cap(t)=='ContinuationExhaustiveDivision')
  assert table_count==len(actual),(label,n,table_count,len(actual))
  all_actual|=actual;rows.append({'legacy_connection':label,'canonical_connection':n,'divisions':len(actual),'formatted_pids':sorted(actual)})
 expected_all=set().union(*EXPECTED.values());assert all_actual==expected_all,(sorted(all_actual),sorted(expected_all));assert sum(len(v) for v in EXPECTED.values())==17
 for pid in FORCE_LINEAR:
  assert pid not in formatted,pid
  assert skipped.get(pid,{}).get('reason')=='authorial_multibranch_or_inline_case_kept_linear',(pid,skipped.get(pid))
 out={'status':'verified','range':'canonical-connections-40-through-46-formerly-legacy-30-through-35','legacy_connections':LABELS,'canonical_connections':[CANONICAL[x] for x in LABELS],'division_count':17,'per_connection':rows,'forced_linear_pids':sorted(FORCE_LINEAR),'page_safe_max_region_rows':report.get('page_safe_max_region_rows')}
 a.out.write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':main()
