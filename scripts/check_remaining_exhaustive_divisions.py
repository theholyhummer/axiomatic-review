#!/usr/bin/env python3
import argparse,json,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def txt(x):
 return ''.join((n.text or '') for n in x.iter(W+'t'))
def pstyle(p):
 x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val','') if x is not None else ''
def continuation_counts_after_boundary(root,names):
 body=root.find(W+'body');kids=list(body);start=None
 counts={n:0 for n in names}
 for i,ch in enumerate(kids):
  if ch.tag==W+'p' and start is None and pstyle(ch)=='Heading1' and txt(ch).strip()=='الباب الثاني':
   start=i
  if start is None or i<start or ch.tag!=W+'tbl':
   continue
  for t in ch.iter(W+'tbl'):
   cp=cap(t)
   if cp in counts:counts[cp]+=1
 if start is None:raise AssertionError('post-proposition boundary الباب الثاني not found')
 return counts
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--qabli-report',type=Path,required=True);ap.add_argument('--proposition-report',type=Path,required=True);a=ap.parse_args()
 r=json.loads(a.report.read_text(encoding='utf-8'));q=json.loads(a.qabli_report.read_text(encoding='utf-8'));p=json.loads(a.proposition_report.read_text(encoding='utf-8'))
 assert r['range']=='after-proposition-35-through-end-of-book'
 assert r['proof_tables']>0
 limit=r.get('page_safe_max_region_rows');assert isinstance(limit,int) and 1<=limit<=12,limit
 unsafe=[x for x in r['formatted'] if x.get('region_rows',limit+1)>limit]
 assert not unsafe,unsafe[:3]
 linear=[x for x in r['skipped'] if x.get('reason')=='page_unsafe_parallel_branch_kept_linear']
 assert r.get('page_safe_linear_count')==len(linear),(r.get('page_safe_linear_count'),len(linear))
 assert all(x.get('region_rows',0)>limit for x in linear),linear[:3]
 assert r['visible_text_and_paraids_preserved'] is True
 assert all(x.get('rows',0)>0 for x in r.get('empty_fitch_shells_removed',[]))
 assert r.get('empty_fitch_shell_rows_removed',0)==sum(x['rows'] for x in r.get('empty_fitch_shells_removed',[]))
 with ZipFile(a.word) as z:
  assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 continuation_names=('ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof')
 scoped=continuation_counts_after_boundary(root,continuation_names)
 counts={**scoped,
   'QabliExhaustiveDivision':sum(1 for t in root.iter(W+'tbl') if cap(t)=='QabliExhaustiveDivision'),
   'PropositionExhaustiveDivision':sum(1 for t in root.iter(W+'tbl') if cap(t)=='PropositionExhaustiveDivision')}
 empty=[(cap(t),len(t.findall(W+'tr'))) for t in root.iter(W+'tbl') if cap(t) in {'EarlyFitchContinuous','WaslFitchThroughTen','WaslFitchTenToTwenty','WaslFitchTwentyToThirtyFive','ChapterTwoHalfFitch','ObligationFitch','EthicsFitch'} and not ''.join((x.text or '') for x in t.iter(W+'t')).strip()]
 assert not empty,empty
 merges=sum(1 for x in r['formatted'] if x['merge'])
 n=r['formatted_count']
 assert counts['ContinuationExhaustiveDivision']==n,counts
 assert counts['ContinuationDivisionConnector']==n+merges,counts
 assert counts['ContinuationDivisionBranchProof']==2*n,counts
 assert counts['QabliExhaustiveDivision']==q['formatted_count'],counts
 assert counts['PropositionExhaustiveDivision']==p['formatted_count'],counts
 ids={x.get(PID) for x in root.iter(W+'p') if x.get(PID)}
 needed={x['pid'] for x in r['formatted']}|{x['pid'] for x in r['skipped']}
 assert not(needed-ids),sorted(needed-ids)
 assert any(x['caption']=='WaslFitchTwentyToThirtyFive' for x in r['formatted'])
 prefix_global={name:sum(1 for t in root.iter(W+'tbl') if cap(t)==name)-counts[name] for name in continuation_names}
 print(json.dumps({'status':'ok','continuation_divisions':n,'page_safe_linear':len(linear),'page_safe_max_region_rows':limit,'merges':merges,'qabli_preserved':q['formatted_count'],'proposition_preserved':p['formatted_count'],'preserved_pre_boundary_continuation_geometry':prefix_global,'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest(),**counts},ensure_ascii=False))
if __name__=='__main__':main()
