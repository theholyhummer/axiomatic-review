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
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 r=json.loads(a.report.read_text(encoding='utf-8'))
 assert r['range']=='proposition-0-through-24'
 assert r['proof_tables']==120,(r['proof_tables'],120)
 assert r['formatted_count']==53,(r['formatted_count'],53)
 assert r['skipped_count']==17,(r['skipped_count'],17)
 assert r.get('nested_linear_count')==1,(r.get('nested_linear_count'),1)
 assert r.get('division_text_repair_count')==5,r.get('division_text_repair_count')
 assert {x['pid'] for x in r.get('division_text_repairs',[])}=={'1021C73C','2DC8EE83','05089C6F','111F77C0','09FB1899'}
 assert r.get('page_break_before_divisions')==['2ADEE208']
 assert r.get('table_page_break_before_divisions')==['2ADEE208']
 expected_tail={20:3,21:2,22:1,23:0,24:1}
 got_tail={n:sum(1 for x in r['formatted'] if x.get('proposition')==n) for n in expected_tail}
 assert got_tail==expected_tail,(got_tail,expected_tail)
 required_tail={'226BB4C3','2ADEE208','1021C73C','2DC8EE83','05089C6F','111F77C0','09FB1899'}
 assert {x['pid'] for x in r['formatted'] if x.get('proposition') in expected_tail}==required_tail
 assert r.get('proposition_20_24_counts')=={str(k):v for k,v in expected_tail.items()}
 assert r['visible_text_and_paraids_preserved'] is True
 with ZipFile(a.word) as z:
  assert z.testzip() is None
  root=E.fromstring(z.read('word/document.xml'))
 counts={n:sum(1 for t in root.iter(W+'tbl') if cap(t)==n) for n in ('PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof')}
 merges=sum(1 for x in r['formatted'] if x['merge'])
 assert counts['PropositionExhaustiveDivision']==r['formatted_count'],counts
 assert counts['PropositionDivisionConnector']==r['formatted_count']+merges,counts
 assert counts['PropositionDivisionBranchProof']==2*r['formatted_count'],counts
 guard=next((p for p in root.iter(W+'p') if p.get(PID)=='2ADEE208'),None)
 assert guard is not None
 assert guard.find(W+'pPr/'+W+'pageBreakBefore') is not None
 body=root.find(W+'body')
 target=next((x for x in list(body) if x.tag==W+'tbl' and any(p.get(PID)=='2ADEE208' for p in x.iter(W+'p'))),None)
 assert target is not None
 ti=body.index(target);assert ti>0
 prev=body[ti-1]
 assert prev.tag==W+'p' and any(br.get(W+'type')=='page' for br in prev.iter(W+'br'))
 ids={p.get(PID) for p in root.iter(W+'p') if p.get(PID)}
 needed={x['pid'] for x in r['formatted']}|{x['pid'] for x in r['skipped']}|{x['pid'] for x in r.get('nested_linear',[])}
 assert not(needed-ids),sorted(needed-ids)
 for t in root.iter(W+'tbl'):
  if cap(t)!='PropositionExhaustiveDivision':continue
  rr=t.findall(W+'tr');assert len(rr)==1
  cc=rr[0].findall(W+'tc');assert len(cc)==2
  for c in cc:
   proofs=[x for x in c.iter(W+'tbl') if cap(x)=='PropositionDivisionBranchProof']
   assert len(proofs)==1
 print(json.dumps({'status':'ok','formatted':r['formatted_count'],'skipped':r['skipped_count'],'nested_linear':r.get('nested_linear_count',0),'merges':merges,'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest(),**counts},ensure_ascii=False))
if __name__=='__main__':main()
