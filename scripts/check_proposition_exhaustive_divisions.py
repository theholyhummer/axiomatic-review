#!/usr/bin/env python3
import argparse,json,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
ROOT=Path(__file__).resolve().parents[1]
def cap(t):
 x=t.find(W+'tblPr/'+W+'tblCaption');return x.get(W+'val','') if x is not None else ''
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
 r=json.loads(a.report.read_text(encoding='utf-8'))
 assert r['range']=='proposition-0-through-35'
 assert r['proposition_headings']==list(range(36)),r['proposition_headings']
 assert r['proof_tables']==193,(r['proof_tables'],193)
 assert r['formatted_count']==99,(r['formatted_count'],99)
 assert r['skipped_count']==62,(r['skipped_count'],62)
 assert r.get('nested_linear_count')==12,(r.get('nested_linear_count'),12)
 expected_nested_pids=set(["72705401","5B3FE513","75A74C50","345684EB","51B85503","3E88B780","1C397901","701C0F9F","0C243F97","77F476C4","09E3F0B7","7C4207FA"])
 assert {x['pid'] for x in r.get('nested_linear',[])}==expected_nested_pids
 assert r.get('division_text_repair_count')==5,r.get('division_text_repair_count')
 assert {x['pid'] for x in r.get('division_text_repairs',[])}=={'1021C73C','2DC8EE83','05089C6F','111F77C0','09FB1899'}
 assert r.get('page_break_before_divisions')==['2ADEE208']
 assert r.get('table_page_break_before_divisions')==['2ADEE208']
 expected_counts={"0":0,"1":1,"2":0,"3":1,"4":4,"5":5,"6":8,"7":8,"8":0,"9":1,"10":6,"11":3,"12":1,"13":2,"14":3,"15":0,"16":0,"17":2,"18":1,"19":0,"20":3,"21":2,"22":1,"23":0,"24":1,"25":1,"26":0,"27":1,"28":1,"29":1,"30":0,"31":0,"32":0,"33":0,"34":31,"35":11}
 assert r.get('proposition_counts')==expected_counts,(r.get('proposition_counts'),expected_counts)
 required_25_35=set(["03EEEC12","065C8419","0CE87051","0DD02C54","1269D010","1298E29E","14B57EE7","1CA9E8A4","2207C5FE","234BB563","270427C0","282C01AD","2EFFB9F3","3052B54A","32D5328F","365217DD","39801F17","3A69DEFC","3C10BA60","3D0FCE4D","409B2E53","41D7E3EA","4247C0BC","43DE5471","442CA700","4A6FDE90","4C15CBA5","4F925236","51AB666E","52B430C7","54A3A8EA","5A958FF1","5CEC6651","66BC5388","679DCC5F","67BC4F06","69C4BD3D","69EFACE0","6EF234A4","6F438E00","75A89BDE","75A92A63","7647800D","79F49DBD","7A84CB4F","7D5E59A3"])
 assert {x['pid'] for x in r['formatted'] if 25<=x.get('proposition',-1)<=35}==required_25_35
 assert r['visible_text_and_paraids_preserved'] is True
 with ZipFile(a.word) as z:
  assert z.testzip() is None
  root=E.fromstring(z.read('word/document.xml'))
 counts={n:sum(1 for t in root.iter(W+'tbl') if cap(t)==n) for n in ('PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof','ContinuationExhaustiveDivision')}
 merges=sum(1 for x in r['formatted'] if x['merge'])
 assert counts['PropositionExhaustiveDivision']==r['formatted_count'],counts
 assert counts['PropositionDivisionConnector']==r['formatted_count']+merges,counts
 assert counts['PropositionDivisionBranchProof']==2*r['formatted_count'],counts
 remaining=json.loads((ROOT/'review/remaining-exhaustive-division-verification.json').read_text(encoding='utf-8'))
 # Continuation geometry outside the managed proof carriers belongs to
 # independently preserved blocks. Verify its census separately rather
 # than comparing the document-wide count with the managed report.
 from check_remaining_exhaustive_divisions import unmanaged_continuation_geometry
 unmanaged=unmanaged_continuation_geometry(root)
 expected_unmanaged=remaining['preserved_unmanaged_continuation_geometry']
 assert unmanaged==expected_unmanaged,(unmanaged,expected_unmanaged)
 managed=counts['ContinuationExhaustiveDivision']-unmanaged['ContinuationExhaustiveDivision']
 assert managed==remaining['formatted_count'],(counts,unmanaged,remaining['formatted_count'])
 def norm_text(s):
  import unicodedata
  return ''.join(ch for ch in unicodedata.normalize('NFD',s) if unicodedata.category(ch)!='Mn').translate(str.maketrans({'أ':'ا','إ':'ا','آ':'ا','ٱ':'ا','ى':'ي','ؤ':'و','ئ':'ي'}))
 def ptext(p):return ''.join(t.text or '' for t in p.iter(W+'t'))
 def rownum(tr):
  for tc in tr.findall(W+'tc'):
   s=ptext(tc).strip()
   import re
   m=re.match(r'^([0-9٠-٩]+)\\b',s)
   if m:return int(m.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789')))
  return None
 def pstyle(p):
  x=p.find(W+'pPr/'+W+'pStyle');return x.get(W+'val','') if x is not None else ''
 def propnum(p):
  import re
  if p.tag!=W+'p' or pstyle(p)!='Heading3':return None
  m=re.match(r'^القضية\\s+([0-9٠-٩]+)',ptext(p).strip())
  return int(m.group(1).translate(str.maketrans('٠١٢٣٤٥٦٧٨٩','0123456789'))) if m else None
 body=root.find(W+'body');children=list(body)
 guard=next((p for p in root.iter(W+'p') if p.get(PID)=='2ADEE208'),None)
 if guard is None:
  guard=next((p for p in root.iter(W+'p') if 'الانتزاع' in norm_text(ptext(p)) and 'الامكان' in norm_text(ptext(p))),None)
 if guard is None:
  current=None
  for child in children:
   q=propnum(child)
   if q is not None:current=q
   if current==20 and child.tag==W+'tbl' and cap(child)=='MainFitchContinuous':
    for tr in child.findall(W+'tr'):
     if rownum(tr)==38:
      ps=list(tr.iter(W+'p'))
      if ps:guard=ps[-1]
      break
   if guard is not None:break
 assert guard is not None
 assert guard.find(W+'pPr/'+W+'pageBreakBefore') is not None
 outer=guard
 while outer.getparent() is not body and outer.getparent() is not None:outer=outer.getparent()
 if outer.tag==W+'tbl' and any(cap(t)=='PropositionExhaustiveDivision' for t in outer.iter(W+'tbl')):
  target=outer
 else:
  ai=children.index(outer);target=None
  for child in children[ai+1:]:
   if child.tag==W+'tbl' and cap(child) in {'PropositionDivisionConnector','PropositionExhaustiveDivision'}:
    target=child;break
   if child.tag==W+'p' and ptext(child).strip():break
 assert target is not None
 ti=body.index(target);assert ti>0
 prev=body[ti-1]
 assert prev.tag==W+'p' and any(br.get(W+'type')=='page' for br in prev.iter(W+'br'))
 ids={p.get(PID) for p in root.iter(W+'p') if p.get(PID)}
 needed={x['pid'] for x in r['formatted']}|{x['pid'] for x in r['skipped']}|{x['pid'] for x in r.get('nested_linear',[])}
 missing=needed-ids
 if '2ADEE208' in missing:
  assert guard.get(PID) and guard.get(PID)!='2ADEE208'
  missing=missing-{'2ADEE208'}
 assert not missing,sorted(missing)
 for t in root.iter(W+'tbl'):
  if cap(t)!='PropositionExhaustiveDivision':continue
  rr=t.findall(W+'tr');assert len(rr)==1
  cc=rr[0].findall(W+'tc');assert len(cc)==2
  for c in cc:
   proofs=[x for x in c.iter(W+'tbl') if cap(x)=='PropositionDivisionBranchProof']
   assert len(proofs)==1
 print(json.dumps({'status':'ok','formatted':r['formatted_count'],'skipped':r['skipped_count'],'nested_linear':r.get('nested_linear_count',0),'merges':merges,'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest(),**counts},ensure_ascii=False))
if __name__=='__main__':main()
