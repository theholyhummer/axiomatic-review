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
CONTINUATION_GEOMETRY_CAPS=('ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof')
TARGET_CAPS={'EarlyFitchContinuous','WaslFitchThroughTen','WaslFitchTenToTwenty','WaslFitchTwentyToThirtyFive','ChapterTwoHalfFitch','ObligationFitch','EthicsFitch'}
def owned_by_target_table(t):
 p=t.getparent()
 while p is not None:
  if p.tag==W+'tbl' and cap(p) in TARGET_CAPS:return True
  p=p.getparent()
 return False
def unmanaged_continuation_geometry(root):
 return {name:sum(1 for t in root.iter(W+'tbl') if cap(t)==name and not owned_by_target_table(t))
         for name in CONTINUATION_GEOMETRY_CAPS}
def check_qabli_profile(report,root):
 profile=report.get('reviewed_t6_to_t8_scope')
 divisions=report['formatted']
 assert report['formatted_count']==len(divisions),report['formatted_count']
 from reviewed_nun_direct import verify, PROFILE
 from proof_explanation_appendix import find_contents
 nun=verify(root,allow_staging=find_contents(root.find(W+'body')) is None)
 assert report.get('reviewed_nun_direct')==nun,('nun report/Word mismatch',nun)
 assert sum(d['pid']==PROFILE['removed_division'] for d in divisions)==int(nun is None),'nun historical or reviewed division mismatch'
 if profile is None:
  assert len(divisions)==57-int(nun is not None),len(divisions)
  return
 expected={'linear_reductio':'4719B28D','t7_first_common':'35A60E48','th3_opening':'4CDFBD4D'}
 assert {key:profile.get(key) for key in expected}==expected,profile
 assert set(profile['reconciled_rails'])<={'48FD652C','3C1F1496','4CDFBD4D'},profile
 from reviewed_qabli_m0_layout import verify
 m0=[d for d in divisions if d['pid']=='2C803103']
 m0_shape=verify(root)
 assert len(m0)==int(m0_shape is not None),m0
 if m0_shape is not None:
  assert (m0[0]['step'],m0[0]['branch1_first'],m0[0]['branch2_first'],m0[0]['synthesis_step'])==(2,3,4,10),m0
  assert m0[0]['kind']=='scoped' and m0[0]['level']==0,m0
 assert len(divisions)==56+len(m0)-int(nun is not None),len(divisions)
 assert all(d['pid']!='4719B28D' for d in divisions), 't6 must be a linear reductio'
 t7=[d for d in divisions if d['pid']=='1EFF0462']
 assert len(t7)==1 and (t7[0]['branch1_first'],t7[0]['branch2_first'],t7[0]['synthesis_step'])==(4,6,7),t7
 anchors=(*expected.values(),'1EFF0462','48FD652C','3C1F1496','3E6E0F6F')
 actual={k:[n for n in root.iter(W+'p') if n.get(PID)==k] for k in anchors}
 assert all(len(v)==1 for v in actual.values()),[k for k,v in actual.items() if len(v)!=1]
 def row_edges(key):
  row=next(actual[key][0].iterancestors(W+'tr'))
  return [{E.QName(b).localname for b in cell.findall(W+'tcPr/'+W+'tcBorders'+'/*') if b.get(W+'val') not in ('nil','none')}
          for cell in row.findall(W+'tc')]
 for key in ('4719B28D','35A60E48','48FD652C','3C1F1496'):
  e=row_edges(key)
  assert len(e)==3 and 'right' in e[1],(key,e)
 e=row_edges('4CDFBD4D')
 assert len(e)==3 and {'right','bottom'}<=e[1] and 'bottom' in e[2],e
 assert len(row_edges('3E6E0F6F'))==2,'theorem 3 ends outside the discharged assumption'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--qabli-report',type=Path,required=True);ap.add_argument('--proposition-report',type=Path,required=True);ap.add_argument('--remaining-report',type=Path,required=True);a=ap.parse_args()
 q=json.loads(a.qabli_report.read_text(encoding='utf-8'));p=json.loads(a.proposition_report.read_text(encoding='utf-8'));r=json.loads(a.remaining_report.read_text(encoding='utf-8'))
 assert p['formatted_count']==99,p['formatted_count']
 assert r['range']=='after-proposition-35-through-end-of-book'
 limit=r.get('page_safe_max_region_rows');assert isinstance(limit,int) and limit<=12,limit
 assert all(x.get('region_rows',0)<=limit for x in r['formatted'])
 with ZipFile(a.word) as z:
  assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 check_qabli_profile(q,root)
 names=('QabliFitch','QabliExhaustiveDivision','QabliDivisionConnector','QabliDivisionBranchProof','PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof','ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof','EthicsSignalExhaustiveDivision','EthicsSignalDivisionConnector')
 counts={n:sum(1 for t in root.iter(W+'tbl') if cap(t)==n) for n in names}
 unmanaged=unmanaged_continuation_geometry(root)
 qn=q['formatted_count'];pn=p['formatted_count'];pm=sum(1 for x in p['formatted'] if x['merge']);rn=r['formatted_count'];rm=sum(1 for x in r['formatted'] if x['merge'])
 expected_managed={
   'ContinuationExhaustiveDivision':rn,
   'ContinuationDivisionConnector':rn+rm,
   'ContinuationDivisionBranchProof':2*rn,
 }
 expected_unmanaged=r.get('preserved_unmanaged_continuation_geometry')
 report_covers_all=all(counts[name]==expected_managed[name] for name in CONTINUATION_GEOMETRY_CAPS)
 if expected_unmanaged is None and report_covers_all:
  # Current schema: every continuation division is enumerated in r['formatted'],
  # including geometry that older reports classified as preserved/unmanaged.
  managed=dict(expected_managed)
 elif expected_unmanaged is None:
  expected_unmanaged={name:counts[name]-expected_managed[name] for name in CONTINUATION_GEOMETRY_CAPS}
  assert all(isinstance(expected_unmanaged.get(name),int) and expected_unmanaged[name]>=0 for name in CONTINUATION_GEOMETRY_CAPS),expected_unmanaged
  assert unmanaged==expected_unmanaged,(unmanaged,expected_unmanaged)
  managed={name:counts[name]-unmanaged[name] for name in CONTINUATION_GEOMETRY_CAPS}
 else:
  assert isinstance(expected_unmanaged,dict),expected_unmanaged
  assert all(isinstance(expected_unmanaged.get(name),int) and expected_unmanaged[name]>=0 for name in CONTINUATION_GEOMETRY_CAPS),expected_unmanaged
  assert unmanaged==expected_unmanaged,(unmanaged,expected_unmanaged)
  managed={name:counts[name]-unmanaged[name] for name in CONTINUATION_GEOMETRY_CAPS}
 assert counts['QabliFitch']==q['qabli_tables'],counts
 assert counts['QabliExhaustiveDivision']==qn and counts['QabliDivisionConnector']==2*qn and counts['QabliDivisionBranchProof']==2*qn,counts
 assert counts['PropositionExhaustiveDivision']==pn and counts['PropositionDivisionConnector']==pn+pm and counts['PropositionDivisionBranchProof']==2*pn,counts
 assert managed['ContinuationExhaustiveDivision']==rn and managed['ContinuationDivisionConnector']==rn+rm and managed['ContinuationDivisionBranchProof']==2*rn,(managed,unmanaged,counts)
 ids={x.get(PID) for x in root.iter(W+'p') if x.get(PID)}
 needed={x['pid'] for x in q['formatted']}|{x['pid'] for x in p['formatted']}|{x['pid'] for x in p.get('skipped',[])}|{x['pid'] for x in r['formatted']}|{x['pid'] for x in r['skipped']}
 assert not(needed-ids),sorted(needed-ids)
 print(json.dumps({'status':'ok','qabli_divisions':qn,'proposition_divisions':pn,'continuation_divisions':rn,'page_safe_linear':r.get('page_safe_linear_count',0),'report_covers_all_continuation_geometry':report_covers_all,'preserved_unmanaged_continuation_geometry':unmanaged,'managed_continuation_geometry':managed,'standalone_ethics_signal_divisions':counts['EthicsSignalExhaustiveDivision'],'standalone_ethics_signal_connectors':counts['EthicsSignalDivisionConnector'],'total_divisions':qn+pn+rn+counts['EthicsSignalExhaustiveDivision'],'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest(),**counts},ensure_ascii=False))
if __name__=='__main__':main()
