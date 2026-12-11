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
 ap=argparse.ArgumentParser();ap.add_argument('word',type=Path);ap.add_argument('--report',type=Path,required=True);ap.add_argument('--qabli-report',type=Path,required=True);ap.add_argument('--proposition-report',type=Path,required=True);a=ap.parse_args()
 r=json.loads(a.report.read_text(encoding='utf-8'));q=json.loads(a.qabli_report.read_text(encoding='utf-8'));p=json.loads(a.proposition_report.read_text(encoding='utf-8'))
 assert r['range']=='proposition-20-through-end-of-book'
 assert r['proof_tables']==611,(r['proof_tables'],611)
 assert r['formatted_count']==165,(r['formatted_count'],165)
 expected={'MainFitchContinuous':46,'EarlyFitchContinuous':25,'WaslFitchThroughTen':15,'WaslFitchTenToTwenty':11,'WaslFitchTwentyToThirtyFive':24,'ChapterTwoHalfFitch':18,'ObligationFitch':26}
 assert r['by_caption']==expected,(r['by_caption'],expected)
 assert r['visible_text_and_paraids_preserved'] is True
 with ZipFile(a.word) as z:
  assert z.testzip() is None;root=E.fromstring(z.read('word/document.xml'))
 names=('ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof','QabliExhaustiveDivision','PropositionExhaustiveDivision')
 counts={n:sum(1 for t in root.iter(W+'tbl') if cap(t)==n) for n in names}
 merges=sum(1 for x in r['formatted'] if x['merge'])
 assert counts['ContinuationExhaustiveDivision']==165,counts
 assert counts['ContinuationDivisionConnector']==165+merges,counts
 assert counts['ContinuationDivisionBranchProof']==330,counts
 assert counts['QabliExhaustiveDivision']==q['formatted_count'],counts
 assert counts['PropositionExhaustiveDivision']==p['formatted_count'],counts
 ids={x.get(PID) for x in root.iter(W+'p') if x.get(PID)}
 needed={x['pid'] for x in r['formatted']}|{x['pid'] for x in r['skipped']}
 assert not(needed-ids),sorted(needed-ids)
 assert any(x['caption']=='WaslFitchTwentyToThirtyFive' for x in r['formatted'])
 assert any(x['caption']=='ObligationFitch' for x in r['formatted'])
 print(json.dumps({'status':'ok','continuation_divisions':165,'merges':merges,'qabli_preserved':q['formatted_count'],'proposition_preserved':p['formatted_count'],'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest(),**counts},ensure_ascii=False))
if __name__=='__main__':main()
