#!/usr/bin/env python3
import argparse,json,hashlib
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
W14='{http://schemas.microsoft.com/office/word/2010/wordml}'
PID=W14+'paraId'
def cap(t):
    x=t.find(W+'tblPr/'+W+'tblCaption')
    return x.get(W+'val','') if x is not None else ''
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('word',type=Path)
    ap.add_argument('--qabli-report',type=Path,required=True)
    ap.add_argument('--proposition-report',type=Path,required=True)
    ap.add_argument('--remaining-report',type=Path,required=True)
    a=ap.parse_args()
    q=json.loads(a.qabli_report.read_text(encoding='utf-8'))
    p=json.loads(a.proposition_report.read_text(encoding='utf-8'))
    r=json.loads(a.remaining_report.read_text(encoding='utf-8'))
    assert q['formatted_count']==57,q['formatted_count']
    assert p['formatted_count']==99,p['formatted_count']
    assert p['skipped_count']==62,p['skipped_count']
    assert p.get('nested_linear_count')==12,p.get('nested_linear_count')
    assert r['range']=='after-proposition-35-through-end-of-book',r['range']
    assert r['proof_tables']==511,r['proof_tables']
    assert r['formatted_count']==119,r['formatted_count']
    assert r['by_caption']=={'EarlyFitchContinuous':25,'WaslFitchThroughTen':15,'WaslFitchTenToTwenty':11,'ChapterTwoHalfFitch':18,'ObligationFitch':26,'WaslFitchTwentyToThirtyFive':24},r['by_caption']
    expected_counts={str(n):v for n,v in enumerate([0,1,0,1,4,5,8,8,0,1,6,3,1,2,3,0,0,2,1,0,3,2,1,0,1,1,0,1,1,1,0,0,0,0,31,11])}
    assert p.get('proposition_counts')==expected_counts,p.get('proposition_counts')
    with ZipFile(a.word) as z:
        assert z.testzip() is None
        root=E.fromstring(z.read('word/document.xml'))
    names=('QabliFitch','QabliExhaustiveDivision','QabliDivisionConnector','QabliDivisionBranchProof','PropositionExhaustiveDivision','PropositionDivisionConnector','PropositionDivisionBranchProof','ContinuationExhaustiveDivision','ContinuationDivisionConnector','ContinuationDivisionBranchProof')
    counts={n:sum(1 for t in root.iter(W+'tbl') if cap(t)==n) for n in names}
    qn=q['formatted_count'];pn=p['formatted_count'];pm=sum(1 for x in p['formatted'] if x['merge'])
    assert counts['QabliFitch']==q['qabli_tables'],counts
    assert counts['QabliExhaustiveDivision']==qn,counts
    assert counts['QabliDivisionConnector']==2*qn,counts
    assert counts['QabliDivisionBranchProof']==2*qn,counts
    assert counts['PropositionExhaustiveDivision']==pn,counts
    assert counts['PropositionDivisionConnector']==pn+pm,counts
    assert counts['PropositionDivisionBranchProof']==2*pn,counts
    rn=r['formatted_count'];rm=sum(1 for x in r['formatted'] if x['merge'])
    assert counts['ContinuationExhaustiveDivision']==rn,counts
    assert counts['ContinuationDivisionConnector']==rn+rm,counts
    assert counts['ContinuationDivisionBranchProof']==2*rn,counts
    ids={x.get(PID) for x in root.iter(W+'p') if x.get(PID)}
    needed={x['pid'] for x in q['formatted']}|{x['pid'] for x in p['formatted']}|{x['pid'] for x in p['skipped']}|{x['pid'] for x in p.get('nested_linear',[])}|{x['pid'] for x in r['formatted']}|{x['pid'] for x in r['skipped']}
    assert not(needed-ids),sorted(needed-ids)
    out={'status':'ok','qabli_divisions':qn,'proposition_divisions':pn,'proposition_merges':pm,'continuation_divisions':rn,'continuation_merges':rm,'total_divisions':qn+pn+rn,'word_sha256':hashlib.sha256(a.word.read_bytes()).hexdigest()}
    out.update(counts)
    print(json.dumps(out,ensure_ascii=False))
if __name__=='__main__':
    main()
