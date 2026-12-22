"""Prevent further drift in explicitly audited claims. Inherited discrepancies remain open."""
from pathlib import Path
from zipfile import ZipFile
from lxml import etree as E
import json,sys
ROOT=Path(__file__).resolve().parents[1]
W='{http://schemas.openxmlformats.org/wordprocessingml/2006/main}'
A='{http://schemas.microsoft.com/office/word/2010/wordml}paraId'
AUDIT=ROOT/'review/authorial-claim-integrity-audit.json'
RECOVERY=ROOT/'review/authorial-claim-rebuild-approvals.json'
def verify_frozen_claims(root):
    d=json.loads(AUDIT.read_text(encoding='utf-8'))
    records={}
    for row in d['records']:
        key=row['paraId']
        assert key not in records or records[key]==row['current']
        records[key]=row['current']
    for row in d['frozen_titles']:
        key=row['anchor']
        assert key not in records or records[key]==row['current']
        records[key]=row['current']
    repaired={};kinds={'original-claim-proved':0,'original-branch-restored':0,'verified-partial-restoration':0}
    for row in json.loads(RECOVERY.read_text(encoding='utf-8'))['records']:
        key=row['para_id']
        assert key in records and key not in repaired
        status=row['verification'];assert status in kinds and row['original_claim'] and row['proof_evidence']
        if status!='original-claim-proved':
            assert row['restored_clause'] and row['remaining_original_clause']
            assert row['restored_clause'] in row['restored_text']
        kinds[status]+=1
        assert row['current_before']==records[key] and row['restored_text']
        repaired[key]=row['restored_text']
    seen=set();bad=[]
    for p in root.iter(W+'p'):
        key=p.get(A)
        if key not in records:continue
        assert key not in seen,key
        seen.add(key)
        text=''.join(t.text or '' for t in p.iter(W+'t'))
        if text!=repaired.get(key,records[key]):bad.append(key)
    missing=sorted(set(records)-seen)
    assert not bad and not missing,('unapproved audited claim drift',bad,missing)
    # This does not proclaim inherited claims valid or diminish the full original-claim lock.
    return {'frozen_anchors':len(records),'audited_results':len(d['records']),'audited_titles':len(d['frozen_titles']),
            'inherited_differences':d['counts'],'verified_rebuilds':kinds['original-claim-proved'],'verified_branch_restorations':kinds['original-branch-restored'],'verified_partial_restorations':kinds['verified-partial-restoration'],'new_unauthorized_drift':0}
if __name__=='__main__':
    with ZipFile(sys.argv[1]) as z:
        root=E.fromstring(z.read('word/document.xml'),E.XMLParser(huge_tree=True))
    print(json.dumps(verify_frozen_claims(root),ensure_ascii=False))
