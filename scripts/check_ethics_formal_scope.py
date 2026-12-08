#!/usr/bin/env python3
from pathlib import Path
import argparse,json,re

ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv'
BOOK=ROOT/'formal/BookProofs.lean'
INTEGRATION=ROOT/'formal/ZEthicsIntegration.lean'
BEGIN='# ethics-rebuild-scope-begin';END='# ethics-rebuild-scope-end'

def all_ids(row):
    out=[]
    for k,v in row.items():
        if k.endswith('_pid') and isinstance(v,str):out.append(v)
        elif k.endswith('_pids') and isinstance(v,list):out.extend(v)
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'))
    scope=SCOPE.read_text(encoding='utf-8');book=BOOK.read_text(encoding='utf-8');integration=INTEGRATION.read_text(encoding='utf-8')
    assert BEGIN in scope and END in scope
    block=scope.split(BEGIN,1)[1].split(END,1)[0]
    lines=[x for x in block.splitlines() if x.strip() and not x.startswith('#')]
    assert len(lines)==40,len(lines)
    mapped=set();per_connection={n:0 for n in range(47,57)};declared=set()
    for line in lines:
        parts=line.split('\t');assert len(parts)==3,parts
        decls,pids,desc=parts;ids=pids.split()
        assert ids and len(ids)==len(set(ids)),desc
        for x in ids:
            assert x not in mapped,('duplicate scope pid',x,desc)
            mapped.add(x)
        m=re.search(r'الوصل (\d+)',desc);assert m,desc;n=int(m.group(1));assert n in per_connection,desc;per_connection[n]+=1
        for d in [x.strip() for x in decls.split(' and ')]:
            short=d.rsplit('.',1)[-1];source=integration if '.EthicsIntegration.' in d else book
            assert re.search(rf'\b(?:theorem|def|inductive|structure)\s+{re.escape(short)}\b',source),(n,d,'missing declaration')
            declared.add(d)
    assert all(v==4 for v in per_connection.values()),per_connection
    expected=set()
    proof_count=assumption_count=definition_count=objection_reply_count=0
    for row in data['scope_rows']:
        expected.update(all_ids(row))
        proof_count+=len(row['proof_pids']);assumption_count+=len(row['assumption_pids'])
        definition_count+=len(row['definition_pids']);objection_reply_count+=len(row['objection_reply_pids'])
    assert mapped==expected,('scope mismatch',len(mapped),len(expected),sorted(expected-mapped)[:10],sorted(mapped-expected)[:10])
    assert proof_count==366,proof_count
    assert assumption_count==60,assumption_count
    assert definition_count==44,definition_count
    assert objection_reply_count==150,objection_reply_count
    for stale in ['transport_requires_the_stated_bridge','denied_warrant_blocks_direct_sensory_entailment',
                  'ontic_negation_follows_from_an_independent_exhaustiveness_bridge',
                  'all_reviewed_candidates_can_hold_without_obligation']:
        assert stale not in block,stale
    result={'status':'verified','connections':list(range(47,57)),'scope_lines':len(lines),
      'mapped_para_ids':len(mapped),'proof_steps_mapped':proof_count,'assumptions_mapped':assumption_count,
      'definitions_mapped':definition_count,'objection_and_reply_paragraphs_mapped':objection_reply_count,
      'declarations_checked':len(declared),'bookproofs_core':True,'canonical_integration':True,
      'open_connections':{'51':'ontic uniqueness','55':'normative-source exhaustiveness'}}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
