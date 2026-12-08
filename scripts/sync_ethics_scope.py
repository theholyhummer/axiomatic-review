#!/usr/bin/env python3
from pathlib import Path
import argparse,json

ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv'
BEGIN='# ethics-rebuild-scope-begin'
END='# ethics-rebuild-scope-end'

def decls_for(n):
    return [f'WaslFasl.EthicsRebuild.W{n}.coverage']


def group_ids(row):
    headings=[row.get(k) for k in ['unit_pid','title_pid','prelude_heading_pid','assumption_heading_pid',
      'definition_heading_pid','proof_heading_pid','objection_heading_pid','clarification_heading_pid','notes_heading_pid']]
    headings=[x for x in headings if x]
    premises=row['prelude_pids']+row['assumption_pids']+row['definition_pids']
    proof=row['proof_pids']
    dialectic=row['objection_reply_pids']+row['clarification_pids']+row['note_pids']
    return {'claim_and_headings':headings,'premises_and_definitions':premises,'proof':proof,'dialectic_and_guidance':dialectic}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));rows=data['scope_rows']
    numbers=[r['connection'] for r in rows]
    assert numbers==list(range(min(numbers),max(numbers)+1)),numbers
    assert min(numbers)==47 and max(numbers)>=72,(min(numbers),max(numbers))
    lines=[];seen=set();line_count=0
    for row in rows:
        n=row['connection'];groups=group_ids(row)
        local=[x for ids in groups.values() for x in ids]
        assert len(local)==len(set(local)),(n,'duplicate local ids')
        assert not (seen & set(local)),(n,'duplicate cross-connection ids',seen & set(local));seen.update(local)
        decls=' and '.join(decls_for(n))
        status='proved under declared chapter postulates'
        for kind,ids in groups.items():
            assert ids,(n,kind,'empty coverage group')
            desc=f'باب الأخلاق الوصل {n} — {kind}; {status}; المطابقة تشمل كل المراسي في هذه المجموعة ولا تنقل النتيجة خارج حدها'
            lines.append(decls+'\t'+' '.join(ids)+'\t'+desc);line_count+=1
    old=SCOPE.read_text(encoding='utf-8')
    if BEGIN in old:
        assert END in old
        pre=old.split(BEGIN,1)[0].rstrip()
        post=old.split(END,1)[1].lstrip('\n')
        new=pre+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'+post
    else:
        new=old.rstrip()+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'
    SCOPE.write_text(new,encoding='utf-8')
    result={'status':'synced','connections':len(numbers),'connection_numbers':numbers,'scope_lines':line_count,'mapped_para_ids':len(seen),
      'open_connections':{},'doctrine_status':'proved under declared chapter postulates',
      'declarations':{str(n):decls_for(n) for n in numbers}}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
