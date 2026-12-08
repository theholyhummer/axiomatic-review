#!/usr/bin/env python3
from pathlib import Path
import argparse,json

ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv'
BEGIN='# ethics-rebuild-scope-begin'
END='# ethics-rebuild-scope-end'

DECLS={
47:'WaslFasl.EthicsRebuild.W47.coverage and WaslFasl.EthicsRebuild.W47.transport_requires_the_stated_bridge',
48:'WaslFasl.EthicsRebuild.W48.coverage and WaslFasl.EthicsRebuild.W48.denied_warrant_blocks_direct_sensory_entailment',
49:'WaslFasl.EthicsRebuild.W49.coverage and WaslFasl.EthicsRebuild.W49.success_needs_a_truth_bridge',
50:'WaslFasl.EthicsRebuild.W50.coverage and WaslFasl.EthicsRebuild.W50.exhaustive_routes_refute_other_mind_evidence',
51:'WaslFasl.EthicsRebuild.W51.coverage and WaslFasl.EthicsRebuild.W51.ontic_negation_follows_from_an_independent_exhaustiveness_bridge',
52:'WaslFasl.EthicsRebuild.W52.coverage and WaslFasl.EthicsRebuild.W52.unestablished_evidence_blocks_established_subject and WaslFasl.EthicsRebuild.W52.mutual_validation_alone_does_not_establish_either_side',
53:'WaslFasl.EthicsRebuild.W53.coverage and WaslFasl.EthicsRebuild.W53.normative_bridge_transports_description',
54:'WaslFasl.EthicsRebuild.W54.coverage and WaslFasl.EthicsRebuild.W54.all_reviewed_candidates_can_hold_without_obligation',
55:'WaslFasl.EthicsRebuild.W55.coverage and WaslFasl.EthicsRebuild.W55.instrumental_choice_is_conditional_on_the_adopted_goal',
56:'WaslFasl.EthicsRebuild.W56.coverage and WaslFasl.EthicsRebuild.W56.practical_self_interest_is_compatible_with_nonpsychological_truth',
}

def all_ids(row):
    keys=['unit_pid','title_pid','prelude_heading_pid','prelude_pid','assumption_heading_pid','definition_heading_pid','proof_heading_pid','objection_heading_pid','notes_heading_pid','clarification_heading_pid']
    out=[row[k] for k in keys]
    for k in ['assumption_pids','definition_pids','proof_pids','objection_reply_pids','note_pids','clarification_pids']:out.extend(row[k])
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));rows=data['scope_rows'];assert [r['connection'] for r in rows]==list(range(47,57))
    lines=[];seen=set()
    for row in rows:
        n=row['connection'];ids=all_ids(row)
        assert len(ids)==len(set(ids)),(n,'duplicate local ids')
        assert not (seen & set(ids)),(n,'duplicate cross-connection ids',seen & set(ids));seen.update(ids)
        desc=f'باب الاخلاق الوصل {n}: المسلمات والتعريفات والبرهان وملحق الاعتراضات والردود والملحوظات والاشارة التوضيحية؛ حالة الوصل '+('مفتوح في الجسر الوجودي' if n==51 else 'مصور بحسب حد النتيجة المصرح')
        lines.append(DECLS[n]+'\t'+' '.join(ids)+'\t'+desc)
    old=SCOPE.read_text(encoding='utf-8')
    if BEGIN in old:
        assert END in old
        pre=old.split(BEGIN,1)[0].rstrip()
        post=old.split(END,1)[1].lstrip('\n')
        new=pre+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'+post
    else:
        new=old.rstrip()+'\n'+BEGIN+'\n'+'\n'.join(lines)+'\n'+END+'\n'
    SCOPE.write_text(new,encoding='utf-8')
    result={'status':'synced','connections':10,'mapped_para_ids':len(seen),'open_connection':51,'declarations':DECLS}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8');print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
