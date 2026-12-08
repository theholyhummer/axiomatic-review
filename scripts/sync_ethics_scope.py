#!/usr/bin/env python3
from pathlib import Path
import argparse,json

ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv'
BEGIN='# ethics-rebuild-scope-begin'
END='# ethics-rebuild-scope-end'

DECLS={
47:'WaslFasl.EthicsRebuild.W47.coverage and WaslFasl.EthicsRebuild.W47.stated_bridge_transports',
48:'WaslFasl.EthicsRebuild.W48.coverage and WaslFasl.EthicsRebuild.W48.policy_can_use_appearance_without_truth_bridge and WaslFasl.EthicsRebuild.W48.success_reaches_truth_only_through_supplied_bridge',
49:'WaslFasl.EthicsRebuild.W49.licensed_route_exhaustion and WaslFasl.EthicsRebuild.W49.mind_concept_does_not_force_another_mind_instance and WaslFasl.EthicsRebuild.W49.epistemic_solitude_from_exhausted_routes',
50:'WaslFasl.EthicsRebuild.W50.coverage and WaslFasl.EthicsRebuild.W50.nonknowledge_does_not_entail_nonexistence and WaslFasl.EthicsRebuild.W50.ontic_negation_with_explicit_bridge',
51:'WaslFasl.EthicsRebuild.W51.minimal_center_concept_allows_two_centers and WaslFasl.EthicsRebuild.W51.minimal_center_concept_does_not_force_uniqueness and WaslFasl.EthicsRebuild.W51.unity_of_current_center_does_not_quantify_all_centers',
52:'WaslFasl.EthicsRebuild.W52.strict_mutual_foundation_is_impossible and WaslFasl.EthicsRebuild.W52.mutual_implication_is_compatible_with_truth and WaslFasl.EthicsRebuild.W52.self_study_is_compatible_with_no_sensory_validation',
53:'WaslFasl.EthicsRebuild.W53.other_mind_claim_is_blocked_when_subject_is_unestablished and WaslFasl.EthicsRebuild.W53.behavioral_policy_is_compatible_with_no_other_mind_establishment and WaslFasl.EthicsRebuild.W53.self_study_survives_other_mind_non_establishment and WaslFasl.EthicsRebuild.W53.unestablished_other_mind_is_compatible_with_its_existence',
54:'WaslFasl.EthicsRebuild.W54.description_alone_does_not_force_obligation and WaslFasl.EthicsRebuild.W54.description_is_compatible_with_obligation and WaslFasl.EthicsRebuild.W54.description_is_compatible_with_no_obligation and WaslFasl.EthicsRebuild.W54.normative_bridge_transports',
55:'WaslFasl.EthicsRebuild.W55.all_examined_candidates_are_compatible_with_no_obligation and WaslFasl.EthicsRebuild.W55.examined_candidates_do_not_logically_exhaust_normative_sources and WaslFasl.EthicsRebuild.W55.failure_of_examined_candidates_does_not_force_global_moral_nihilism',
56:'WaslFasl.EthicsRebuild.W56.instrumental_choice_is_goal_conditional and WaslFasl.EthicsRebuild.W56.self_interest_policy_is_compatible_with_no_moral_obligation and WaslFasl.EthicsRebuild.W56.legal_relevance_is_compatible_with_no_terminal_moral_value and WaslFasl.EthicsRebuild.W56.others_interest_is_compatible_with_no_terminal_moral_value and WaslFasl.EthicsRebuild.W56.self_interest_policy_is_compatible_with_external_reality_and_open_other_mind and WaslFasl.EthicsRebuild.W56.instrumental_self_interest_does_not_force_egoist_obligation',
}
def all_ids(row):
    out=[]
    for k,v in row.items():
        if k.endswith('_pid') and isinstance(v,str):out.append(v)
        elif k.endswith('_pids') and isinstance(v,list):out.extend(v)
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));rows=data['scope_rows'];assert [r['connection'] for r in rows]==list(range(47,57))
    lines=[];seen=set()
    for row in rows:
        n=row['connection'];ids=all_ids(row)
        assert len(ids)==len(set(ids)),(n,'duplicate local ids')
        assert not (seen & set(ids)),(n,'duplicate cross-connection ids',seen & set(ids));seen.update(ids)
        status={50:'يغلق عدم الملازمة بين عدم المعرفة وعدم الوجود',51:'مفتوح في الوحدانية الوجودية للعقل',55:'مغلق نسبيا مع بقاء تمام حصر مصادر الوجوب مفتوحا'}.get(n,'مصور بحسب حد النتيجة المصرح')
        desc=f'باب الاخلاق الوصل {n}: التمهيد والمسلمات والتعريفات والبرهان وملحق الاعتراضات والاشارة التوضيحية والملحوظات؛ '+status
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
