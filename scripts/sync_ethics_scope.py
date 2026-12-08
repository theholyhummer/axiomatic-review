#!/usr/bin/env python3
from pathlib import Path
import argparse,json

ROOT=Path(__file__).resolve().parents[1]
SCOPE=ROOT/'formal/scope.tsv'
BEGIN='# ethics-rebuild-scope-begin'
END='# ethics-rebuild-scope-end'

DECLS={
47:[
 'WaslFasl.EthicsIntegration.canonical_proposition_10_external_criterion',
 'WaslFasl.EthicsIntegration.canonical_connection_43_sensory_boundary',
 'WaslFasl.EthicsIntegration.canonical_connection_46_practical_boundary',
 'WaslFasl.EthicsRebuild.W47.coverage',
 'WaslFasl.EthicsRebuild.W47.stated_bridge_transports'],
48:[
 'WaslFasl.EthicsIntegration.canonical_connection_46_practical_boundary',
 'WaslFasl.EthicsRebuild.W48.policy_can_use_appearance_without_truth_bridge',
 'WaslFasl.EthicsRebuild.W48.operational_use_is_compatible_with_false_representation',
 'WaslFasl.EthicsRebuild.W48.repeated_success_is_compatible_with_false_theory',
 'WaslFasl.EthicsRebuild.W48.success_reaches_truth_only_through_supplied_bridge'],
49:[
 'WaslFasl.EthicsRebuild.W49.licensed_route_exhaustion',
 'WaslFasl.EthicsRebuild.W49.mind_concept_does_not_force_another_mind_instance',
 'WaslFasl.EthicsRebuild.W49.epistemic_solitude_from_exhausted_routes'],
50:[
 'WaslFasl.EthicsRebuild.W50.coverage',
 'WaslFasl.EthicsRebuild.W50.nonknowledge_does_not_entail_nonexistence',
 'WaslFasl.EthicsRebuild.W50.ontic_negation_with_explicit_bridge',
 'WaslFasl.EthicsRebuild.W50.bridge_is_additional_to_non_establishment'],
51:[
 'WaslFasl.EthicsRebuild.W51.minimal_center_concept_allows_two_centers',
 'WaslFasl.EthicsRebuild.W51.minimal_center_concept_does_not_force_uniqueness',
 'WaslFasl.EthicsRebuild.W51.unity_of_current_center_does_not_quantify_all_centers'],
52:[
 'WaslFasl.EthicsRebuild.W52.strict_mutual_foundation_is_impossible',
 'WaslFasl.EthicsRebuild.W52.mutual_implication_is_compatible_with_truth',
 'WaslFasl.EthicsRebuild.W52.self_study_is_compatible_with_no_sensory_validation'],
53:[
 'WaslFasl.EthicsRebuild.W53.other_mind_claim_is_blocked_when_subject_is_unestablished',
 'WaslFasl.EthicsRebuild.W53.behavioral_policy_is_compatible_with_no_other_mind_establishment',
 'WaslFasl.EthicsRebuild.W53.self_study_survives_other_mind_non_establishment',
 'WaslFasl.EthicsRebuild.W53.unestablished_other_mind_is_compatible_with_its_existence'],
54:[
 'WaslFasl.EthicsRebuild.W54.description_alone_does_not_force_obligation',
 'WaslFasl.EthicsRebuild.W54.description_is_compatible_with_obligation',
 'WaslFasl.EthicsRebuild.W54.description_is_compatible_with_no_obligation',
 'WaslFasl.EthicsRebuild.W54.normative_bridge_transports'],
55:[
 'WaslFasl.EthicsRebuild.W55.all_examined_candidates_are_compatible_with_no_obligation',
 'WaslFasl.EthicsRebuild.W55.examined_candidates_do_not_logically_exhaust_normative_sources',
 'WaslFasl.EthicsRebuild.W55.failure_of_examined_candidates_does_not_force_global_moral_nihilism'],
56:[
 'WaslFasl.EthicsRebuild.W56.instrumental_choice_is_goal_conditional',
 'WaslFasl.EthicsRebuild.W56.self_interest_policy_is_compatible_with_no_moral_obligation',
 'WaslFasl.EthicsRebuild.W56.legal_relevance_is_compatible_with_no_terminal_moral_value',
 'WaslFasl.EthicsRebuild.W56.others_interest_is_compatible_with_no_terminal_moral_value',
 'WaslFasl.EthicsRebuild.W56.self_interest_policy_is_compatible_with_external_reality_and_open_other_mind',
 'WaslFasl.EthicsRebuild.W56.instrumental_self_interest_does_not_force_egoist_obligation'],
}

def group_ids(row):
    headings=[row[k] for k in ['unit_pid','title_pid','prelude_heading_pid','assumption_heading_pid',
      'definition_heading_pid','proof_heading_pid','objection_heading_pid','clarification_heading_pid','notes_heading_pid']]
    premises=row['prelude_pids']+row['assumption_pids']+row['definition_pids']
    proof=row['proof_pids']
    dialectic=row['objection_reply_pids']+row['clarification_pids']+row['note_pids']
    return {'claim_and_headings':headings,'premises_and_definitions':premises,'proof':proof,'dialectic_and_guidance':dialectic}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('ethics_report',type=Path);ap.add_argument('--report',type=Path,required=True);a=ap.parse_args()
    data=json.loads(a.ethics_report.read_text(encoding='utf-8'));rows=data['scope_rows']
    assert [r['connection'] for r in rows]==list(range(47,57))
    lines=[];seen=set();line_count=0
    for row in rows:
        n=row['connection'];groups=group_ids(row)
        local=[x for ids in groups.values() for x in ids]
        assert len(local)==len(set(local)),(n,'duplicate local ids')
        assert not (seen & set(local)),(n,'duplicate cross-connection ids',seen & set(local));seen.update(local)
        decls=' and '.join(DECLS[n])
        status='open ontic uniqueness' if n==51 else ('open normative exhaustiveness' if n==55 else 'proved to stated boundary')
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
    result={'status':'synced','connections':10,'scope_lines':line_count,'mapped_para_ids':len(seen),
      'open_connections':{'51':'ontic uniqueness','55':'normative-source exhaustiveness'},'declarations':DECLS}
    a.report.write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(result,ensure_ascii=False))
if __name__=='__main__':main()
