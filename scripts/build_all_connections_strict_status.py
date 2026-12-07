#!/usr/bin/env python3
"""Build one strict, non-overclaiming status matrix for all connection scopes."""
# final coverage refresh after complete 5744-anchor audit
from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[1]
COV=json.loads((ROOT/"review/all-connections-comprehensive-audit-verification.json").read_text(encoding="utf-8"))
DEP=json.loads((ROOT/"review/all-connections-dependency-inventory.json").read_text(encoding="utf-8"))
Q5=json.loads((ROOT/"review/q5-connection-dependency-trace.json").read_text(encoding="utf-8"))
OUTJ=ROOT/"review/all-connections-strict-status.json"
OUTM=ROOT/"review/all-connections-strict-status.md"

def key(heading):
    h=heading.replace("الوصل / المُبرهنة","").replace("الوصل / المبرهنة","").strip()
    return h.replace("،",".")
known={
}
positive={
 "14":["W14BareActualityRepair.complete_actuality_refutes_uniform_existential_need","W14BareActualityRepair.a_distinct_actual_cause_can_exist_without_uniform_need"],
 "14.7":["W147JudgmentScopeRepair.no_positive_necessity_judgment_survives","W147JudgmentScopeRepair.negative_judgment_does_not_entail_positive_nonbeing"],
 "16":["W16ExplanatoryNeedRepair.form_cannot_constitutively_explain_flow","W16ExplanatoryNeedRepair.hyle_cannot_constitutively_explain_flow","W16ExplanatoryNeedRepair.intrinsic_flow_has_no_required_hylomorphic_or_bare_actuality_explanation"],
 "29":["W29FullPremiseRepair.w29_full_title","W29FullPremiseRepair.terminal_bearer_is_not_used_in_w29_core"],
 "0":["W0FullPremiseRepair.w0_full_title","W0FullPremiseRepair.mental_and_external_personal_identity_is_impossible"],
 "10":["W10FullPremiseRepair.hyle_is_acceptance_condition_at_every_stage","W10FullPremiseRepair.one_numerical_hyle_conditions_the_whole_variable_domain"],
 "11":["W11FullPremiseRepair.w11_two_condition_roles","W11FullPremiseRepair.abstract_appearance_need_not_be_material"],
 "12.4":["W124FullPremiseRepair.w124_full_title","W124FullPremiseRepair.judgmental_limit_does_not_compose_existence"],
 "15":["W15FullPremiseRepair.w15_triadic_coimplication","W15FullPremiseRepair.bare_broad_motion_is_weaker_than_w15_motion"],
 "33":["W33FullPremiseRepair.w33_full_title","W33FullPremiseRepair.distinct_flows_give_distinct_resource_essences","W33FullPremiseRepair.endless_succession_does_not_force_infinitely_many_types"],
 "31":["W31FullPremiseRepair.w31_full_title","W31FullPremiseRepair.internal_analysis_presupposes_structural_system"],
 "31.5":["W315FullPremiseRepair.w315_full_title","W315FullPremiseRepair.role_prior_has_no_two_cycle"],
 "27":["W27FullPremiseRepair.w27_full_title","W27FullPremiseRepair.pattern_judgment_has_manifestation_source"],
 "27.5":["W275FullPremiseRepair.w275_full_title","W275FullPremiseRepair.determination_is_exhausted_by_relata_and_link"],
 "30":["W30FullPremiseRepair.w30_full_title","W30FullPremiseRepair.pattern_relation_respects_are_distinct"],
 "26":["W26FullPremiseRepair.w26_full_title","W26FullPremiseRepair.disclosure_cannot_be_absolutely_removed","W26FullPremiseRepair.appearance_unity_preserves_distinct_flows"],
 "24":["ConnectionsTwentyTwoAndTwentyFourClosure.W24.type_quiddity_is_stable_to_the_extent_limit_and_readiness_are_stable","ConnectionsTwentyTwoAndTwentyFourClosure.W24.an_appearance_limit_alone_does_not_determine_the_full_type_quiddity_key"],
 "12":["W12FullPremiseRepair.only_viable_existential_potency_is_appearance","W12FullPremiseRepair.intrinsic_existence_potency_is_blocked","W12FullPremiseRepair.external_existence_potency_is_blocked"],
 "21":["W21FullPremiseRepair.persistent_first_matter_from_w85_w9","W21FullPremiseRepair.achieved_act_removes_specific_readiness_not_base_capacity"],
 "22":["W22FullPremiseRepair.retained_first_matter_has_continuation_at_every_stage","W22FullPremiseRepair.retained_capacity_excludes_final_stop"],
 "20":["ConnectionTwentyFullClosure.fixed_profile_is_agent_independent","ConnectionTwentyFullClosure.agent_effect_must_be_mediated_by_profile_change"],
 "25":["ConnectionTwentyFiveFullClosure.every_current_cognition_has_an_immediate_vehicle","ConnectionTwentyFiveFullClosure.past_reference_does_not_remove_current_immediate_object"],
 "-1":["ConnectionMinusOneFullClosure.one_fixed_condition_has_universal_scope","ConnectionMinusOneFullClosure.distributed_witness_countermodel_does_not_refute_fixed_witness"],
 "18":["W18FullPremiseRepair.broad_motion_exhibits_same_existence_occurrence","W18FullPremiseRepair.w14_motion_exhibits_same_existence_occurrence","W18FullPremiseRepair.truth_predicate_countermodel_violates_w18_realization_bridge"],
 "34":["W34FullPremiseRepair.real_time_is_flow_from_same_constitutive_truth_condition","W34FullPremiseRepair.arbitrary_time_assignment_countermodel_fails_same_truth_condition"],
 "23":["W23FullPremiseRepair.only_flow_fixed_role_is_the_unique_first_appearance_condition","W23FullPremiseRepair.bare_fixed_countermodel_does_not_meet_w23_roles"],
 "8.5":["W85FullPremiseRepair.exactly_one_first_matter_from_full_premises","W85FullPremiseRepair.old_existence_countermodel_does_not_meet_full_classification"],
 "9":["ConnectionsEightFiveToTwelveClosure.W9.one_numerical_first_matter_persists_through_all_stages"],
 "6":["W6FullPremiseRepair.every_true_resource_has_its_correction_source","W6FullPremiseRepair.distributed_correction_does_not_force_one_numerical_source"],
 "6.5":["ConnectionsFiveToTenFullCoverage.W65.distributed_support_does_not_collapse_to_one_ground"],
 "-2":["RemainingLocalPositiveCores.WMinusTwo.exercise_dependence_excludes_pure_apriority"],
 "1":["RecordedChangeAudit.proof","ConnectionsOneToFiveFinalClosure.W1.actual_change_from_two_stages"],
 "2":["AllLimitDirections.proof","ConnectionsOneToFiveFinalClosure.W2.no_final_limit_excludes_every_intrinsic_final"],
 "4":["ConnectionsOneToFiveFinalClosure.W4.bare_occurrence_is_not_uniform_determination","ConnectionsOneToFiveFinalClosure.W4.intentional_presence_does_not_force_external_instance"],
 "12.5":["RemainingLocalPositiveCores.W125.determinate_readiness_has_a_specific_endpoint","RemainingLocalPositiveCores.W125.no_specific_relation_means_no_determinate_readiness","RemainingLocalPositiveCores.W125.endpoint_need_not_be_actualized"],
 "13":["RemainingLocalPositiveCores.W13.receptive_state_retains_its_capacity","RemainingLocalPositiveCores.W13.directed_capacity_can_persist_without_actualized_act"],
 "14.5":["ConnectionFourteenHalfFullClosure.accidental_preference_has_external_condition","ConnectionFourteenHalfFullClosure.rational_entailment_does_not_by_itself_supply_existential_realization"],
 "17":["ConnectionsSeventeenToNineteenFullClosure.distinct_existences_give_distinct_broad_motion_occurrences","ConnectionsSeventeenToNineteenFullClosure.sharing_a_motion_kind_does_not_identify_motion_occurrences"],
 "19":["ConnectionsSeventeenToNineteenFullClosure.actuality_is_nonnegable_in_its_own_asserted_respect","ConnectionsSeventeenToNineteenFullClosure.own_respect_nonnegability_does_not_assert_all_respects"],
 "21.5":["ConnectionTwentyOneHalfFullClosure.appearance_potency_and_existential_actuality_are_compatible"],
 "28":["W28W32W35StrictClosure.W28.noncontradiction_is_a_structural_condition_of_any_asserted_content","W28W32W35StrictClosure.W28.structural_status_does_not_require_denial_of_external_origin"],
 "32":["W28W32W35StrictClosure.W32.intellectual_appearance_need_not_require_sense","W28W32W35StrictClosure.W32.sensory_occurrence_alone_does_not_entail_intellectual_discrimination"],
 "35":["W28W32W35StrictClosure.W35.practical_success_does_not_entail_theoretical_truth","W28W32W35StrictClosure.W35.one_successful_rule_can_leave_two_interpretations_underdetermined"],
 "3":["ConnectionsOneToFiveFinalClosure.W3.one_change_has_one_bearer","ConnectionsOneToFiveFinalClosure.W3.one_change_excludes_split_bearers"],
 "5":["ConnectionsOneToFiveFinalClosure.W5.distinct_occurrences_have_separator","ConnectionsOneToFiveFinalClosure.W5.distinct_appearances_can_share_one_referent"],
 "7":["ConnectionsFiveToTenFullCoverage.W7.capacity_does_not_entail_target_actuality"],
 "8":["ConnectionsEightAndTwentyOneClosure.W8.first_matter_has_no_intrinsic_blocking_limit"],
}
dep_by={key(x["heading"]):x for x in DEP["scopes"]}
q5_by={key(x["heading"]):x for x in Q5["connections"]}
rows=[]
for x in COV["scopes"]:
    k=key(x["heading"]);d=dep_by.get(k,{});q=q5_by.get(k,{})
    deps=d.get("dependencies",{})
    blockers=[]
    blockers += known.get(k,[])
    if q.get("unqualified_q5_sources") and q.get("tainted_count",0) and k not in positive:
        blockers.append("open original Q5 regress claim is reference-reachable inside this scope")
    terminal_hits=deps.get("Q7.5",[])+deps.get("Q7.6",[])
    if k not in positive and any(("ينتهي" in h.get("text","") and ("جوهر" in h.get("text","") or "حامل" in h.get("text",""))) or
           "حامل اخير" in h.get("text","") or "حامل أخير" in h.get("text","")
           for h in terminal_hits):
        blockers.append("uses the reopened Q7.5/Q7.6 terminal-bearer bridge")
    coverage_complete=not x["missing_formal_anchors"] and not x["missing_reply"] and not x["stale_regress_formulas"]
    positive_evidence=positive.get(k,[])
    if blockers:
        status="blocked_or_dependency_open"
    elif positive_evidence and coverage_complete:
        status="positive_closed"
    elif positive_evidence:
        status="positive_core_coverage_incomplete"
    elif not coverage_complete:
        status="coverage_incomplete"
    else:
        status="coverage_complete_semantic_verdict_required"
    rows.append({
      "connection":k,"heading":x["heading"],"start":x["start"],"end":x["end"],
      "proof_steps":x["proof_step_anchors"],"formal_mapped":x["formal_scope_mapped"],
      "missing_formal":len(x["missing_formal_anchors"]),
      "missing_reply":len(x["missing_reply"]),
      "stale_regress":len(x["stale_regress_formulas"]),
      "coverage_complete":coverage_complete,"blockers":blockers,"positive_evidence":positive_evidence,"status":status,
    })
report={"rows":rows,"summary":{
 "connections":len(rows),
 "blocked_or_dependency_open":sum(r["status"]=="blocked_or_dependency_open" for r in rows),
 "coverage_incomplete_without_known_blocker":sum(r["status"]=="coverage_incomplete" for r in rows),
 "positive_closed":sum(r["status"]=="positive_closed" for r in rows),
 "positive_core_coverage_incomplete":sum(r["status"]=="positive_core_coverage_incomplete" for r in rows),
 "coverage_complete_semantic_verdict_required":sum(r["status"]=="coverage_complete_semantic_verdict_required" for r in rows),
}}
OUTJ.write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
lines=["# الحالة الصارمة لجميع الوصول","",
"هذه المصفوفة لا تعد النموذج المضاد اغلاقا موجبا ولا تعد نجاح Lean لنتيجة شرطية اثباتا للجسر المشروط",
"",
f"العدد {report['summary']['connections']} المحجوب بجسر مفتوح او نموذج مضاد {report['summary']['blocked_or_dependency_open']} فجوة تغطية بلا مانع معروف مستقل {report['summary']['coverage_incomplete_without_known_blocker']} تغطية كاملة تحتاج حكما دلاليا موجبـا {report['summary']['coverage_complete_semantic_verdict_required']}",
"",
"| الوصل | الخطوات | مصور | غير مصور | رد | ق5 قديم | الحكم | الموانع |",
"| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |"]
for r in rows:
    lines.append(f"| {r['connection']} | {r['proof_steps']} | {r['formal_mapped']} | {r['missing_formal']} | {r['missing_reply']} | {r['stale_regress']} | {r['status']} | {' ; '.join(r['blockers'])} |")
OUTM.write_text("\n".join(lines)+"\n",encoding="utf-8")
print(json.dumps(report["summary"],ensure_ascii=False))
