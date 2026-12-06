import BookProofs

set_option warningAsError true

namespace WaslFasl.OpenClaimIndependence

/-- Q6 step 41 needs only the strict-cycle part of Q5.  No regress-elimination
claim is used: if the criterion is prior to the judgment and the same judgment
is prior to that criterion in one strict transitive relation, irreflexivity is
violated. -/
theorem q6_self_constituted_truth_criterion_is_a_strict_cycle
    {Node : Type} (prior : Node → Node → Prop)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    (criterion judgment : Node)
    (criterionBefore : prior criterion judgment)
    (judgmentBefore : prior judgment criterion) : False :=
  (WaslFasl.PriorTwo.Q5.strict_dependence_excludes_mutuality
    prior transitive irreflexive criterion judgment)
      ⟨criterionBefore, judgmentBefore⟩

/-- The exact currently formalized Q5 local material admits a strict,
transitive, actually occupied predecessor structure with no basis. -/
theorem q5_current_materials_allow_groundless_regress :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  WaslFasl.PriorTwo.Q5.strict_transitive_actual_regress_countermodel

/-- The same obstruction applies to an unrestricted terminal-bearer inference
when support is represented only by the Q5 local strict-dependence material. -/
theorem q7_current_support_material_allows_no_terminal_bearer :
    ∃ (prior : Nat → Nat → Prop) (actual : Nat → Prop),
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      (∀ a, ¬ prior a a) ∧
      actual 0 ∧
      (∀ x, actual x → ∃ y, prior y x ∧ actual y) ∧
      ¬ (∃ root, actual root ∧ ∀ y, ¬ prior y root) :=
  q5_current_materials_allow_groundless_regress

open WaslFasl.CrossFoundationAudit

/-- Corrective truth behavior can be realized while the represented external
ontology is empty.  Hence correction plus report-independence alone does not
establish an objective external token. -/
theorem q6_truth_correction_does_not_force_external_ontology :
    ∃ external : Prop, ¬ external ∧
      correct true true true ∧ ¬ correct true false true ∧
      (∀ f j : Bool, correct true f j ↔ f = j) ∧
      (∀ f j : Bool, ¬ correct false f j) :=
  idealist_correction_with_no_external_ontology

/-- Independence from an individual report is compatible with constitution
of the criterion by the total-awareness state. -/
theorem q74_report_independence_allows_total_awareness_constitution :
    ∃ (report totalAwareness criterion : Bool → Prop),
      report true ∧ report false ∧
      totalAwareness true ∧ ¬ totalAwareness false ∧
      criterion true ∧ ¬ criterion false ∧
      (∀ w, criterion w ↔ totalAwareness w) :=
  WaslFasl.ChapterOneEarlyPropositions.Q74Final.report_independence_does_not_force_total_awareness_independence

open WaslFasl.ChapterOneClosing

/-- Q23's present model admits an intrinsic foundation with concrete identity. -/
theorem q23_current_semantics_admit_intrinsic_concrete_root :
    HoldsByItself Subject.foundation ∧
      ConcreteAct Subject.foundation = Subject.foundation := by
  exact ⟨ranked_model_has_an_intrinsic_subject_and_concrete_identity.1,
    ranked_model_has_an_intrinsic_subject_and_concrete_identity.2.1⟩

/-- The same intrinsic root persists in a grounding model that has no infinite
StrictGround chain.  Thus closing Q5 regress does not by itself close Q23. -/
theorem q23_intrinsic_root_coexists_with_founded_grounding :
    HoldsByItself Subject.foundation ∧
      ¬ (∃ chain : Nat → Subject,
        ∀ n, StrictGround (chain (n + 1)) (chain n)) := by
  exact ⟨ranked_model_has_an_intrinsic_subject_and_concrete_identity.1,
    ranked_model_admits_no_infinite_chain_from_any_subject⟩

#print axioms q6_self_constituted_truth_criterion_is_a_strict_cycle
#print axioms q5_current_materials_allow_groundless_regress
#print axioms q7_current_support_material_allows_no_terminal_bearer
#print axioms q6_truth_correction_does_not_force_external_ontology
#print axioms q74_report_independence_allows_total_awareness_constitution
#print axioms q23_current_semantics_admit_intrinsic_concrete_root
#print axioms q23_intrinsic_root_coexists_with_founded_grounding

end WaslFasl.OpenClaimIndependence
