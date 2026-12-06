import BookProofs

namespace WaslFasl.ConnectionsElevenToFifteenAudit

namespace W11

theorem local_acceptance_condition_does_not_entail_universal_existence_condition :
    ∃ (realized capable hyle : Bool → Prop),
      (∀ x, capable x → realized x → hyle x) ∧
      realized false ∧ ¬ hyle false := by
  refine ⟨fun _ => True, fun x => x = true, fun x => x = true, ?_, True.intro, ?_⟩
  · intro x capableX _
    exact capableX
  · decide

end W11

namespace W12

theorem modal_second_intention_is_distinct_from_appearance_potency :
    ∃ (holds appearancePotency : Bool → Prop),
      holds true ∧
      (¬ ∀ state, holds state) ∧
      (¬ ∀ state, ¬ holds state) ∧
      ¬ appearancePotency true := by
  refine ⟨fun state => state = true, fun _ => False, rfl, ?_, ?_, id⟩
  · intro necessary
    exact Bool.noConfusion (necessary false)
  · intro impossible
    exact impossible true rfl

theorem q9_possibility_survives_as_judgmental_second_intention :
    ∃ (holds : Bool → Prop),
      holds true ∧ (¬ ∀ state, holds state) ∧ (¬ ∀ state, ¬ holds state) := by
  refine ⟨fun state => state = true, rfl, ?_, ?_⟩
  · intro necessary
    exact Bool.noConfusion (necessary false)
  · intro impossible
    exact impossible true rfl

end W12

namespace W124

def CompleteAppearance
    (received oriented distinguished composed respectFixed : Prop) : Prop :=
  received ∧ oriented ∧ distinguished ∧ composed ∧ respectFixed

theorem complete_appearance_requires_all_cognitive_operations
    {received oriented distinguished composed respectFixed : Prop}
    (complete : CompleteAppearance received oriented distinguished composed respectFixed) :
    received ∧ oriented ∧ distinguished ∧ composed ∧ respectFixed :=
  complete

theorem possibility_alone_does_not_supply_complete_appearance :
    ∃ (possible complete : Prop), possible ∧ ¬ complete :=
  ⟨True, False, True.intro, id⟩

end W124

namespace W13

theorem directed_potency_does_not_entail_actualized_act :
    ∃ (potency actualized : Bool → Prop),
      potency true ∧ ¬ actualized true :=
  ⟨fun _ => True, fun _ => False, True.intro, id⟩

theorem endpoint_determination_can_hold_without_endpoint_occurrence :
    ∃ (designates : Bool → Bool → Prop) (actualized : Bool → Prop),
      designates true true ∧ ¬ actualized true :=
  ⟨fun bearer target => bearer = target, fun _ => False, rfl, id⟩

end W13

namespace W14

theorem intrinsic_state_can_remain_invariant_while_relation_varies :
    ∃ (actual : Bool → Prop) (intrinsic relationState : Bool → Bool),
      (∀ s, actual s) ∧
      WaslFasl.ConnectionFourteenAudit.Invariant intrinsic ∧
      WaslFasl.ConnectionFourteenAudit.VariableState relationState :=
  WaslFasl.ConnectionFourteenAudit.actual_source_may_be_invariant_with_variable_relation

theorem distinct_actual_ground_can_exist_without_self_priority :
    ∃ (actual : Bool → Prop) (prior : Bool → Bool → Prop),
      (∀ a, actual a) ∧
      (∀ a, ¬ prior a a) ∧
      (∀ a b c, prior a b → prior b c → prior a c) ∧
      prior false true :=
  WaslFasl.ConnectionFourteenAudit.a_distinct_actual_ground_need_not_precede_itself

end W14

namespace W145

theorem a_result_depending_on_an_open_premise_does_not_establish_that_premise :
    ∃ (premise result : Prop), (premise → result) ∧ result ∧ ¬ premise :=
  ⟨False, True, fun impossible => False.elim impossible, True.intro, id⟩

end W145

namespace W147

theorem failed_proof_routes_do_not_entail_nonexistence :
    ∃ (routeSucceeds realized : Prop),
      ¬ routeSucceeds ∧ realized :=
  ⟨False, True, id, True.intro⟩

end W147

namespace W15

structure DirectedPotency (Bearer Act : Type) where
  bearer : Bearer
  endpoint : Act

def SpecialMotionRelation {Bearer Act : Type} (p : DirectedPotency Bearer Act) (a : Act) : Prop :=
  a = p.endpoint

theorem directed_potency_has_special_motion_relation
    {Bearer Act : Type} (p : DirectedPotency Bearer Act) :
    ∃ a, SpecialMotionRelation p a :=
  ⟨p.endpoint, rfl⟩

theorem directed_endpoint_does_not_entail_actualized_endpoint :
    ∃ (p : DirectedPotency Unit Bool) (actualized : Bool → Prop),
      SpecialMotionRelation p p.endpoint ∧ ¬ actualized p.endpoint := by
  refine ⟨⟨(), true⟩, fun _ => False, rfl, ?_⟩
  exact id

theorem special_motion_relation_retains_its_bearer
    {Bearer Act : Type} (p : DirectedPotency Bearer Act) :
    ∃ b, b = p.bearer ∧ ∃ a, SpecialMotionRelation p a :=
  ⟨p.bearer, rfl, p.endpoint, rfl⟩

theorem positive_potency_can_exist_without_actualized_motion :
    ∃ (hyle potency actualMotion : Bool → Prop),
      (∀ x, hyle x → potency x) ∧
      hyle true ∧ ¬ actualMotion true :=
  ⟨fun _ => True, fun _ => True, fun _ => False,
    fun _ _ => True.intro, True.intro, id⟩

theorem irreflexivity_does_not_exclude_an_unending_chain :
    ∃ prior : Nat → Nat → Prop,
      (∀ n, ¬ prior n n) ∧
      (∀ n, prior n (n + 1)) :=
  ⟨fun a b => a < b, Nat.lt_irrefl, Nat.lt_succ_self⟩

end W15

#print axioms W11.local_acceptance_condition_does_not_entail_universal_existence_condition
#print axioms W12.modal_second_intention_is_distinct_from_appearance_potency
#print axioms W12.q9_possibility_survives_as_judgmental_second_intention
#print axioms W124.complete_appearance_requires_all_cognitive_operations
#print axioms W124.possibility_alone_does_not_supply_complete_appearance
#print axioms W13.directed_potency_does_not_entail_actualized_act
#print axioms W13.endpoint_determination_can_hold_without_endpoint_occurrence
#print axioms W14.intrinsic_state_can_remain_invariant_while_relation_varies
#print axioms W14.distinct_actual_ground_can_exist_without_self_priority
#print axioms W145.a_result_depending_on_an_open_premise_does_not_establish_that_premise
#print axioms W147.failed_proof_routes_do_not_entail_nonexistence
#print axioms W15.directed_potency_has_special_motion_relation
#print axioms W15.directed_endpoint_does_not_entail_actualized_endpoint
#print axioms W15.special_motion_relation_retains_its_bearer
#print axioms W15.positive_potency_can_exist_without_actualized_motion
#print axioms W15.irreflexivity_does_not_exclude_an_unending_chain

end WaslFasl.ConnectionsElevenToFifteenAudit
