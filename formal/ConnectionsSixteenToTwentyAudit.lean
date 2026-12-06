import BookProofs

namespace WaslFasl.ConnectionsSixteenToTwentyAudit

namespace W16

theorem excluding_form_and_hyle_does_not_exclude_a_distinct_external_ground :
    ∃ (form hyle externalGround effect : Bool → Prop),
      (∀ x, ¬ form x) ∧
      (∀ x, ¬ hyle x) ∧
      externalGround true ∧ effect true :=
  ⟨fun _ => False, fun _ => False, fun x => x = true, fun x => x = true,
    fun _ => id, fun _ => id, rfl, rfl⟩

end W16

namespace W17

theorem distinct_bearers_can_share_one_motion_kind :
    ∃ motionKind : Bool → Unit,
      true ≠ false ∧ motionKind true = motionKind false :=
  ⟨fun _ => (), by decide, rfl⟩

end W17

namespace W18

theorem common_actuality_predicate_does_not_identify_two_subjects :
    ∃ (actual : Bool → Prop),
      actual true ∧ actual false ∧ true ≠ false :=
  ⟨fun _ => True, True.intro, True.intro, by decide⟩

end W18

namespace W19

theorem nonnegability_in_one_respect_does_not_yield_all_respect_necessity :
    ∃ holds : Bool → Prop,
      holds true ∧ ¬ holds false :=
  ⟨fun state => state = true, rfl, by decide⟩

end W19

namespace W20

theorem one_item_can_be_condition_and_agent_in_different_relations_without_cycle :
    ∃ (condition agent : Bool → Bool → Prop),
      condition true false ∧
      agent true false ∧
      ¬ condition false true ∧
      ¬ agent false true :=
  ⟨fun a b => a = true ∧ b = false,
    fun a b => a = true ∧ b = false,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    fun h => Bool.noConfusion h.1,
    fun h => Bool.noConfusion h.1⟩

theorem irreflexivity_does_not_imply_termination :
    ∃ prior : Nat → Nat → Prop,
      (∀ n, ¬ prior n n) ∧ (∀ n, prior n (n+1)) :=
  ⟨fun a b => a < b, Nat.lt_irrefl, Nat.lt_succ_self⟩

end W20

#print axioms W16.excluding_form_and_hyle_does_not_exclude_a_distinct_external_ground
#print axioms W17.distinct_bearers_can_share_one_motion_kind
#print axioms W18.common_actuality_predicate_does_not_identify_two_subjects
#print axioms W19.nonnegability_in_one_respect_does_not_yield_all_respect_necessity
#print axioms W20.one_item_can_be_condition_and_agent_in_different_relations_without_cycle
#print axioms W20.irreflexivity_does_not_imply_termination

end WaslFasl.ConnectionsSixteenToTwentyAudit
