import BookProofs

namespace WaslFasl.ConnectionsTwentyOneToTwentyFiveAudit

namespace W21
theorem finite_actualization_does_not_force_bearer_persistence :
    ∃ (bearer capacity act : Bool → Prop),
      bearer false ∧ capacity false ∧ act true ∧ ¬ bearer true :=
  ⟨fun stage => stage = false, fun stage => stage = false,
    fun stage => stage = true, rfl, rfl, rfl, by decide⟩
end W21

namespace W215
theorem actual_flow_does_not_entail_appearance_potency :
    ∃ (actual appearancePotency : Bool → Prop),
      actual true ∧ ¬ appearancePotency true :=
  ⟨fun _ => True, fun _ => False, True.intro, id⟩
end W215

namespace W22
theorem unending_succession_can_repeat_finitely_many_types :
    ∃ typeOf : Nat → Bool,
      (∀ n, typeOf (n+2) = typeOf n) ∧
      (∀ n, n < n+1) :=
  ⟨fun n => n % 2 == 1, by
      intro n
      simp [Nat.add_mod], Nat.lt_succ_self⟩

theorem two_type_succession_refutes_novel_type_inference :
    ∃ stageType : Nat → Bool,
      (∀ n, stageType (n+2) = stageType n) ∧
      ¬ (∀ n, ∀ m, m ≤ n → stageType (n+1) ≠ stageType m) := by
  refine ⟨fun n => n % 2 == 1, ?_, ?_⟩
  · intro n
    simp [Nat.add_mod]
  · intro fresh
    have h := fresh 1 0 (by decide)
    norm_num at h

end W22

namespace W23
theorem fixed_hyle_does_not_entail_unique_fixed_subject :
    ∃ fixed : Bool → Prop,
      fixed true ∧ fixed false ∧ true ≠ false :=
  ⟨fun _ => True, True.intro, True.intro, by decide⟩
end W23

namespace W24
theorem fixed_appearance_limit_does_not_force_invariant_external_type :
    ∃ (appearanceLimit externalType : Bool → Bool),
      appearanceLimit true = appearanceLimit false ∧
      externalType true ≠ externalType false :=
  ⟨fun _ => true, fun world => world, rfl, by decide⟩
end W24

namespace W25
theorem current_sign_can_refer_to_a_noncurrent_past_event :
    ∃ (current : Bool → Prop) (refers : Bool → Bool → Prop),
      current true ∧ ¬ current false ∧ refers true false :=
  ⟨fun event => event = true, fun sign referent => sign = true ∧ referent = false,
    rfl, by decide, ⟨rfl,rfl⟩⟩
end W25

#print axioms W21.finite_actualization_does_not_force_bearer_persistence
#print axioms W215.actual_flow_does_not_entail_appearance_potency
#print axioms W22.unending_succession_can_repeat_finitely_many_types
#print axioms W22.two_type_succession_refutes_novel_type_inference
#print axioms W23.fixed_hyle_does_not_entail_unique_fixed_subject
#print axioms W24.fixed_appearance_limit_does_not_force_invariant_external_type
#print axioms W25.current_sign_can_refer_to_a_noncurrent_past_event

end WaslFasl.ConnectionsTwentyOneToTwentyFiveAudit
