import ConnectionsFiveToTenClosure

namespace WaslFasl.ConnectionsFiveToTenFullCoverage

namespace W5
theorem coverage :
    ∃ ref : Bool → Unit, false ≠ true ∧ ref false = ref true :=
  WaslFasl.ConnectionsFiveToTenClosure.W5.distinct_presentations_can_share_referent
#print axioms coverage
end W5

namespace W6
theorem coverage :
    (∃ ground : Bool → Bool, ¬ ∃ g, ∀ x, ground x = g) ∧
    (∀ {Item Ground : Type} (truth : Item → Prop) (supports : Ground → Item → Prop),
      (∀ x, truth x → ∃ g, supports g x) →
      ∀ x, truth x → ∃ g, supports g x) := by
  constructor
  · exact WaslFasl.ConnectionsFiveToTenClosure.W6.local_truth_grounds_need_not_be_one_ground
  · intro Item Ground truth supports h
    exact WaslFasl.ConnectionsFiveToTenClosure.W6.each_true_item_can_have_its_own_ground truth supports h
#print axioms coverage
end W6

namespace W65
theorem distributed_support_does_not_collapse_to_one_ground :
    ∃ ground : Bool → Bool,
      (∀ x, ∃ g, g = ground x) ∧ ¬ ∃ g, ∀ x, ground x = g := by
  refine ⟨fun x => x, ?_, ?_⟩
  · intro x
    exact ⟨x, rfl⟩
  · rintro ⟨g, h⟩
    have h0 : false = g := h false
    have h1 : true = g := h true
    have bad : false = true := h0.trans h1.symm
    cases bad
#print axioms distributed_support_does_not_collapse_to_one_ground
end W65

namespace W7
theorem coverage :
    (∃ (capacity actual : Bool → Prop), capacity false ∧ ¬ actual false) := 
  WaslFasl.ConnectionsFiveToTenClosure.W7.capacity_does_not_entail_target_actuality
#print axioms coverage
end W7

namespace W8
theorem finite_capacity_model :
    ∃ capacity : Nat → Prop, ∃ k, ∀ n, capacity n → n ≤ k := by
  refine ⟨fun n => n = 0, 0, ?_⟩
  intro n hn
  cases hn
  exact Nat.le_refl 0
#print axioms finite_capacity_model

theorem unbounded_capacity_model :
    ∃ capacity : Nat → Prop,
      (∀ n, capacity n) ∧ ¬ ∃ k, ∀ n, capacity n → n ≤ k :=
  WaslFasl.ConnectionsFiveToTenClosure.W8.capacity_alone_supplies_no_finite_bound
#print axioms unbounded_capacity_model

theorem coverage :
    (∃ capacity : Nat → Prop, ∃ k, ∀ n, capacity n → n ≤ k) ∧
    (∃ capacity : Nat → Prop,
      (∀ n, capacity n) ∧ ¬ ∃ k, ∀ n, capacity n → n ≤ k) :=
  ⟨finite_capacity_model, unbounded_capacity_model⟩
#print axioms coverage
end W8

namespace W85
theorem coverage :
    ∃ accepts : Bool → Unit → Prop,
      accepts false () ∧ accepts true () ∧ false ≠ true :=
  WaslFasl.ConnectionsFiveToTenClosure.W85.same_capacity_kind_allows_two_bearers
#print axioms coverage
end W85

namespace W9
theorem coverage :
    (∃ carrier : Bool → Bool, ¬ ∃ b, ∀ s, carrier s = b) ∧
    (∀ {Stage Bearer : Type} (carrier : Stage → Bearer) (b : Bearer),
      (∀ s, carrier s = b) → ∀ s, carrier s = b) := by
  constructor
  · exact WaslFasl.ConnectionsFiveToTenClosure.W9.stagewise_bearers_need_not_be_one_bearer
  · intro Stage Bearer carrier b same
    exact WaslFasl.ConnectionsFiveToTenClosure.W9.identity_bridge_yields_one_bearer carrier b same
#print axioms coverage
end W9

namespace W10
theorem coverage :
    (∃ (occurs accepts : Bool → Prop), occurs false ∧ ¬ accepts false) :=
  WaslFasl.ConnectionsFiveToTenClosure.W10.existence_does_not_entail_material_acceptance
#print axioms coverage
end W10

end WaslFasl.ConnectionsFiveToTenFullCoverage
