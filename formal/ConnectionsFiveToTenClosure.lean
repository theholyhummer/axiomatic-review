import BookProofs

namespace WaslFasl.ConnectionsFiveToTenClosure

namespace W5
theorem distinct_presentations_can_share_referent :
    ∃ ref : Bool → Unit, false ≠ true ∧ ref false = ref true :=
  ⟨fun _ => (), by decide, rfl⟩
#print axioms distinct_presentations_can_share_referent
end W5

namespace W6
theorem local_truth_grounds_need_not_be_one_ground :
    ∃ ground : Bool → Bool, ¬ ∃ g, ∀ x, ground x = g := by
  refine ⟨fun x => x, ?_⟩
  rintro ⟨g, h⟩
  have h0 : false = g := h false
  have h1 : true = g := h true
  have bad : false = true := h0.trans h1.symm
  cases bad
#print axioms local_truth_grounds_need_not_be_one_ground

theorem each_true_item_can_have_its_own_ground
    {Item Ground : Type} (truth : Item → Prop) (supports : Ground → Item → Prop)
    (h : ∀ x, truth x → ∃ g, supports g x) :
    ∀ x, truth x → ∃ g, supports g x := h
#print axioms each_true_item_can_have_its_own_ground
end W6

namespace W7
structure Capacity (Bearer Act : Type) where
  bearer : Bearer
  target : Act

theorem capacity_has_a_bearer {Bearer Act : Type} (c : Capacity Bearer Act) :
    ∃ b, b = c.bearer := ⟨c.bearer, rfl⟩
#print axioms capacity_has_a_bearer

theorem capacity_does_not_entail_target_actuality :
    ∃ (capacity actual : Bool → Prop), capacity false ∧ ¬ actual false :=
  ⟨fun _ => True, fun _ => False, True.intro, fun h => h⟩
#print axioms capacity_does_not_entail_target_actuality
end W7

namespace W8
theorem capacity_alone_supplies_no_finite_bound :
    ∃ capacity : Nat → Prop,
      (∀ n, capacity n) ∧ ¬ ∃ k, ∀ n, capacity n → n ≤ k := by
  refine ⟨fun _ => True, fun _ => True.intro, ?_⟩
  rintro ⟨k, hk⟩
  exact Nat.not_succ_le_self k (hk (Nat.succ k) True.intro)
#print axioms capacity_alone_supplies_no_finite_bound
end W8

namespace W85
theorem same_capacity_kind_allows_two_bearers :
    ∃ accepts : Bool → Unit → Prop,
      accepts false () ∧ accepts true () ∧ false ≠ true := by
  refine ⟨fun _ _ => True, True.intro, True.intro, by decide⟩
#print axioms same_capacity_kind_allows_two_bearers
end W85

namespace W9
theorem stagewise_bearers_need_not_be_one_bearer :
    ∃ carrier : Bool → Bool, ¬ ∃ b, ∀ s, carrier s = b := by
  refine ⟨fun s => s, ?_⟩
  rintro ⟨b, h⟩
  have h0 : false = b := h false
  have h1 : true = b := h true
  have bad : false = true := h0.trans h1.symm
  cases bad
#print axioms stagewise_bearers_need_not_be_one_bearer

theorem identity_bridge_yields_one_bearer {Stage Bearer : Type}
    (carrier : Stage → Bearer) (b : Bearer) (same : ∀ s, carrier s = b) :
    ∀ s, carrier s = b := same
#print axioms identity_bridge_yields_one_bearer
end W9

namespace W10
theorem accepted_actualization_has_a_bearer
    {Bearer Form : Type} (accepts : Bearer → Form → Prop)
    (b : Bearer) (f : Form) (h : accepts b f) :
    ∃ x, accepts x f := ⟨b, h⟩
#print axioms accepted_actualization_has_a_bearer

theorem existence_does_not_entail_material_acceptance :
    ∃ (exists accepts : Bool → Prop), exists false ∧ ¬ accepts false :=
  ⟨fun _ => True, fun _ => False, True.intro, fun h => h⟩
#print axioms existence_does_not_entail_material_acceptance
end W10

end WaslFasl.ConnectionsFiveToTenClosure
