import BookProofs

namespace WaslFasl.ConnectionsElevenThirteenRepair

theorem strict_mutual_grounding_impossible
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ {a b c}, prior a b → prior b c → prior a c)
    {a b : A} (hab : prior a b) (hba : prior b a) : False :=
  irrefl a (trans hab hba)

theorem specialization_supplies_a_distinguisher
    {A : Type} (occurs : A → Prop) {a b : A}
    (ha : occurs a) (hb : ¬ occurs b) :
    ∃ P : A → Prop, P a ∧ ¬ P b :=
  ⟨occurs, ha, hb⟩

theorem persistent_capacity_does_not_entail_all_actualizations :
    ∃ (capacity actual : Nat → Prop),
      (∀ n, capacity n) ∧ (∃ n, ¬ actual n) := by
  refine ⟨fun _ => True, fun n => n = 0, ?_, ?_⟩
  · intro n
    trivial
  · exact ⟨1, by decide⟩

theorem bearer_capacity_is_universal_on_bearers
    {A : Type} (bearer capacity : A → Prop)
    (h : ∀ x, bearer x → capacity x) :
    ∀ x, bearer x → capacity x :=
  h

#print axioms strict_mutual_grounding_impossible
#print axioms specialization_supplies_a_distinguisher
#print axioms persistent_capacity_does_not_entail_all_actualizations
#print axioms bearer_capacity_is_universal_on_bearers

end WaslFasl.ConnectionsElevenThirteenRepair
