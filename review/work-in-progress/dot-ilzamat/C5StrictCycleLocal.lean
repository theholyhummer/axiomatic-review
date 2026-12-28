namespace C5
theorem noStrictTwoCycle {α : Type} (r : α → α → Prop)
    (transitive : ∀ a b c, r a b → r b c → r a c)
    (irreflexive : ∀ a, ¬ r a a)
    (a b : α) (ab : r a b) (ba : r b a) : False :=
  irreflexive a (transitive a b a ab ba)
-- A symmetric relation is not itself a strict explanatory order.
theorem symmetricRelationConsistent : ∃ (r : Bool → Bool → Prop),
    r true false ∧ r false true ∧ ¬ r true true := by
  refine ⟨fun a b => a ≠ b, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro h; exact h rfl
#print axioms noStrictTwoCycle
#print axioms symmetricRelationConsistent
end C5
