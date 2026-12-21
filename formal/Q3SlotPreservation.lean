import Init

namespace WaslFasl.Q3SlotPreservation

/-- Among the slots of one fixed evaluation, the chosen slot and its
complement exhaust the original domain given the stated pivot split.
This theorem does not supply a case rule for the ambient logic. -/
theorem universal_slots {I : Type} (pivot : I) (P : I → Prop)
    (split : ∀ i, i = pivot ∨ i ≠ pivot) :
    (∀ i, P i) ↔ P pivot ∧ (∀ i, i ≠ pivot → P i) := by
  constructor
  · intro hall
    exact ⟨hall pivot, fun i _ => hall i⟩
  · intro h i
    rcases split i with e | ne
    · cases e
      exact h.1
    · exact h.2 i ne

theorem existential_slots {I : Type} (pivot : I) (P : I → Prop)
    (split : ∀ i, i = pivot ∨ i ≠ pivot) :
    (∃ i, P i) ↔ P pivot ∨ (∃ i, i ≠ pivot ∧ P i) := by
  constructor
  · rintro ⟨i, hi⟩
    rcases split i with e | ne
    · cases e
      exact .inl hi
    · exact .inr ⟨i, ne, hi⟩
  · rintro (hp | ⟨i, _, hi⟩)
    · exact ⟨pivot, hp⟩
    · exact ⟨i, hi⟩

/-- An application evaluates its original nonempty list of materials.
No assertion about an earlier act or its actual terms follows from
this representation. -/
theorem nonempty_list_application {A : Type} (R : List A → Prop)
    (first : A) (tail : List A) :
    (fun args : A × List A => R (args.1 :: args.2)) (first, tail) ↔
      R (first :: tail) := Iff.rfl

#print axioms universal_slots
#print axioms existential_slots
#print axioms nonempty_list_application

end WaslFasl.Q3SlotPreservation
