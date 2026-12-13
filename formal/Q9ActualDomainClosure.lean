import BookProofs

namespace WaslFasl.Q9ActualDomainClosure

open WaslFasl.Q9Reconstruction

theorem denied_necessity_has_same_domain_witness
    {World : Type} (holds : World → Prop)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (notNecessary : ¬ ∀ w, holds w) :
    ∃ w, ¬ holds w := by
  cases split (∃ w, ¬ holds w) with
  | inl witness => exact witness
  | inr noWitness =>
      have all : ∀ w, holds w := by
        intro w
        cases split (holds w) with
        | inl positive => exact positive
        | inr negative => exact False.elim (noWitness ⟨w, negative⟩)
      exact False.elim (notNecessary all)

theorem actuality_and_denied_necessity_yield_same_domain_possibility
    {World : Type} (holds : World → Prop)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (actualWorld : World) (actual : holds actualWorld)
    (notNecessary : ¬ ∀ w, holds w) :
    ∃ negativeWorld, ¬ holds negativeWorld ∧ PossibleByRelation holds := by
  obtain ⟨negativeWorld, negative⟩ :=
    denied_necessity_has_same_domain_witness holds split notNecessary
  exact ⟨negativeWorld, negative,
    positive_and_negative_witnesses_establish_relation actual negative⟩

#print axioms denied_necessity_has_same_domain_witness
#print axioms actuality_and_denied_necessity_yield_same_domain_possibility

end WaslFasl.Q9ActualDomainClosure
