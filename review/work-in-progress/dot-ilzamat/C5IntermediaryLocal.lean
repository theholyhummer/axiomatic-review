import Init

namespace C5Intermediary

/-- S: the proposed complete mediating account individuates this particular effect.
    D: the particular determination of that account is subject to the determinate
    explanandum (C5 §0 m6), not automatically a distinct external cause.
    F: a complete account of this very effect (C5 §0 m5 and t7). -/
theorem mediation_division (S D F : Prop)
    (division : S ∨ ¬ S)
    (determinate : S → D)
    (specificity : F → S) :
    (S ∧ D) ∨ (¬ S ∧ ¬ F) := by
  cases division with
  | inl hs => exact Or.inl ⟨hs, determinate hs⟩
  | inr hns => exact Or.inr ⟨hns, fun hf => hns (specificity hf)⟩

/-- An explanation in which the determination is preserved has the same
explanandum type under the existing local rule. No new external entity inferred. -/
theorem renewed_determination (S D : Prop) (hs : S) (m6 : S → D) : D :=
  m6 hs

/-- Only the explicit local bridge of C5 §III makes each determination require
a prior member of the same class. Its universality contradicts well-foundedness. -/
theorem universal_prior_determination_impossible {α : Type} (r : α → α → Prop)
    (wf : WellFounded r) (prior : ∀ a, ∃ b, r b a) (witness : α) : False :=
  wf.induction witness (fun a ih =>
    match prior a with
    | ⟨b, hb⟩ => ih b hb)

#print axioms mediation_division
#print axioms renewed_determination
#print axioms universal_prior_determination_impossible
end C5Intermediary
