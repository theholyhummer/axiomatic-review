inductive Reach {S : Type} (R : S → S → Prop) : S → S → Prop
| refl (s) : Reach R s s
| step {s t u} : Reach R s t → R t u → Reach R s u

theorem preserve_along {S : Type} {R : S → S → Prop} {Empty : S → Prop}
    (pres : ∀ s t, R s t → Empty s → Empty t)
    {s t : S} (h : Reach R s t) (e : Empty s) : Empty t := by
  induction h with
  | refl => exact e
  | step prev rel ih => exact pres _ _ rel ih

theorem finite_first_nonempty {S : Type} {R : S → S → Prop} {Empty : S → Prop}
    (dec : ∀ s, Empty s ∨ ¬ Empty s)
    {s t : S} (h : Reach R s t) (a : Empty s) (b : ¬ Empty t) :
    ∃ x y, Reach R s x ∧ R x y ∧ Empty x ∧ ¬ Empty y := by
  induction h with
  | refl => exact False.elim (b a)
  | @step mid last prev rel ih =>
      cases dec mid with
      | inl e => exact ⟨mid, last, prev, rel, e, b⟩
      | inr ne => exact ih ne

theorem arbitrary_descriptive_bundle_not_entail_norm {D : Type}
    (P : D → Prop) (d : D) (h : P d) :
    ¬ (∀ (w : D × Bool), P w.1 → w.2 = true) := by
  intro ent
  have b := ent (d, false) h
  exact Bool.noConfusion b

-- A rule identifying a normative fact with a descriptive property is not
-- forbidden by the finite first-entry theorem. Its truth is a separate issue.
def Command (a : Bool) : Prop := a = true
def Wrong (a : Bool) : Prop := Command a

theorem identity_model :
    (∀ a, Wrong a ↔ Command a) ∧ Wrong true := by
  exact ⟨fun _ => ⟨fun h => h, fun h => h⟩, rfl⟩

theorem transition_can_add_norm :
    Reach (fun s t : Bool => s = false ∧ t = true) false true := by
  exact Reach.step (Reach.refl false) ⟨rfl,rfl⟩

#print axioms preserve_along
#print axioms finite_first_nonempty
#print axioms arbitrary_descriptive_bundle_not_entail_norm
#print axioms identity_model
#print axioms transition_can_add_norm
