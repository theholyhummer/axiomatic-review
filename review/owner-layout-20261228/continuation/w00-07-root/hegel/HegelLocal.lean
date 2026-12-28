-- Countermodel to an entailment from common absence of determinations alone.
inductive Moment | being | nothing deriving DecidableEq
structure Valuation where
  content : Moment → Unit
  transition : Moment → Moment → Prop

def sharedContent (v : Valuation) : Prop := v.content .being = v.content .nothing

def becoming (v : Valuation) : Prop := v.transition .being .nothing ∨ v.transition .nothing .being

def counter : Valuation := ⟨fun _ => (), fun _ _ => False⟩
theorem counter_shared : sharedContent counter := rfl
theorem counter_no_becoming : ¬ becoming counter := fun h => h.elim id id
theorem common_content_does_not_entail_becoming : ¬ (∀ v, sharedContent v → becoming v) :=
  fun h => counter_no_becoming (h counter counter_shared)
-- Difference of roles is compatible with identical abstract content.
theorem distinct_roles_equal_content : Moment.being ≠ Moment.nothing ∧ sharedContent counter :=
  ⟨fun h => Moment.noConfusion h, rfl⟩
#print axioms counter_shared
#print axioms counter_no_becoming
#print axioms common_content_does_not_entail_becoming
#print axioms distinct_roles_equal_content
