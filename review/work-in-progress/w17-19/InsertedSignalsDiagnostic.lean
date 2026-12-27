import Init
namespace W17Inserted
-- Formal consequence only, not metaphysical admissibility of an interpreted world.
def Individual (E : Nat → Bool → Prop) : Prop := ∀ f, ∃ x, E x f
def Collective (E : Nat → Bool → Prop) : Prop := ∃ x, ∀ f, E x f
theorem collective_implies_individual (E : Nat → Bool → Prop) : Collective E → Individual E := by
  intro ⟨x,h⟩ f; exact ⟨x,h f⟩
def SeparateExplanation (x : Nat) (f : Bool) : Prop := x = (if f then 3 else 2)
theorem individual_without_collective : Individual SeparateExplanation ∧ ¬ Collective SeparateExplanation := by
  constructor
  · intro f; exact ⟨if f then 3 else 2,rfl⟩
  · intro ⟨x,h⟩
    have h2 : x = 2 := h false
    have h3 : x = 3 := h true
    have h23 : 2 = 3 := h2.symm.trans h3
    contradiction
-- A countervaluation with an unrelated uncaused occurrence, despite safety of the tested basis.
structure World where
  mechanism : Bool
  unrelated : Bool

def Close (_ : World) : Prop := True
def Basis (w : World) : Prop := w.mechanism = true
def Truth (w : World) : Prop := w.mechanism = true
def UncausedOther (w : World) : Prop := w.unrelated = true

theorem safety_and_unrelated_uncaused : (∀ w, Close w → Basis w → Truth w) ∧
    (∃ w, Close w ∧ UncausedOther w ∧ Basis w) ∧ (∃ w, Close w ∧ ¬ Truth w) := by
  exact ⟨fun _ _ h => h, ⟨⟨true,true⟩,True.intro,rfl,rfl⟩, ⟨⟨false,true⟩,True.intro,fun h => Bool.noConfusion h⟩⟩
-- Distinct histories outside a governed subsystem do not entail difference in its result.
theorem future_variation_preserves_result : ∃ w v : World, Close w ∧ Close v ∧
    w.unrelated ≠ v.unrelated ∧ Truth w ∧ Truth v := by
  exact ⟨⟨true,false⟩,⟨true,true⟩,True.intro,True.intro,fun h => Bool.noConfusion h,rfl,rfl⟩
-- Avicenna-style transfer from actual causation and necessary conditions.
theorem necessary_not_sufficient : ∃ C E : Prop, (E → C) ∧ ¬ (C → E) :=
  ⟨True,False,False.elim,fun h => h True.intro⟩
def Direct (c : Nat) (act : Bool) : Prop := c = (if act then 3 else 2)
def Earlier (a b : Nat) : Prop := a = 1 ∧ (b = 2 ∨ b = 3)
theorem two_outputs_common_earlier_without_common_direct :
    (∀ a, ∃ c, Direct c a ∧ Earlier 1 c) ∧ ¬ (∃ c, ∀ a, Direct c a) := by
  constructor
  · intro a; cases a
    · exact ⟨2,rfl,rfl,Or.inl rfl⟩
    · exact ⟨3,rfl,rfl,Or.inr rfl⟩
  · intro ⟨c,h⟩
    have h2 : c = 2 := h false
    have h3 : c = 3 := h true
    have h23 : 2 = 3 := h2.symm.trans h3
    contradiction
-- A ground of giving a form is not identified with the form it realizes merely by giving.
def Gives (c f : Nat) : Prop := c = 1 ∧ f = 2
def HasForm (c f : Nat) : Prop := c = f
theorem giving_without_identity_of_form : Gives 1 2 ∧ ¬ HasForm 1 2 := by
  exact ⟨⟨rfl,rfl⟩,fun h => by change 1 = 2 at h; contradiction⟩
-- Actual in one operation and not actual in another, no same-respect contrariety.
def ActualIn (r : Bool) : Prop := r = true
theorem actual_in_respect_not_absolute : ActualIn true ∧ ¬ ActualIn false := by
  exact ⟨rfl,fun h => Bool.noConfusion h⟩
#print axioms collective_implies_individual
#print axioms individual_without_collective
#print axioms safety_and_unrelated_uncaused
#print axioms future_variation_preserves_result
#print axioms necessary_not_sufficient
#print axioms two_outputs_common_earlier_without_common_direct
#print axioms giving_without_identity_of_form
#print axioms actual_in_respect_not_absolute
end W17Inserted
