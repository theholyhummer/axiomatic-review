import Init
namespace W21
-- The model keeps the authorial direction of sufficiency and the direction of proof separate.
def Intrinsic (bound : Prop) : Prop := bound
def Accidental (bound extra relates prefers : Prop) : Prop :=
  (¬ bound) ∧ extra ∧ relates ∧ prefers
-- Complete division of the sufficiency claim, given actual preference and its proposed grounds.
theorem classify (bound extra relates prefers : Prop)
    (division : bound ∨ ¬ bound)
    (actual : prefers)
    (outside : ¬ bound → extra ∧ relates) :
    Intrinsic bound ∨ Accidental bound extra relates prefers := by
  cases division with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr ⟨h, (outside h).1, (outside h).2, actual⟩
theorem incompatible (bound extra relates prefers : Prop) :
    ¬ (Intrinsic bound ∧ Accidental bound extra relates prefers) := by
  intro h
  exact h.2.1 h.1
theorem loss_of_relation (b e r p : Prop) (h : Accidental b e r p) (nr : ¬ r) : False :=
  nr h.2.2.1
-- An individual attribution requires what relates that particular predicate to the subject.
theorem conceptual_mediation (completeByBound : Prop) (dependOnOutside : Prop)
    (bridge : dependOnOutside → ¬ completeByBound) (h : dependOnOutside) : ¬ completeByBound :=
  bridge h
-- Countervaluation: same preference and differing actuality; no entailment of realization.
inductive Case where | pos | neg
def pref : Case → Prop := fun _ => True
def realizes : Case → Prop
  | .pos => True
  | .neg => False
theorem same_preference : pref Case.pos ∧ pref Case.neg := ⟨True.intro, True.intro⟩
theorem different_realization : realizes Case.pos ∧ ¬ realizes Case.neg := ⟨True.intro, id⟩
theorem no_actuality_from_preference : ¬ (∀ c : Case, pref c → realizes c) := by
  intro h
  exact h Case.neg True.intro
-- A formal inference from complete materials is not the occurrence of a cognitive report.
def appears : Case → Prop := fun _ => True
def valid : Case → Prop | .pos => True | .neg => False
theorem presence_not_validity : ¬ (∀ c : Case, appears c → valid c) := by
  intro h
  exact h Case.neg True.intro
theorem actual_not_all_valid (a : Prop) (hactual : a) :
    ¬ (∀ p : Prop, a → p) := by
  intro h
  exact h False hactual
theorem conclusion_from_material (materials result : Prop)
    (h : materials → result) (m : materials) : result := h m
#print axioms classify
#print axioms incompatible
#print axioms loss_of_relation
#print axioms conceptual_mediation
#print axioms same_preference
#print axioms different_realization
#print axioms no_actuality_from_preference
#print axioms presence_not_validity
#print axioms actual_not_all_valid
#print axioms conclusion_from_material
end W21
