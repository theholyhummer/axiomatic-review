import Lean
namespace Q5M10UniformModalScope
universe u
variable {R : Type u}
-- This is an exact constructive consequence of strict comparison:
-- an alleged joint grant rule is extensionally valid precisely if its
-- combined premises are nowhere realized, when prohibition holds.
theorem conditionalGrantUnderProhibition
  (C HA HR : R → Prop)
  (rho : ∀ r, (HA r ∧ HR r) → False) :
  (∀ r, C r → HA r ∧ HR r) ↔ ¬ (∃ r, C r) := by
  constructor
  · intro law ex
    obtain ⟨r,c⟩ := ex
    exact rho r (law r c)
  · intro no r c
    exact False.elim (no ⟨r,c⟩)

-- A witnessed joint possibility always produces a decisive refutation
-- of joint impossibility, without a double-negation elimination.
theorem exhibitedGivesNonImpossibility {X : Prop} (x : X) :
  (X → False) → False := fun n => n x

-- Both readings of object-level "possibility" normalize to ¬¬X.
inductive Possibility (X : Prop) : Prop where
  | exhibited : X → Possibility X
  | rejectsImpossible : ((X → False) → False) → Possibility X

theorem normalizePossibility {X : Prop} (p : Possibility X) :
  (X → False) → False := by
  cases p with
  | exhibited x => exact exhibitedGivesNonImpossibility x
  | rejectsImpossible n => exact n

theorem noJointPossibility {X : Prop} (rho : X → False) :
  Possibility X → False :=
  fun p => normalizePossibility p rho

-- Stronger: valid conditional joint grant + prohibition coexist in a
-- nonempty domain in which each right has an established separate resource.
-- Only combined input is empty; no arbitrary total-comparison premise.
def A (r : Bool) : Prop := r = false
def B (r : Bool) : Prop := r = true
def C (r : Bool) : Prop := A r ∧ B r
theorem separateRightsYesCompleteNo (r : Bool) :
    (A r ∧ B r) → False := by
  intro ab
  exact Bool.noConfusion (ab.1.symm.trans ab.2)
theorem compatibleRuleAndProhibition :
  (∃ r, A r) ∧ (∃ r, B r) ∧
  (∀ r, C r → A r ∧ B r) ∧
  (∀ r, (A r ∧ B r) → False) ∧
  ¬ Possibility (∃ r, A r ∧ B r) := by
  refine ⟨⟨false,rfl⟩,⟨true,rfl⟩,fun _ h => h,
    separateRightsYesCompleteNo,?_⟩
  exact noJointPossibility (fun h => by
    obtain ⟨r,ab⟩ := h
    exact separateRightsYesCompleteNo r ab)
#print axioms conditionalGrantUnderProhibition
#print axioms exhibitedGivesNonImpossibility
#print axioms normalizePossibility
#print axioms noJointPossibility
#print axioms separateRightsYesCompleteNo
#print axioms compatibleRuleAndProhibition
end Q5M10UniformModalScope
