/- E7 exact original title 7EC82F0D. Scope audit, not a proof of theistic truth:
   local definitions of sufficient actual ground and alternative possibility do not
   exclude every coherent concept of will. -/
namespace E7
structure State where
  prior : Bool
  willing : Bool
  action : Bool
  deriving DecidableEq
def beforeEqual (a b : State) : Prop := a.prior = b.prior
def sameFull (a b : State) : Prop := a.prior = b.prior ∧ a.willing = b.willing
def efficaciousWill (s : State) : Prop := s.action = s.willing
def actual : State := ⟨false, true, true⟩
def alt : State := ⟨false, false, false⟩
theorem willDeterminesAct (s : State) (h : efficaciousWill s) (w : s.willing = true) :
    s.action = true := h.trans w
theorem completeSufficiencyPreserved (a b : State) (ha : efficaciousWill a)
    (hb : efficaciousWill b) (h : sameFull a b) : a.action = b.action :=
  ha.trans (h.2.trans hb.symm)
theorem equalAntecedentDoesNotEntailEqualOutcome :
    beforeEqual actual alt ∧ actual.action ≠ alt.action := by
  constructor
  · rfl
  · decide
theorem willCompatibleWithSufficiency :
    efficaciousWill actual ∧ actual.willing = true ∧ actual.action = true := by
  exact ⟨rfl, rfl, rfl⟩
theorem alternativesBeforeWill :
    beforeEqual actual alt ∧ efficaciousWill actual ∧ efficaciousWill alt ∧
      actual.willing ≠ alt.willing ∧ actual.action ≠ alt.action := by
  exact ⟨rfl, rfl, rfl, by decide, by decide⟩
-- The actual outcome's identity does not make it logically necessary in
-- the space of states preserving no full sufficient condition.
theorem priorContingency :
    ∃ s : State, beforeEqual actual s ∧ s.action = false := ⟨alt, rfl, rfl⟩
#print axioms willDeterminesAct
#print axioms completeSufficiencyPreserved
#print axioms equalAntecedentDoesNotEntailEqualOutcome
#print axioms willCompatibleWithSufficiency
#print axioms alternativesBeforeWill
#print axioms priorContingency
end E7
