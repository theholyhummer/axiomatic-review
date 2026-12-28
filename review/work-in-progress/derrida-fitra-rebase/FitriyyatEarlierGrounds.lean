import Init
set_option autoImplicit false
namespace FitriyyatEarlierGrounds
-- Only exact witness substitution and local entailment; not an ontology of appearance.
structure Report where
  uttered : Bool
  affirmsPhrase : Bool
def q : Bool := true
def r1 : Report := ⟨true,true⟩
def r2 : Report := ⟨true,false⟩
def correct (r : Report) : Prop := r.affirmsPhrase=q
theorem occurrenceSame : r1.uttered=r2.uttered := rfl
theorem oppositeReports : correct r1 ∧ ¬ correct r2 := by
 constructor
 · rfl
 · intro h
   change false = true at h
   cases h
theorem noTruthFromOccurrence : ¬ (∀ r : Report, r.uttered=true → correct r) := by
 intro h
 exact oppositeReports.2 (h r2 rfl)
structure Assessment where
 appearance : Bool
 externalPredication : Bool
def v1 : Assessment := ⟨true,true⟩
def v2 : Assessment := ⟨true,false⟩
theorem appearanceSameExternalDifferent : v1.appearance=v2.appearance ∧ v1.externalPredication≠v2.externalPredication := by decide
theorem noExternalEntailmentFromAppearance : ¬ (∀ v : Assessment, v.appearance=true → v.externalPredication=true) := by
 intro h; have bad := h v2 rfl; cases bad
#print axioms occurrenceSame
#print axioms oppositeReports
#print axioms noTruthFromOccurrence
#print axioms appearanceSameExternalDifferent
#print axioms noExternalEntailmentFromAppearance
end FitriyyatEarlierGrounds
