namespace Fitriyyat
-- A path is one specified grant, not the proposition in abstraction.
structure Path where
  usesPrior : Bool
  middlePresent : Bool
  assent : Bool
def immediate (d : Path) : Prop := d.usesPrior = false
def mediated (d : Path) : Prop := d.usesPrior = true
def fitriDescription (d : Path) : Prop := d.middlePresent = true ∧ d.assent = true
theorem exhaustive (d : Path) : immediate d ∨ mediated d := by
  cases d with
  | mk use present assent =>
    cases use with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
theorem exclusiveSamePath (d : Path) : ¬ (immediate d ∧ mediated d) := by
  intro h
  exact Bool.noConfusion (h.1.symm.trans h.2)
theorem noThird (d : Path) : ¬ (¬ immediate d ∧ ¬ mediated d) := by
  intro h
  cases exhaustive d with
  | inl hi => exact h.1 hi
  | inr hm => exact h.2 hm
theorem fitriMediatedWhenMiddleGrants (d : Path)
  (h : d.usesPrior = true) (_ : fitriDescription d) :
  mediated d ∧ ¬ immediate d := by
  exact ⟨h, fun hi => exclusiveSamePath d ⟨hi,h⟩⟩
theorem sameAvailabilityDifferentMakers :
  ∃ d e : Path, fitriDescription d ∧ fitriDescription e ∧ immediate d ∧ mediated e :=
  ⟨⟨false,true,true⟩, ⟨true,true,true⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
theorem simultaneousAssentDoesNotEstablishMediation :
  ∃ d : Path, fitriDescription d ∧ ¬ mediated d := by
  refine ⟨⟨false,true,true⟩,⟨rfl,rfl⟩,?_⟩
  intro h; nomatch h
-- Separate paths may grant the same conclusion; issue is same path.
def sameConclusion (_ : Path) : Nat := 0
theorem separatePathsSameConclusion :
  ∃ d e : Path, sameConclusion d = sameConclusion e ∧ immediate d ∧ mediated e :=
  ⟨⟨false,true,true⟩,⟨true,true,true⟩,rfl,rfl,rfl⟩
-- Prior grant is a required material for the specified worked path,
-- not the only possible justification for the conclusion.
def sourceGrant (prior remainder : Bool) : Prop := prior = true ∧ remainder = true
theorem loseThisGrant {prior remainder : Bool} (h : prior = false) :
  ¬ sourceGrant prior remainder := by
  intro p
  exact Bool.noConfusion (h.symm.trans p.1)
#print axioms exhaustive
#print axioms exclusiveSamePath
#print axioms noThird
#print axioms fitriMediatedWhenMiddleGrants
#print axioms sameAvailabilityDifferentMakers
#print axioms simultaneousAssentDoesNotEstablishMediation
#print axioms separatePathsSameConclusion
#print axioms loseThisGrant
end Fitriyyat
