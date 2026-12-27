namespace W34PerceptionAudit
structure Act where
  currentPresentation : Bool
  referenceExistsNow : Bool
  pastReference : Bool
  directReference : Bool
def occurs (a : Act) : Prop := a.currentPresentation = true
def directPastAsSuch (a : Act) : Prop :=
  a.pastReference = true ∧ a.directReference = true ∧ a.referenceExistsNow = false
-- Direct referential identity requires actual presence of that very referent.
def directLaw (a : Act) : Prop :=
  a.directReference = true → a.referenceExistsNow = true
theorem notPastDirect (a : Act) (h : directLaw a) : ¬ directPastAsSuch a := by
  intro hp
  exact Bool.noConfusion ((h hp.2.1).symm.trans hp.2.2)
theorem memoryPossible :
  ∃ a : Act, occurs a ∧ directLaw a ∧ a.pastReference = true ∧ a.referenceExistsNow = false := by
  refine ⟨⟨true,false,true,false⟩,rfl,?_,rfl,rfl⟩
  intro h
  nomatch h
-- The author's own clarification 31165E2F: encompassing makes actual attainment
-- material of a mental limit. Q19/16 excludes this same actual attainment as
-- material of the essence/limit, while allowing a true predication of actuality.
structure LimitData where
  actualAsMaterial : Bool
  determinedConcept : Bool
  trueReportOfActuality : Bool
def authorEncompassing (d : LimitData) : Prop := d.actualAsMaterial = true
def premiseQ19 (d : LimitData) : Prop := d.actualAsMaterial = false
theorem noAuthorEncompassing {d : LimitData} (h : premiseQ19 d) :
  ¬ authorEncompassing d := by
  intro hi
  exact Bool.noConfusion (h.symm.trans hi)
theorem truthWithoutActualAsMaterial :
  ∃ d : LimitData, premiseQ19 d ∧ d.determinedConcept = true ∧ d.trueReportOfActuality = true :=
  ⟨⟨false,true,true⟩,rfl,rfl,rfl⟩
-- A fully informative report over a specified finite field is not the same
-- proposition as actual occurrence being a material constituent of a limit.
def fullReport (r f : Bool × Bool) : Prop := r.1 = f.1 ∧ r.2 = f.2
theorem completeTruthAndNoConstituent :
  ∃ d : LimitData, ∃ r f : Bool × Bool,
    fullReport r f ∧ premiseQ19 d ∧ ¬ authorEncompassing d := by
  exact ⟨⟨false,true,true⟩,⟨true,false⟩,⟨true,false⟩,⟨rfl,rfl⟩,rfl,by intro h; nomatch h⟩
#print axioms notPastDirect
#print axioms memoryPossible
#print axioms noAuthorEncompassing
#print axioms truthWithoutActualAsMaterial
#print axioms completeTruthAndNoConstituent
end W34PerceptionAudit
