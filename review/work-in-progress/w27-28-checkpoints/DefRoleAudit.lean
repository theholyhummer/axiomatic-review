namespace DefRoleAudit
structure ActualSubject where
  tag : Nat
  deriving DecidableEq
def possibleIndication (c : Nat) (s : ActualSubject) : Prop := c = 0 ∧ s.tag < 2
theorem oneMeaningTwoWitnesses :
    ∃ x y : ActualSubject, x ≠ y ∧ possibleIndication 0 x ∧ possibleIndication 0 y := by
  refine ⟨⟨0⟩,⟨1⟩,by decide,?_,?_⟩
  · exact ⟨rfl, by decide⟩
  · exact ⟨rfl, by decide⟩
-- Shared meaning does not entail identity between individual witnesses.
theorem cannotIdentifyBoth {X : Type} {c x y : X} (h : x ≠ y) (hx : c = x) : c ≠ y := by
  intro hy
  exact h (hx.symm.trans hy)
-- But source x ≠ y alone one cannot infer c ≠ x.
theorem identityWithOnePossible : ∃ c x y : Nat, x ≠ y ∧ c = x := by
  exact ⟨0, 0, 1, by decide, rfl⟩
structure Readiness where
  target : Nat
  available : Bool
  alreadyActual : Bool
def readinessFor (r : Readiness) (f : Nat) : Prop :=
  r.target = f ∧ r.available = true ∧ r.alreadyActual = false
theorem hasSameTarget {r : Readiness} {f g : Nat}
  (hf : readinessFor r f) (hg : readinessFor r g) : f = g :=
  hf.1.symm.trans hg.1
theorem actualNotPending {r : Readiness} {f : Nat} (h : r.alreadyActual = true) :
  ¬ readinessFor r f := by
  intro hf
  exact Bool.noConfusion (h.symm.trans hf.2.2)
-- Conditionhood permits nonoccurrence despite satisfaction.
def necessary (S F : Bool) : Prop := F = true → S = true
theorem missingConditionNoEffect {S F : Bool} (h : necessary S F) (hs : S = false) :
  F = false := by
  cases F with
  | false => rfl
  | true =>
    have hh : S = true := h rfl
    exact False.elim (Bool.noConfusion (hs.symm.trans hh))
theorem satisfiedConditionWithoutEffect :
    ∃ S F : Bool, necessary S F ∧ S = true ∧ F = false := by
  refine ⟨true,false,?_,rfl,rfl⟩
  intro _
  rfl
-- A qualified actual act is required for the title. Substrate existence independent of title.
def actorTitle (actual attrib : Bool) : Prop := actual = true ∧ attrib = true
def causalIssue (actual attrib source : Bool) : Prop :=
  actorTitle actual attrib ∧ source = true
theorem actorTitleAbsentWithoutAct {actual attrib : Bool} (ha : actual = false) :
  ¬ actorTitle actual attrib := by
  intro h
  exact Bool.noConfusion (ha.symm.trans h.1)
theorem causalIssueImpliesAttribution {actual attrib source : Bool} (h : causalIssue actual attrib source) :
  actual = true ∧ attrib = true := h.1
theorem attributionAloneNotCausal :
  ∃ actual attrib source, actorTitle actual attrib ∧ ¬ causalIssue actual attrib source := by
  refine ⟨true,true,false,⟨rfl,rfl⟩,?_⟩
  intro h
  nomatch h.2
#print axioms oneMeaningTwoWitnesses
#print axioms cannotIdentifyBoth
#print axioms identityWithOnePossible
#print axioms hasSameTarget
#print axioms actualNotPending
#print axioms missingConditionNoEffect
#print axioms satisfiedConditionWithoutEffect
#print axioms actorTitleAbsentWithoutAct
#print axioms causalIssueImpliesAttribution
#print axioms attributionAloneNotCausal
end DefRoleAudit
