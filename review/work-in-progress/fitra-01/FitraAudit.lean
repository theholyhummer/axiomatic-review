/- FITRA-01: local formal audits of exact countermodels and distinctions.
   These are not proofs of the reliability of Lean from outside its own rules. -/
namespace FitraAudit

-- In the test of partial inclination, both conditions contribute; the disposition
-- is preserved while the outcome changes, and removing it with the auxiliary
-- condition fixed removes its outcome.
def occurs (f c : Bool) : Bool := f && c

theorem partialInclinationCountermodel :
  occurs true true = true ∧
  occurs true false = false ∧
  occurs false true = false := by decide

theorem lackOfSufficiencyDoesNotEraseContribution :
  (∃ c, occurs true c = false) ∧
  (∃ c, occurs true c = true) ∧
  (∃ c, occurs true c ≠ occurs false c) := by
  exact ⟨⟨false, rfl⟩, ⟨true, rfl⟩, ⟨true, by decide⟩⟩

-- The completeness of the cause for the act of belief fixes the act, not a
-- distinct truth condition. Two formal evaluations share all causal inputs.
structure Evaluation where
  f : Bool
  c : Bool
  contentTrue : Bool

def belief (e : Evaluation) : Bool := occurs e.f e.c
def knowledge (e : Evaluation) : Bool := belief e && e.contentTrue

def sameCause (e₁ e₂ : Evaluation) : Prop := e₁.f = e₂.f ∧ e₁.c = e₂.c

theorem causalAgreementPreservesBelief (e₁ e₂ : Evaluation)
    (h : sameCause e₁ e₂) : belief e₁ = belief e₂ := by
  show occurs e₁.f e₁.c = occurs e₂.f e₂.c
  rw [h.1, h.2]

theorem completeBeliefCauseDoesNotFixTruth :
  ∃ a b : Evaluation, sameCause a b ∧
    belief a = true ∧ belief b = true ∧
    a.contentTrue = true ∧ b.contentTrue = false ∧
    knowledge a = true ∧ knowledge b = false := by
  exact ⟨⟨true,true,true⟩,⟨true,true,false⟩,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem knowledgeRequiresTruth (e : Evaluation)
    (h : knowledge e = true) : e.contentTrue = true := by
  cases e with
  | mk f c t =>
    cases t with
    | false =>
      cases f <;> cases c <;> cases h
    | true => rfl

theorem truthPreservingBridge {F T : Prop} (bridge : F → T) (f : F) : T :=
  bridge f

-- An independent truth-preserving bridge is not supplied by the existence of
-- a cause of belief. "Sound" defined using truth just includes what is claimed.
def soundByTruth (e : Evaluation) : Prop := belief e = true ∧ e.contentTrue = true

theorem contentLoadedSoundness (e : Evaluation) (s : soundByTruth e) :
    e.contentTrue = true := s.2

-- A concept may be present at the earlier stage, and affirmation be produced
-- later by a sign. The model does not deny actuality of the referent itself.
structure SignProcess where
  conceived : Bool
  affirmsBefore : Bool
  validSignRecognized : Bool
  affirmsAfter : Bool

def coherentProcess (x : SignProcess) : Prop :=
  (x.validSignRecognized = true → x.conceived = true) ∧
  (x.validSignRecognized = true → x.affirmsAfter = true)

theorem priorConceptionNotPriorAffirmation :
    ∃ x : SignProcess, coherentProcess x ∧
      x.conceived = true ∧ x.validSignRecognized = true ∧
      x.affirmsBefore = false ∧ x.affirmsAfter = true := by
  exact ⟨⟨true,false,true,true⟩,⟨fun _ => rfl,fun _ => rfl⟩,rfl,rfl,rfl,rfl⟩

-- Relativity of acquisition does not amount to relativity of a fixed content.
structure Access where
  byMiddle : Bool
  fixedContentTrue : Bool

theorem differentRoutesSameContent :
    ∃ a b : Access, a.byMiddle ≠ b.byMiddle ∧
      a.fixedContentTrue = b.fixedContentTrue := by
  exact ⟨⟨false,true⟩,⟨true,true⟩,by decide,rfl⟩

-- The competing claims are about the same proposition and exact direction.
theorem opposingDecisiveTruthClaims {P : Prop} (p : P) (r : P → False) : False :=
  r p

-- A bridge which explicitly assumes P does not supply a proof from F alone.
-- This is a dependency check, not an allegation that every externalist
-- knowledge claim is a circular first-person inference.
theorem truthPremiseCannotBeOmitted {F P : Prop}
    (h : F ∧ P) : P := h.2

end FitraAudit

#print axioms FitraAudit.partialInclinationCountermodel
#print axioms FitraAudit.lackOfSufficiencyDoesNotEraseContribution
#print axioms FitraAudit.causalAgreementPreservesBelief
#print axioms FitraAudit.completeBeliefCauseDoesNotFixTruth
#print axioms FitraAudit.knowledgeRequiresTruth
#print axioms FitraAudit.truthPreservingBridge
#print axioms FitraAudit.contentLoadedSoundness
#print axioms FitraAudit.priorConceptionNotPriorAffirmation
#print axioms FitraAudit.differentRoutesSameContent
#print axioms FitraAudit.opposingDecisiveTruthClaims
#print axioms FitraAudit.truthPremiseCannotBeOmitted
