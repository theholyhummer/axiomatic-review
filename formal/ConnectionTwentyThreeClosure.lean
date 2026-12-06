import BookProofs

namespace WaslFasl.ConnectionTwentyThreeClosure

inductive FixedRole where
  | inherence
  | appearanceCondition
  | judgmentSubject
  | truthGround
  | concept
  | word
  deriving DecidableEq

structure Audit (Subject : Type) where
  hyle : Subject
  role : Subject → FixedRole
  hyleAppearance : role hyle = .appearanceCondition
  noInherence : ∀ x, role x = .inherence → False
  appearanceUnique : ∀ x, role x = .appearanceCondition → x = hyle

def ExternalFixedRole {Subject : Type} (audit : Audit Subject) (x : Subject) : Prop :=
  audit.role x = .inherence ∨ audit.role x = .appearanceCondition

def UniqueExternalFixedRole {Subject : Type} (audit : Audit Subject) : Prop :=
  ExternalFixedRole audit audit.hyle ∧
    ∀ x, ExternalFixedRole audit x → x = audit.hyle

theorem hyle_is_appearance_condition_not_inherence
    {Subject : Type} (audit : Audit Subject) :
    audit.role audit.hyle = .appearanceCondition :=
  audit.hyleAppearance

theorem every_external_fixed_candidate_is_hyle
    {Subject : Type} (audit : Audit Subject) (x : Subject)
    (hx : ExternalFixedRole audit x) :
    x = audit.hyle := by
  cases hx with
  | inl hInherence =>
      exact False.elim (audit.noInherence x hInherence)
  | inr hAppearance =>
      exact audit.appearanceUnique x hAppearance

theorem unique_external_fixed_role_is_hyle
    {Subject : Type} (audit : Audit Subject) :
    UniqueExternalFixedRole audit := by
  constructor
  · exact Or.inr audit.hyleAppearance
  · intro x hx
    exact every_external_fixed_candidate_is_hyle audit x hx

theorem judgment_truth_concept_and_word_are_outside_external_fixed_role
    {Subject : Type} (audit : Audit Subject) (x : Subject)
    (hx :
      audit.role x = .judgmentSubject ∨
      audit.role x = .truthGround ∨
      audit.role x = .concept ∨
      audit.role x = .word) :
    ¬ ExternalFixedRole audit x := by
  intro hExt
  cases hx with
  | inl hJudgment =>
      cases hExt with
      | inl h => cases hJudgment.symm.trans h
      | inr h => cases hJudgment.symm.trans h
  | inr hRest =>
      cases hRest with
      | inl hTruth =>
          cases hExt with
          | inl h => cases hTruth.symm.trans h
          | inr h => cases hTruth.symm.trans h
      | inr hRest2 =>
          cases hRest2 with
          | inl hConcept =>
              cases hExt with
              | inl h => cases hConcept.symm.trans h
              | inr h => cases hConcept.symm.trans h
          | inr hWord =>
              cases hExt with
              | inl h => cases hWord.symm.trans h
              | inr h => cases hWord.symm.trans h

#print axioms hyle_is_appearance_condition_not_inherence
#print axioms every_external_fixed_candidate_is_hyle
#print axioms unique_external_fixed_role_is_hyle
#print axioms judgment_truth_concept_and_word_are_outside_external_fixed_role

end WaslFasl.ConnectionTwentyThreeClosure
