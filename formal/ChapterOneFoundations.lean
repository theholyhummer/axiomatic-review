namespace WaslFasl.ChapterOneFoundations

inductive Polarity where
  | affirmation
  | negation

structure Judgment (Subject Content Respect : Type) where
  subject : Subject
  content : Content
  respect : Respect
  polarity : Polarity

-- Definition 8. The disjunction concerns the form of a completed judgment.
theorem report_has_either_form {Subject Content Respect : Type}
    (judgment : Judgment Subject Content Respect) :
    judgment.polarity = .affirmation ∨ judgment.polarity = .negation := by
  cases judgment.polarity with
  | affirmation => exact Or.inl rfl
  | negation => exact Or.inr rfl

-- Definition 13. Identity of the taking preserves the coordinates it holds fixed.
theorem same_taking_preserves_respect {Subject Content Respect : Type}
    {first second : Judgment Subject Content Respect} (same : first = second) :
    first.subject = second.subject ∧ first.respect = second.respect := by
  cases same
  exact ⟨rfl, rfl⟩

def Requires (dependent condition : Prop) : Prop := dependent → condition

-- Definition 12. Removal is tested with both propositions in their fixed respect.
theorem withdrawal_test {dependent condition : Prop}
    (requires : Requires dependent condition) : ¬ condition → ¬ dependent :=
  fun removed preserved => removed (requires preserved)

-- The reverse direction of the withdrawal test is constructive when
-- the positive condition already has a proof in each actual case.
theorem withdrawal_and_given_condition {dependent condition : Prop}
    (given : dependent → condition) : Requires dependent condition ∧ (¬ condition → ¬ dependent) :=
  ⟨given, withdrawal_test given⟩

-- Proposition −2. The two links concern the same subject in the same judgment.
theorem appearance_required_for_judgment {Occurs SubjectTaken Appears : Prop}
    (takesSubject : Occurs → SubjectTaken)
    (presenceOfTakenSubject : SubjectTaken → Appears) :
    Requires Occurs Appears ∧ (¬ Appears → ¬ Occurs) :=
  withdrawal_and_given_condition (fun occurs => presenceOfTakenSubject (takesSubject occurs))

-- Proposition −1. Predicate means the matter affirmed or negated, including
-- in a negative judgment. It is not an assumption of an external property.
theorem judgment_requires_subject_and_predicate {Occurs SubjectTaken MatterReported : Prop}
    (subjectOfJudgment : Occurs → SubjectTaken)
    (matterOfJudgment : Occurs → MatterReported) :
    Requires Occurs (SubjectTaken ∧ MatterReported) ∧
      (¬ SubjectTaken → ¬ Occurs) ∧ (¬ MatterReported → ¬ Occurs) :=
  ⟨fun occurs => ⟨subjectOfJudgment occurs, matterOfJudgment occurs⟩,
    withdrawal_test subjectOfJudgment, withdrawal_test matterOfJudgment⟩

-- Mere readiness for a judgment does not assert that a judgment is made.
theorem readiness_does_not_entail_report :
    ¬ (∀ ready reported : Prop, ready → reported) :=
  fun alleged => alleged True False True.intro

-- A pair may bear the constitutive relation in the same temporal state.
theorem dependence_allows_simultaneity :
    ∃ (condition dependent : Nat → Prop) (time : Nat),
      (∀ t, Requires (dependent t) (condition t)) ∧ condition time ∧ dependent time :=
  ⟨fun t => t = 0, fun t => t = 0, 0, fun _ present => present, rfl, rfl⟩

#print axioms report_has_either_form
#print axioms same_taking_preserves_respect
#print axioms withdrawal_test
#print axioms withdrawal_and_given_condition
#print axioms appearance_required_for_judgment
#print axioms judgment_requires_subject_and_predicate
#print axioms readiness_does_not_entail_report
#print axioms dependence_allows_simultaneity

end WaslFasl.ChapterOneFoundations
