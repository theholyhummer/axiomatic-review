import Lean
namespace W15W16RankAudit
theorem fourCases (H A : Prop) [Decidable H] [Decidable A] :
    (H ∧ A) ∨ (H ∧ ¬ A) ∨ (¬ H ∧ A) ∨ (¬ H ∧ ¬ A) := by
  by_cases h : H
  · by_cases a : A
    · exact Or.inl ⟨h,a⟩
    · exact Or.inr (Or.inl ⟨h,a⟩)
  · by_cases a : A
    · exact Or.inr (Or.inr (Or.inl ⟨h,a⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,a⟩))

theorem separateConditions {P A M : Prop}
    (predicationRequiresSubject : P → M)
    (motionUnderstandingRequiresItsTopic : A → M) :
    (P → M) ∧ (A → M) := ⟨predicationRequiresSubject,motionUnderstandingRequiresItsTopic⟩

theorem noUniversalTopicFromSpecializedAntecedents :
    ¬ (∀ P A M : Prop, (P → M) → (A → M) → M) := by
  intro h
  have c := h False False False (fun hp => hp) (fun ha => ha)
  exact c

theorem rankJudgmentAfterAppearance
    {P App J : Type} (Earlier : App → J → Prop)
    (MinimumAppearance : P → App → Prop)
    (JudgedPossibility : P → J → Prop)
    (Q0 : ∀ p j, JudgedPossibility p j →
      ∃ a, MinimumAppearance p a ∧ Earlier a j)
    (p : P) (j : J) (judged : JudgedPossibility p j) :
    ∃ a, MinimumAppearance p a ∧ Earlier a j :=
  Q0 p j judged

theorem noReciprocalPriority {App J : Type}
    (Earlier : App → J → Prop) (Reverse : J → App → Prop)
    (Asymmetry : ∀ a j, Earlier a j → ¬ Reverse j a)
    (a : App) (j : J) (appearancePrior : Earlier a j) :
    ¬ Reverse j a := Asymmetry a j appearancePrior

theorem possibleReportNeedNotBeActual : ∃ (MinimumAppearance PossibilityJudged ReportOccurs : Prop),
    MinimumAppearance ∧ PossibilityJudged ∧ ¬ ReportOccurs := by
  exact ⟨True,True,False,True.intro,True.intro,fun h => h⟩

end W15W16RankAudit
#print axioms W15W16RankAudit.fourCases
#print axioms W15W16RankAudit.separateConditions
#print axioms W15W16RankAudit.noUniversalTopicFromSpecializedAntecedents
#print axioms W15W16RankAudit.rankJudgmentAfterAppearance
#print axioms W15W16RankAudit.noReciprocalPriority
#print axioms W15W16RankAudit.possibleReportNeedNotBeActual
