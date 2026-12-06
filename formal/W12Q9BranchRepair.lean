import BookProofs

namespace WaslFasl.W12Q9BranchRepair

inductive ModalRank where
  | essence
  | appearance
  | judgmentalSecondIntention
  | external
  | untyped
  deriving DecidableEq

theorem modal_rank_exhaustive (r : ModalRank) :
    r = .essence ∨ r = .appearance ∨ r = .judgmentalSecondIntention ∨
      r = .external ∨ r = .untyped := by
  cases r with
  | essence => exact Or.inl rfl
  | appearance => exact Or.inr (Or.inl rfl)
  | judgmentalSecondIntention => exact Or.inr (Or.inr (Or.inl rfl))
  | external => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | untyped => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem q9_second_intention_is_not_essence_rank :
    ModalRank.judgmentalSecondIntention ≠ ModalRank.essence := by
  intro h
  cases h

theorem q9_second_intention_is_not_external_rank :
    ModalRank.judgmentalSecondIntention ≠ ModalRank.external := by
  intro h
  cases h

theorem q9_possibility_survives_without_intrinsic_essence_possibility :
    (∃ (holds : Bool → Prop),
      holds true ∧ (¬ ∀ state, holds state) ∧ (¬ ∀ state, ¬ holds state)) ∧
    ModalRank.judgmentalSecondIntention ≠ ModalRank.essence := by
  refine ⟨?_, q9_second_intention_is_not_essence_rank⟩
  refine ⟨fun state => state = true, rfl, ?_, ?_⟩
  · intro all
    exact Bool.noConfusion (all false)
  · intro none
    exact none true rfl

#print axioms modal_rank_exhaustive
#print axioms q9_second_intention_is_not_essence_rank
#print axioms q9_second_intention_is_not_external_rank
#print axioms q9_possibility_survives_without_intrinsic_essence_possibility

end WaslFasl.W12Q9BranchRepair
