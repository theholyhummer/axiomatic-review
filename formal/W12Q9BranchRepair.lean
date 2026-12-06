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


structure ClaimSignature where
  subject : Nat
  predicate : Nat
  quantifier : Nat
  domain : Nat
  respect : Nat
  strength : Nat
  deriving DecidableEq

theorem changed_subject_changes_claim
    {a b : ClaimSignature} (h : a.subject ≠ b.subject) : a ≠ b := by
  intro hab
  exact h (congrArg ClaimSignature.subject hab)

theorem changed_predicate_changes_claim
    {a b : ClaimSignature} (h : a.predicate ≠ b.predicate) : a ≠ b := by
  intro hab
  exact h (congrArg ClaimSignature.predicate hab)

theorem changed_quantifier_changes_claim
    {a b : ClaimSignature} (h : a.quantifier ≠ b.quantifier) : a ≠ b := by
  intro hab
  exact h (congrArg ClaimSignature.quantifier hab)

theorem changed_domain_changes_claim
    {a b : ClaimSignature} (h : a.domain ≠ b.domain) : a ≠ b := by
  intro hab
  exact h (congrArg ClaimSignature.domain hab)

theorem changed_respect_changes_claim
    {a b : ClaimSignature} (h : a.respect ≠ b.respect) : a ≠ b := by
  intro hab
  exact h (congrArg ClaimSignature.respect hab)

theorem changed_strength_changes_claim
    {a b : ClaimSignature} (h : a.strength ≠ b.strength) : a ≠ b := by
  intro hab
  exact h (congrArg ClaimSignature.strength hab)

theorem local_disambiguation_preserves_claim
    {a b : ClaimSignature}
    (hs : a.subject = b.subject)
    (hp : a.predicate = b.predicate)
    (hq : a.quantifier = b.quantifier)
    (hd : a.domain = b.domain)
    (hr : a.respect = b.respect)
    (ht : a.strength = b.strength) :
    a = b := by
  cases a with
  | mk aSubject aPredicate aQuantifier aDomain aRespect aStrength =>
    cases b with
    | mk bSubject bPredicate bQuantifier bDomain bRespect bStrength =>
      cases hs
      cases hp
      cases hq
      cases hd
      cases hr
      cases ht
      rfl

#print axioms changed_subject_changes_claim
#print axioms changed_predicate_changes_claim
#print axioms changed_quantifier_changes_claim
#print axioms changed_domain_changes_claim
#print axioms changed_respect_changes_claim
#print axioms changed_strength_changes_claim
#print axioms local_disambiguation_preserves_claim

end WaslFasl.W12Q9BranchRepair
