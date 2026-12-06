import BookProofs

namespace WaslFasl.ConnectionsEightFiveToTwelveClosure

namespace W85

inductive DistinctionKind where
  | intrinsic | accidental | formal | quantitative | positional
  | numerical | gradational | relational | externalCondition | bareThisness
  deriving DecidableEq

structure Audit (Matter : Type) where
  firstMatter : Matter → Prop
  distinguishes : DistinctionKind → Matter → Matter → Prop
  existsFirst : ∃ m, firstMatter m
  classify :
    ∀ a b, firstMatter a → firstMatter b →
      a = b ∨ ∃ k, distinguishes k a b
  blocked :
    ∀ k a b, firstMatter a → firstMatter b →
      ¬ distinguishes k a b

def UniqueFirst {Matter : Type} (firstMatter : Matter → Prop) : Prop :=
  ∃ m, firstMatter m ∧ ∀ y, firstMatter y → y = m

theorem exactly_one_first_matter {Matter : Type} (audit : Audit Matter) :
    UniqueFirst audit.firstMatter := by
  obtain ⟨m, hm⟩ := audit.existsFirst
  refine ⟨m, hm, ?_⟩
  intro y hy
  cases audit.classify y m hy hm with
  | inl eq => exact eq
  | inr h =>
      obtain ⟨k, hk⟩ := h
      exact False.elim (audit.blocked k y m hy hm hk)

#print axioms exactly_one_first_matter

end W85

namespace W9

theorem one_numerical_first_matter_persists_through_all_stages
    {Stage Matter : Type}
    (firstMatter : Matter → Prop)
    (stageFirstMatter : Stage → Matter)
    (uniqueFirst : W85.UniqueFirst firstMatter)
    (everyStage : ∀ s, firstMatter (stageFirstMatter s)) :
    ∃ m, firstMatter m ∧ ∀ s, stageFirstMatter s = m := by
  obtain ⟨m, hm, hunique⟩ := uniqueFirst
  refine ⟨m, hm, ?_⟩
  intro s
  exact hunique (stageFirstMatter s) (everyStage s)

#print axioms one_numerical_first_matter_persists_through_all_stages

end W9

namespace W12

inductive Reading where
  | appearancePotency
  | modalSecondIntention
  | intrinsicExistencePotency
  | externalExistencePotency
  | emptyTerm
  deriving DecidableEq

def PotencyReading : Reading → Prop
  | .appearancePotency => True
  | .modalSecondIntention => False
  | .intrinsicExistencePotency => True
  | .externalExistencePotency => True
  | .emptyTerm => False

structure Audit where
  viable : Reading → Prop
  appearanceViable : viable .appearancePotency
  modalJudgmentViable : viable .modalSecondIntention
  intrinsicBlocked : ¬ viable .intrinsicExistencePotency
  externalBlocked : ¬ viable .externalExistencePotency
  emptyBlocked : ¬ viable .emptyTerm

theorem reading_exhaustive (r : Reading) :
    r = .appearancePotency ∨ r = .modalSecondIntention ∨
    r = .intrinsicExistencePotency ∨ r = .externalExistencePotency ∨
    r = .emptyTerm := by
  cases r with
  | appearancePotency => exact Or.inl rfl
  | modalSecondIntention => exact Or.inr (Or.inl rfl)
  | intrinsicExistencePotency => exact Or.inr (Or.inr (Or.inl rfl))
  | externalExistencePotency => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | emptyTerm => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem only_viable_potency_reading_is_appearance
    (audit : Audit) (r : Reading)
    (potency : PotencyReading r) (viable : audit.viable r) :
    r = .appearancePotency := by
  cases r with
  | appearancePotency => rfl
  | modalSecondIntention => exact False.elim potency
  | intrinsicExistencePotency => exact False.elim (audit.intrinsicBlocked viable)
  | externalExistencePotency => exact False.elim (audit.externalBlocked viable)
  | emptyTerm => exact False.elim potency

theorem modal_second_intention_survives_without_being_existential_potency
    (audit : Audit) :
    audit.viable .modalSecondIntention ∧
      ¬ PotencyReading .modalSecondIntention :=
  ⟨audit.modalJudgmentViable, fun h => h⟩

#print axioms reading_exhaustive
#print axioms only_viable_potency_reading_is_appearance
#print axioms modal_second_intention_survives_without_being_existential_potency

end W12

end WaslFasl.ConnectionsEightFiveToTwelveClosure
