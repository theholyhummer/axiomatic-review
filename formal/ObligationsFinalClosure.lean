import BookProofs

set_option warningAsError true

namespace WaslFasl.ObligationsFinalClosure

/-- Obligation 1: numerical identity is excluded only after the asserted
objective identity-ground has been removed. The theorem does not smuggle the
grounding bridge into the definition of identity. -/
theorem resurrection_identity_requires_surviving_ground
    {Ground Same : Prop}
    (identityNeedsGround : Same → Ground)
    (totalAnnihilation : ¬ Ground) : ¬ Same := by
  intro same
  exact totalAnnihilation (identityNeedsGround same)

/-- Obligation 2: fixing a complete sufficient determinant fixes its effect.
The controversial work is therefore the completeness/fixity premise, not the
modus ponens that follows from it. -/
theorem fixed_complete_determinant_fixes_effect
    {Complete Effect : Prop}
    (complete : Complete)
    (sufficient : Complete → Effect) : Effect :=
  sufficient complete

theorem obligation_two_exhaustive_completion_branch (Complete : Prop) [Decidable Complete] :
    Complete ∨ ¬ Complete := by
  exact if h : Complete then Or.inl h else Or.inr h

/-- Obligation 3: uniqueness of the absolute excludes absoluteness of a
distinct existent. Calling that deficit "evil" needs a further bridge. -/
theorem distinct_from_unique_absolute_is_nonabsolute
    {A : Type} (absolute : A → Prop) (u x : A)
    (unique : ∀ y, absolute y → y = u)
    (distinct : x ≠ u) : ¬ absolute x := by
  intro hx
  exact distinct (unique x hx)

theorem nonabsolute_to_evil_requires_bridge
    {A : Type} (absolute evil : A → Prop) (x : A)
    (nonabsolute : ¬ absolute x)
    (bridge : ¬ absolute x → evil x) : evil x :=
  bridge nonabsolute

/-- Obligation 4: a selected limited rank carries its own limit-consequence.
This does not identify a privation with a positive entity or prove that a
higher rank was available. -/
theorem selected_limited_rank_carries_deficit
    {R : Type} (selected limited deficit : R → Prop) (r : R)
    (chosen : selected r)
    (isLimited : limited r)
    (limitBridge : ∀ x, limited x → deficit x) :
    selected r ∧ deficit r :=
  ⟨chosen, limitBridge r isLimited⟩

/-- Obligation 5: real distinction yields dependence only when the distinct
item is constitutive of, or a condition for, the relevant completion. -/
theorem distinct_constitutive_attribute_yields_dependence
    {A : Type} (constitutive : A → A → Prop) (dependent : A → Prop)
    (x a : A) (different : a ≠ x)
    (isConstitutive : constitutive a x)
    (bridge : ∀ y z, y ≠ z → constitutive y z → dependent z) :
    dependent x :=
  bridge a x different isConstitutive

/-- Obligation 6: strict local predecessor structure does not by itself give a
first member. This is the exact gap in middle-and-edge regress arguments. -/
def RegressPrior (a b : Nat) : Prop := b < a

theorem regress_prior_transitive :
    ∀ {a b c : Nat}, RegressPrior a b → RegressPrior b c → RegressPrior a c := by
  intro a b c hab hbc
  exact Nat.lt_trans hbc hab

theorem every_regress_node_has_prior (b : Nat) :
    ∃ a, RegressPrior a b :=
  ⟨b + 1, Nat.lt_succ_self b⟩

theorem regress_has_no_root :
    ¬ ∃ r : Nat, ∀ a : Nat, ¬ RegressPrior a r := by
  rintro ⟨r, root⟩
  exact root (r + 1) (Nat.lt_succ_self r)

/-- Obligation 7: once one and the same complete determinant is fixed, two
alleged alternative outcomes cannot differ. This proves no stronger thesis
about every possible meaning of will. -/
theorem same_complete_determinant_same_outcome
    {Cause Outcome : Type} (effect : Cause → Outcome)
    (c : Cause) (x y : Outcome)
    (hx : x = effect c) (hy : y = effect c) : x = y := by
  calc
    x = effect c := hx
    _ = y := hy.symm

/-- Obligation 8: detailed distinct contents conflict with a simplicity thesis
only when that thesis collapses every content distinction. -/
theorem detailed_knowledge_conflicts_with_content_collapse
    {Content : Type} (a b : Content)
    (different : a ≠ b)
    (collapse : ∀ x y : Content, x = y) : False :=
  different (collapse a b)

theorem distinct_contents_are_logically_consistent :
    ∃ a b : Bool, a ≠ b := by
  exact ⟨false, true, by decide⟩

/-- Obligation 9: self-sufficiency excludes a genuinely distinct constitutive
condition. It does not exclude every real nonconstitutive predicate. -/
theorem self_sufficiency_excludes_distinct_constitutive_condition
    {A : Type} (condition : A → A → Prop) (x a : A)
    (selfSufficient : ∀ y, condition y x → y = x)
    (different : a ≠ x)
    (ha : condition a x) : False :=
  different (selfSufficient a ha)

/-- Obligation 10: one model of the full stated evidential package with the
target false is enough to refute deductive entailment by that package. -/
theorem countermodel_refutes_prophecy_entailment
    {Package Prophecy : Prop}
    (packageHolds : Package)
    (prophecyFails : ¬ Prophecy) :
    ¬ (Package → Prophecy) := by
  intro entails
  exact prophecyFails (entails packageHolds)

/-- Obligation 11: syntactic occurrence of W is not the criterion. What is
blocked is a productive bridge refuted by a base-preserving countermodel. -/
theorem w_shaped_tautology (W : Prop) : W → W :=
  fun h => h

theorem productive_bridge_not_entailed_by_base
    {Base Bridge Goal : Prop}
    (baseHolds : Base)
    (goalFails : ¬ Goal)
    (productive : Base → Bridge → Goal) :
    ¬ (Base → Bridge) := by
  intro baseEntailsBridge
  exact goalFails (productive baseHolds (baseEntailsBridge baseHolds))

/-- Obligation 12: every proposed miracle criterion needs either a constitutive
or a separate inferential bridge; a witness satisfying the criterion while the
miracle predicate fails refutes entailment from that criterion alone. -/
theorem criterion_countermodel_refutes_miracle_entailment
    {Criterion Miracle : Prop}
    (criterionHolds : Criterion)
    (miracleFails : ¬ Miracle) :
    ¬ (Criterion → Miracle) := by
  intro entails
  exact miracleFails (entails criterionHolds)

theorem miracle_internal_external_division (Internal : Prop) [decision : Decidable Internal] :
    Internal ∨ ¬ Internal := by
  cases decision with
  | isTrue h => exact Or.inl h
  | isFalse h => exact Or.inr h

/-- Obligation 13: multiplicity/independence of reports does not alone entail
truth whenever there is a model preserving those report-conditions and
falsifying the reported content. A truth-guaranteeing bridge changes the
premise set and must itself be warranted. -/
theorem testimony_countermodel_refutes_truth_entailment
    {Reports Truth : Prop}
    (reportsHold : Reports)
    (truthFails : ¬ Truth) :
    ¬ (Reports → Truth) := by
  intro entails
  exact truthFails (entails reportsHold)

theorem warranted_truth_bridge_closes_testimony
    {Reports Truth : Prop}
    (reportsHold : Reports)
    (bridge : Reports → Truth) : Truth :=
  bridge reportsHold

end WaslFasl.ObligationsFinalClosure
