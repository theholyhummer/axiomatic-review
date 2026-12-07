import BookProofs
import ConnectionsEightAndTwentyOneClosure
import ConnectionsEightFiveToTwelveClosure

namespace WaslFasl.W85FullPremiseRepair

abbrev Kind := WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.DistinctionKind

def GroundedDifference {Matter : Type} (a b : Matter) : Prop :=
  ∃ predicate : Matter → Prop, predicate a ∧ ¬ predicate b

theorem real_difference_has_a_ground {Matter : Type} {a b : Matter}
    (different : a ≠ b) : GroundedDifference a b := by
  refine ⟨fun x => x = a, rfl, ?_⟩
  intro ba
  exact different ba.symm

def Node (Matter Divider : Type) := Sum Matter Divider

def DependentFirstDivider {Matter Divider : Type}
    (prior : Node Matter Divider → Node Matter Divider → Prop)
    (matter : Matter) (divider : Divider) : Prop :=
  prior (.inl matter) (.inr divider) ∧
    prior (.inr divider) (.inl matter)

def IntrinsicLimit {Form : Type}
    (m : WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form) : Prop :=
  WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.IntrinsicBlockingLimit m

def DistinctionEvidence {Matter Divider Form : Type}
    (role : Matter →
      WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form)
    (prior : Node Matter Divider → Node Matter Divider → Prop)
    (a b : Matter) : Kind → Prop
  | .intrinsic => IntrinsicLimit (role a) ∨ IntrinsicLimit (role b)
  | .accidental =>
      ∃ d, DependentFirstDivider prior a d ∨ DependentFirstDivider prior b d
  | .formal =>
      ∃ d, DependentFirstDivider prior a d ∨ DependentFirstDivider prior b d
  | .quantitative =>
      ∃ d, DependentFirstDivider prior a d ∨ DependentFirstDivider prior b d
  | .positional =>
      ∃ d, DependentFirstDivider prior a d ∨ DependentFirstDivider prior b d
  | .numerical => a ≠ b ∧ ¬ GroundedDifference a b
  | .gradational =>
      IntrinsicLimit (role a) ∨ IntrinsicLimit (role b) ∨
        ∃ d, DependentFirstDivider prior a d ∨ DependentFirstDivider prior b d
  | .relational =>
      ∃ d, DependentFirstDivider prior a d ∨ DependentFirstDivider prior b d
  | .externalCondition =>
      ∃ d, DependentFirstDivider prior a d ∨ DependentFirstDivider prior b d
  | .bareThisness => a ≠ b ∧ ¬ GroundedDifference a b

theorem dependent_first_divider_impossible
    {Matter Divider : Type}
    (prior : Node Matter Divider → Node Matter Divider → Prop)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    {matter : Matter} {divider : Divider}
    (dependent : DependentFirstDivider prior matter divider) : False :=
  WaslFasl.PriorTwo.Q5.strict_dependence_excludes_mutuality
    prior transitive irreflexive (.inl matter) (.inr divider) dependent

theorem intrinsic_limit_impossible
    {Form : Type}
    (m : WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form) :
    ¬ IntrinsicLimit m := by
  intro blocked
  obtain ⟨form, admissible, rejected⟩ := blocked
  exact rejected (m.acceptsEveryAdmissible form admissible)

theorem distinction_evidence_impossible
    {Matter Divider Form : Type}
    (role : Matter →
      WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form)
    (prior : Node Matter Divider → Node Matter Divider → Prop)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    (a b : Matter) (kind : Kind) :
    ¬ DistinctionEvidence role prior a b kind := by
  intro evidence
  cases kind with
  | intrinsic =>
      cases evidence with
      | inl ha => exact intrinsic_limit_impossible (role a) ha
      | inr hb => exact intrinsic_limit_impossible (role b) hb
  | accidental =>
      obtain ⟨d, h⟩ := evidence
      exact h.elim
        (dependent_first_divider_impossible prior transitive irreflexive)
        (dependent_first_divider_impossible prior transitive irreflexive)
  | formal =>
      obtain ⟨d, h⟩ := evidence
      exact h.elim
        (dependent_first_divider_impossible prior transitive irreflexive)
        (dependent_first_divider_impossible prior transitive irreflexive)
  | quantitative =>
      obtain ⟨d, h⟩ := evidence
      exact h.elim
        (dependent_first_divider_impossible prior transitive irreflexive)
        (dependent_first_divider_impossible prior transitive irreflexive)
  | positional =>
      obtain ⟨d, h⟩ := evidence
      exact h.elim
        (dependent_first_divider_impossible prior transitive irreflexive)
        (dependent_first_divider_impossible prior transitive irreflexive)
  | numerical =>
      exact evidence.2 (real_difference_has_a_ground evidence.1)
  | gradational =>
      rcases evidence with ha | hb | hdep
      · exact intrinsic_limit_impossible (role a) ha
      · exact intrinsic_limit_impossible (role b) hb
      · obtain ⟨d, h⟩ := hdep
        exact h.elim
          (dependent_first_divider_impossible prior transitive irreflexive)
          (dependent_first_divider_impossible prior transitive irreflexive)
  | relational =>
      obtain ⟨d, h⟩ := evidence
      exact h.elim
        (dependent_first_divider_impossible prior transitive irreflexive)
        (dependent_first_divider_impossible prior transitive irreflexive)
  | externalCondition =>
      obtain ⟨d, h⟩ := evidence
      exact h.elim
        (dependent_first_divider_impossible prior transitive irreflexive)
        (dependent_first_divider_impossible prior transitive irreflexive)
  | bareThisness =>
      exact evidence.2 (real_difference_has_a_ground evidence.1)

def UniqueFirst {Matter : Type} (firstMatter : Matter → Prop) : Prop :=
  ∃ m, firstMatter m ∧ ∀ y, firstMatter y → y = m

/-- W8.5 from its full stated premises rather than from existence alone.
M2/M3 appear here only as the explicit exhaustive classification of any two
first-matter candidates.  The ten branch exclusions are derived above instead
of being stored in an opaque `blocked` field. -/
theorem exactly_one_first_matter_from_full_premises
    {Matter Divider Form : Type}
    (firstMatter : Matter → Prop)
    (role : Matter →
      WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form)
    (prior : Node Matter Divider → Node Matter Divider → Prop)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    (existsFirst : ∃ m, firstMatter m)
    (classify :
      ∀ a b, firstMatter a → firstMatter b →
        a = b ∨ ∃ kind, DistinctionEvidence role prior a b kind) :
    UniqueFirst firstMatter := by
  obtain ⟨m, hm⟩ := existsFirst
  refine ⟨m, hm, ?_⟩
  intro y hy
  cases classify y m hy hm with
  | inl same => exact same
  | inr distinction =>
      obtain ⟨kind, evidence⟩ := distinction
      exact False.elim
        (distinction_evidence_impossible role prior transitive irreflexive
          y m kind evidence)

theorem old_existence_countermodel_does_not_meet_full_classification
    {Divider Form : Type}
    (role : Bool →
      WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form)
    (prior : Node Bool Divider → Node Bool Divider → Prop)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a) :
    ¬ (∀ a b, True → True →
      a = b ∨ ∃ kind, DistinctionEvidence role prior a b kind) := by
  intro classify
  have split := classify false true True.intro True.intro
  cases split with
  | inl same => exact Bool.noConfusion same
  | inr distinction =>
      obtain ⟨kind, evidence⟩ := distinction
      exact distinction_evidence_impossible role prior transitive irreflexive
        false true kind evidence

#print axioms real_difference_has_a_ground
#print axioms dependent_first_divider_impossible
#print axioms intrinsic_limit_impossible
#print axioms distinction_evidence_impossible
#print axioms exactly_one_first_matter_from_full_premises
#print axioms old_existence_countermodel_does_not_meet_full_classification

end WaslFasl.W85FullPremiseRepair
