import BookProofs
import Q5CompleteGroundRepair

namespace WaslFasl.Q74TotalAwarenessBridge

/-- A minimal path language for one and the same constitutive-priority
relation.  It keeps the three edges of the Q7.4 cycle in a single relation
instead of composing heterogeneous notions of correction and composition. -/
inductive Path {A : Type} (r : A → A → Prop) : A → A → Prop
  | single {a b} : r a b → Path r a b
  | tail {a b c} : Path r a b → r b c → Path r a c

def Acyclic {A : Type} (r : A → A → Prop) : Prop :=
  ∀ x, ¬ Path r x x

inductive Node (Act : Type)
  | criterion
  | judgment (act : Act)
  | total

/-- The exact total-awareness state is represented extensionally by the
judgment acts that belong to it.  Removing an actual member changes that exact
totality; this is the identity bridge needed by Q7.4 and does not assume an
independent metaphysical rank. -/
def remove {Act : Type} (state : Act → Prop) (act : Act) : Act → Prop :=
  fun other => state other ∧ other ≠ act

theorem removing_actual_judgment_changes_exact_total
    {Act : Type} (state : Act → Prop) (act : Act) (member : state act) :
    remove state act ≠ state := by
  intro same
  have stillMember : remove state act act := by
    rw [same]
    exact member
  exact stillMember.2 rfl

/-- One constitutive relation for Q7.4.
* criterion -> actual true judgment: the criterion is required for that
  judgment qua corrected/true judgment;
* judgment -> exact total awareness: the actual judgment is a constituent of
  the exact total state;
* total -> criterion: only under the idealist grounding hypothesis being
  refuted.

The middle edge is generated from membership in the exact total state, rather
than supplied as a separate arbitrary priority premise. -/
def ConstitutiveStep {Act : Type}
    (state : Act → Prop) (actualJudgment : Act)
    (totalConstitutesCriterion : Prop) :
    Node Act → Node Act → Prop
  | .criterion, .judgment act => act = actualJudgment
  | .judgment act, .total => state act
  | .total, .criterion => totalConstitutesCriterion
  | _, _ => False

theorem criterion_precedes_actual_judgment
    {Act : Type} (state : Act → Prop) (actualJudgment : Act)
    (totalConstitutesCriterion : Prop) :
    ConstitutiveStep state actualJudgment totalConstitutesCriterion
      .criterion (.judgment actualJudgment) :=
  rfl

theorem actual_judgment_precedes_exact_total
    {Act : Type} (state : Act → Prop) (actualJudgment : Act)
    (totalConstitutesCriterion : Prop)
    (member : state actualJudgment) :
    ConstitutiveStep state actualJudgment totalConstitutesCriterion
      (.judgment actualJudgment) .total :=
  member

theorem total_grounding_closes_constitutive_cycle
    {Act : Type} (state : Act → Prop) (actualJudgment : Act)
    (member : state actualJudgment)
    (noConstitutiveCycle :
      Acyclic (ConstitutiveStep state actualJudgment True)) :
    False := by
  let r := ConstitutiveStep state actualJudgment True
  have first : r (.criterion) (.judgment actualJudgment) := rfl
  have second : r (.judgment actualJudgment) (.total) := member
  have third : r (.total) (.criterion) := True.intro
  have cycle : Path r (.criterion) (.criterion) :=
    .tail (.tail (.single first) second) third
  exact noConstitutiveCycle .criterion cycle

/-- Q7.4 in its target form.  The disputed total-awareness grounding is a
parameter of the very same constitutive relation as the correction edge and
the exact-total constituent edge.  Q5 acyclicity for that relation therefore
refutes the grounding parameter itself. -/
theorem criterion_not_constituted_by_exact_total_awareness
    {Act : Type} (state : Act → Prop) (actualJudgment : Act)
    (member : state actualJudgment)
    (totalConstitutesCriterion : Prop)
    (q5NoCycle :
      Acyclic
        (ConstitutiveStep state actualJudgment totalConstitutesCriterion)) :
    ¬ totalConstitutesCriterion := by
  intro totalGroundsCriterion
  let r := ConstitutiveStep state actualJudgment totalConstitutesCriterion
  have first : r (.criterion) (.judgment actualJudgment) := rfl
  have second : r (.judgment actualJudgment) (.total) := member
  have third : r (.total) (.criterion) := totalGroundsCriterion
  have cycle : Path r (.criterion) (.criterion) :=
    .tail (.tail (.single first) second) third
  exact q5NoCycle .criterion cycle

#print axioms removing_actual_judgment_changes_exact_total
#print axioms criterion_precedes_actual_judgment
#print axioms actual_judgment_precedes_exact_total
#print axioms total_grounding_closes_constitutive_cycle
#print axioms criterion_not_constituted_by_exact_total_awareness


/-- Separate occurrence from truth qualification. Exact total membership
can determine a criterion while an individual occurrence remains fixed. -/
def occurrenceTotal (stage act : Bool) : Prop := act = false ∨ stage = true
def occurrenceCriterion (stage : Bool) : Prop := occurrenceTotal stage true
def truthQualifiedOccurrence (stage : Bool) : Prop :=
  occurrenceTotal stage false ∧ occurrenceCriterion stage

theorem occurrence_membership_compatible_with_criterion_variation :
    occurrenceTotal false false ∧ occurrenceTotal true false ∧
    ¬ occurrenceCriterion false ∧ occurrenceCriterion true ∧
    ¬ truthQualifiedOccurrence false ∧ truthQualifiedOccurrence true := by
  refine ⟨Or.inl rfl, Or.inl rfl, ?_, Or.inr rfl, ?_,
    ⟨Or.inl rfl, Or.inr rfl⟩⟩
  · intro h
    rcases h with h | h <;> exact Bool.noConfusion h
  · intro h
    rcases h.2 with h | h <;> exact Bool.noConfusion h

theorem total_occurrences_determine_criterion_without_single_occurrence_sufficiency :
    (∀ a b, (∀ x, occurrenceTotal a x ↔ occurrenceTotal b x) →
      (occurrenceCriterion a ↔ occurrenceCriterion b)) ∧
    ¬ (∀ a b, (occurrenceTotal a false ↔ occurrenceTotal b false) →
      (occurrenceCriterion a ↔ occurrenceCriterion b)) := by
  constructor
  · intro a b same
    exact same true
  · intro determines
    have h := occurrence_membership_compatible_with_criterion_variation
    have same : occurrenceTotal false false ↔ occurrenceTotal true false :=
      ⟨fun _ => h.2.1, fun _ => h.1⟩
    exact h.2.2.1 ((determines false true same).mpr h.2.2.2.1)

theorem common_strict_priority_excludes_total_constitution
    {A : Type} (prior : A → A → Prop)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    (irrefl : ∀ x, ¬ prior x x) {criterion qualifiedAct total : A}
    (correction : prior criterion qualifiedAct)
    (composition : prior qualifiedAct total) :
    ¬ prior total criterion := by
  intro reverse
  exact irrefl criterion
    (trans criterion total criterion
      (trans criterion qualifiedAct total correction composition) reverse)

#print axioms occurrence_membership_compatible_with_criterion_variation
#print axioms total_occurrences_determine_criterion_without_single_occurrence_sufficiency
#print axioms common_strict_priority_excludes_total_constitution


/-- Dependence of a total of occurrences is distinct even from dependence
of the corresponding truth-qualified total. In the latter case the
criterion is determined by the qualification of an already actual act. -/
def qualificationTotal (stage act : Bool) : Prop :=
  occurrenceTotal stage act ∧ occurrenceCriterion stage

theorem qualification_total_differs_at_fixed_occurrence :
    occurrenceTotal false false ∧ occurrenceTotal true false ∧
    ¬ qualificationTotal false false ∧ qualificationTotal true false := by
  have h := occurrence_membership_compatible_with_criterion_variation
  exact ⟨h.1, h.2.1, fun q => h.2.2.1 q.2,
    h.2.1, h.2.2.2.1⟩

/-- Extract the common constitutive obstruction from the exact-field
semantics without identifying an occurrence with its truth qualification.
The region must be mandatory in the actual grounding rules, including all
alternative transfers; this is the outstanding ontological bridge. -/
theorem criterion_region_cannot_be_exact_and_rootless
    {A Rule : Type}
    (actual : A → Prop) (source : Rule → A → Prop)
    (target : Rule → A) (region : A → Prop) {criterion : A}
    (member : region criterion)
    (mandatory : ∀ r : WaslFasl.QabliTwoBindingSemantics.ActiveRule actual source target,
      region (target r.val) → ∃ input, source r.val input ∧ region input)
    (noOrigin : ∀ x, region x →
      ¬ WaslFasl.Q5CompleteGroundRepair.ActualFieldRoot actual source target x) :
    ¬ WaslFasl.Q5CompleteGroundRepair.ActualFieldExactness
      actual source target criterion :=
  WaslFasl.Q5CompleteGroundRepair.rootless_mandatory_region_excludes_exactness
    actual source target region mandatory noOrigin member

#print axioms qualification_total_differs_at_fixed_occurrence
#print axioms criterion_region_cannot_be_exact_and_rootless


/-- A single occurrence, a second occurrence, their exact total, the
criterion constituted by that total, and a truth-qualified act form
distinct nodes. The two occurrence nodes are roots of the actual field.
This tests the joint-ground and strict-order materials together. -/
inductive AwarenessRule
  | collect
  | specify
  | qualify

def awarenessActual (n : Nat) : Prop := n ≤ 4

def awarenessSources : AwarenessRule → Nat → Prop
  | .collect, n => n = 0 ∨ n = 1
  | .specify, n => n = 2
  | .qualify, n => n = 0 ∨ n = 3

def awarenessTarget : AwarenessRule → Nat
  | .collect => 2
  | .specify => 3
  | .qualify => 4

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit
open WaslFasl.QabliTwoBindingSemantics
open WaslFasl.Q5CompleteGroundRepair

theorem awareness_rule_is_actual (r : AwarenessRule) :
    awarenessActual (awarenessTarget r) ∧
      ∀ input, awarenessSources r input → awarenessActual input := by
  cases r with
  | collect =>
    refine ⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), ?_⟩
    intro input h
    change input = 0 ∨ input = 1 at h
    rcases h with h | h
    · subst input
      exact Nat.zero_le 4
    · subst input
      exact Nat.succ_le_succ (Nat.zero_le 3)
  | specify =>
    refine ⟨Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.zero_le 1))), ?_⟩
    intro input h
    change input = 2 at h
    subst input
    exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
  | qualify =>
    refine ⟨Nat.le_refl 4, ?_⟩
    intro input h
    change input = 0 ∨ input = 3 at h
    rcases h with h | h
    · subst input
      exact Nat.zero_le 4
    · subst input
      exact Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.succ_le_succ (Nat.zero_le 1)))

def activeAwarenessRule (r : AwarenessRule) :
    ActiveRule awarenessActual awarenessSources awarenessTarget :=
  ⟨r, awareness_rule_is_actual r⟩

theorem awareness_joint_edges_are_strict {a b : Nat}
    (edge : ActiveJointLink awarenessActual awarenessSources awarenessTarget a b) :
    a < b := by
  obtain ⟨⟨r, _⟩, input, output⟩ := edge
  cases r with
  | collect =>
    change a = 0 ∨ a = 1 at input
    change 2 = b at output
    subst b
    rcases input with h | h <;> subst a <;> decide
  | specify =>
    change a = 2 at input
    change 3 = b at output
    subst a
    subst b
    decide
  | qualify =>
    change a = 0 ∨ a = 3 at input
    change 4 = b at output
    subst b
    rcases input with h | h <;> subst a <;> decide

theorem awareness_occurrence_zero_is_root :
    ActualFieldRoot awarenessActual awarenessSources awarenessTarget 0 := by
  refine ⟨Nat.zero_le 4, ?_⟩
  intro p h
  exact Nat.not_lt_zero p (awareness_joint_edges_are_strict h)

theorem awareness_target_is_never_one (r : AwarenessRule) :
    awarenessTarget r ≠ 1 := by
  cases r with
  | collect =>
      intro h
      change 2 = 1 at h
      have h' : 1 = 0 := Nat.succ.inj h
      exact Nat.succ_ne_zero 0 h'
  | specify =>
      intro h
      change 3 = 1 at h
      have h' : 2 = 0 := Nat.succ.inj h
      exact Nat.succ_ne_zero 1 h'
  | qualify =>
      intro h
      change 4 = 1 at h
      have h' : 3 = 0 := Nat.succ.inj h
      exact Nat.succ_ne_zero 2 h'

theorem awareness_occurrence_one_is_root :
    ActualFieldRoot awarenessActual awarenessSources awarenessTarget 1 := by
  refine ⟨Nat.succ_le_succ (Nat.zero_le 3), ?_⟩
  intro _ h
  obtain ⟨r, _, output⟩ := h
  exact awareness_target_is_never_one r.val output

theorem awareness_field_exactly_derives_total :
    ActualFieldExactness awarenessActual awarenessSources awarenessTarget 2 := by
  intro candidate _ roots closed
  exact closed (activeAwarenessRule .collect) (fun input h => by
    change input = 0 ∨ input = 1 at h
    rcases h with h | h
    · subst input
      exact roots 0 awareness_occurrence_zero_is_root
    · subst input
      exact roots 1 awareness_occurrence_one_is_root)

theorem awareness_field_exactly_derives_criterion :
    ActualFieldExactness awarenessActual awarenessSources awarenessTarget 3 := by
  intro candidate sub roots closed
  have total := awareness_field_exactly_derives_total candidate sub roots closed
  exact closed (activeAwarenessRule .specify) (fun input h => by
    change input = 2 at h
    subst input
    exact total)

theorem awareness_field_exactly_derives_qualified_act :
    ActualFieldExactness awarenessActual awarenessSources awarenessTarget 4 := by
  intro candidate sub roots closed
  have criterion := awareness_field_exactly_derives_criterion candidate sub roots closed
  exact closed (activeAwarenessRule .qualify) (fun input h => by
    change input = 0 ∨ input = 3 at h
    rcases h with h | h
    · subst input
      exact roots 0 awareness_occurrence_zero_is_root
    · subst input
      exact criterion)

/-- No reversal of the strict order is necessary when the criterion grounds
truth qualification but not the occurrence that enters the raw total. The
actual joint field is complete for all three derived nodes. This refutes
the inference from these specific materials to a constitutive cycle,
without asserting that the finite model interprets every book premise. -/
theorem exact_awareness_field_allows_total_criterion_and_correction :
    ActualFieldExactness awarenessActual awarenessSources awarenessTarget 2 ∧
    ActualFieldExactness awarenessActual awarenessSources awarenessTarget 3 ∧
    ActualFieldExactness awarenessActual awarenessSources awarenessTarget 4 ∧
    ActiveJointLink awarenessActual awarenessSources awarenessTarget 0 2 ∧
    ActiveJointLink awarenessActual awarenessSources awarenessTarget 1 2 ∧
    ActiveJointLink awarenessActual awarenessSources awarenessTarget 2 3 ∧
    ActiveJointLink awarenessActual awarenessSources awarenessTarget 3 4 ∧
    (∀ a b, ActiveJointLink awarenessActual awarenessSources awarenessTarget a b → a < b) ∧
    ¬ (4 < 2) := by
  exact ⟨awareness_field_exactly_derives_total,
    awareness_field_exactly_derives_criterion,
    awareness_field_exactly_derives_qualified_act,
    ⟨activeAwarenessRule .collect, Or.inl rfl, rfl⟩,
    ⟨activeAwarenessRule .collect, Or.inr rfl, rfl⟩,
    ⟨activeAwarenessRule .specify, rfl, rfl⟩,
    ⟨activeAwarenessRule .qualify, Or.inr rfl, rfl⟩,
    fun _ _ h => awareness_joint_edges_are_strict h, by decide⟩

/-- Alternative route through same-respect necessary conditions. It needs
a witness of independence from the very constituent occurrence, rather
than merely independence from the act's truth qualification. -/
theorem independence_of_constituent_refutes_total_necessity
    {World : Type}
    (occurs total criterion : World → Prop)
    (memberNecessary : ∀ w, total w → occurs w)
    (independent : ∃ w, criterion w ∧ ¬ occurs w) :
    ¬ (∀ w, criterion w → total w) := by
  intro depends
  obtain ⟨w, holds, absent⟩ := independent
  exact absent (memberNecessary w (depends w holds))

#print axioms awareness_rule_is_actual
#print axioms awareness_joint_edges_are_strict
#print axioms awareness_occurrence_zero_is_root
#print axioms awareness_target_is_never_one
#print axioms awareness_occurrence_one_is_root
#print axioms awareness_field_exactly_derives_total
#print axioms awareness_field_exactly_derives_criterion
#print axioms awareness_field_exactly_derives_qualified_act
#print axioms exact_awareness_field_allows_total_criterion_and_correction
#print axioms independence_of_constituent_refutes_total_necessity


/-- Membership in the exact normative total is constitutive in the
manuscript's removal sense: deleting that very qualified member changes
the exact total state. -/
def ExactNormativeConstituent {Act : Type}
    (state : Act → Prop) (act : Act) : Prop :=
  state act ∧ remove state act ≠ state

theorem qualified_member_changes_exact_normative_total
    {Act : Type} (state : Act → Prop) (act : Act) (member : state act) :
    ExactNormativeConstituent state act :=
  ⟨member, removing_actual_judgment_changes_exact_total state act member⟩

inductive NormativeNode (Act : Type)
  | criterion
  | qualified (act : Act)
  | total

def NormativeConstitutiveStep {Act : Type}
    (qualifiedState : Act → Prop) (actualJudgment : Act)
    (criterionNecessaryForQualification : Prop)
    (totalConstitutesCriterion : Prop) :
    NormativeNode Act → NormativeNode Act → Prop
  | .criterion, .qualified act =>
      act = actualJudgment ∧ criterionNecessaryForQualification
  | .qualified act, .total =>
      ExactNormativeConstituent qualifiedState act
  | .total, .criterion => totalConstitutesCriterion
  | _, _ => False

theorem criterion_not_constituted_by_exact_normative_total_awareness
    {Act : Type} (qualifiedState : Act → Prop) (actualJudgment : Act)
    (member : qualifiedState actualJudgment)
    (criterionNecessaryForQualification : Prop)
    (necessary : criterionNecessaryForQualification)
    (totalConstitutesCriterion : Prop)
    (q5NoCycle :
      Acyclic
        (NormativeConstitutiveStep qualifiedState actualJudgment
          criterionNecessaryForQualification totalConstitutesCriterion)) :
    ¬ totalConstitutesCriterion := by
  intro totalGroundsCriterion
  let r :=
    NormativeConstitutiveStep qualifiedState actualJudgment
      criterionNecessaryForQualification totalConstitutesCriterion
  have first : r (.criterion) (.qualified actualJudgment) := ⟨rfl, necessary⟩
  have second : r (.qualified actualJudgment) (.total) :=
    qualified_member_changes_exact_normative_total
      qualifiedState actualJudgment member
  have third : r (.total) (.criterion) := totalGroundsCriterion
  have cycle : Path r (.criterion) (.criterion) :=
    .tail (.tail (.single first) second) third
  exact q5NoCycle .criterion cycle

#print axioms qualified_member_changes_exact_normative_total
#print axioms criterion_not_constituted_by_exact_normative_total_awareness

end WaslFasl.Q74TotalAwarenessBridge
