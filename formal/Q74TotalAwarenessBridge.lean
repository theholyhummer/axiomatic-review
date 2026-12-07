import BookProofs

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

end WaslFasl.Q74TotalAwarenessBridge
