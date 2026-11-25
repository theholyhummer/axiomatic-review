import Std

set_option warningAsError true

namespace WaslFasl.PreliminariesZeroAudit

/-- A one-instance observation, as in document:01032, is weaker than universality. -/
theorem instance_does_not_prove_universality :
    ∃ property : Bool → Prop, property true ∧ ¬ (∀ resource, property resource) := by
  exact ⟨fun resource => resource = true, rfl, fun universal => nomatch universal false⟩

/-- The mutual entailments in 01065 and 01067 can hold with independent proofs. -/
theorem mutual_entailment_with_independent_proofs :
    ∃ P Q : Prop, (P → Q) ∧ (Q → P) ∧ P ∧ Q :=
  ⟨True, True ∧ True, fun present => ⟨present, present⟩, And.left,
    True.intro, True.intro, True.intro⟩

/-- A refutation of the opposite, by itself, supplies exactly this introduction rule. -/
theorem refutation_introduces_double_negation {P : Prop}
    (oppositeProducesContradiction : ¬ P → False) : ¬ ¬ P :=
  oppositeProducesContradiction

inductive Status where
  | fixed
  | rejected
  | suspended
  deriving DecidableEq

inductive Ruling where
  | permits
  | forbids
  | suspends
  deriving DecidableEq

structure Rules where
  content : Bool → Bool
  status : Bool → Bool → Status
  admission : Bool → Bool
  jointAdmission : Bool → Bool → Bool
  transfer : Bool → Bool → Option Ruling
  positiveEvent : Bool → Bool → Prop

def AssignedRuling (rules : Rules) : Prop :=
  ∃ earlier later ruling, rules.transfer earlier later = some ruling

/-- Weak interpretation of تنظّم صلاحيات الاعتماد. Both kinds of admission
depend on their inputs, and both content and status discriminate states. -/
def DifferentiatingAdmission (rules : Rules) : Prop :=
  rules.content true ≠ rules.content false ∧
  rules.status true true ≠ rules.status true false ∧
  (∀ state, rules.status true state ≠ rules.status false state) ∧
  rules.admission true ≠ rules.admission false ∧
  rules.jointAdmission true true ≠ rules.jointAdmission true false

def Silent : Rules where
  content state := state
  status stage state := if stage == state then .fixed else .suspended
  admission state := state
  jointAdmission earlier later := earlier && later
  transfer _ _ := none
  positiveEvent _ _ := False

/-- 01155 and 01299. The paired admission predicate regulates joint reliance,
while the Option encodes silence regarding warrant transfer. -/
theorem differentiated_admission_without_transfer :
    DifferentiatingAdmission Silent ∧ ¬ AssignedRuling Silent := by
  constructor
  · unfold DifferentiatingAdmission
    refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    intro state
    cases state <;> decide
  · rintro ⟨earlier, later, ruling, supplied⟩
    exact nomatch supplied

def Blocked : Rules :=
  { Silent with transfer := fun _ _ => some .forbids }

/-- The optional rules distinguish prohibition from absence of a ruling. -/
theorem prohibition_is_a_ruling_and_silence_is_not :
    AssignedRuling Blocked ∧ ¬ AssignedRuling Silent :=
  ⟨⟨true, false, .forbids, rfl⟩, differentiated_admission_without_transfer.2⟩

/-- Holding a prohibition neither requires a positive transition nor makes the rule empty. -/
theorem ruling_without_any_positive_transfer :
    AssignedRuling Blocked ∧ (∀ earlier later, ¬ Blocked.positiveEvent earlier later) :=
  ⟨prohibition_is_a_ruling_and_silence_is_not.1, fun _ _ impossible => impossible⟩

/-- 01320–01325. Construct the counterinstance to sufficiency positively. -/
theorem positive_transfer_absence_not_sufficient :
    ¬ (∀ rules : Rules, DifferentiatingAdmission rules →
      (∀ earlier later, ¬ rules.positiveEvent earlier later) →
      ¬ AssignedRuling rules) := by
  intro sufficiency
  have organized : DifferentiatingAdmission Blocked :=
    differentiated_admission_without_transfer.1
  exact sufficiency Blocked organized ruling_without_any_positive_transfer.2
    ruling_without_any_positive_transfer.1

/-- 01144 and 01299. The antecedent addresses an epistemic entitlement
ruling on this actor and target, with that very transfer as its respect. -/
theorem explicit_actor_target_warrant_ruling_yields_transition {rules : Rules}
    {actor target : Bool} {ruling : Ruling}
    (governsTransfer : rules.transfer actor target = some ruling) :
    AssignedRuling rules :=
  ⟨actor, target, ruling, governsTransfer⟩

/-- 01364–01369. A definite content token remains under a rule of suspension
in a model that also has a transfer ruling. Bool tokens identify content here. -/
theorem determinate_content_with_suspended_assessment :
    ∃ rules : Rules, DifferentiatingAdmission rules ∧ rules.content false = false ∧
      rules.status true false = .suspended ∧ AssignedRuling rules :=
  ⟨Blocked, differentiated_admission_without_transfer.1, rfl, rfl,
    prohibition_is_a_ruling_and_silence_is_not.1⟩

/-- 01133 and 01280–01283. An inhabited domain with a total status supplies a witness. -/
theorem a_defined_status_supplies_a_witness {State : Type}
    (state : State) (status : State → Status) : ∃ target value, status target = value :=
  ⟨state, status state, rfl⟩

/-- 01124–01129 and 01269–01271. A total negative admission rule is a rule. -/
theorem no_admission_eligible_under_total_negative_rule :
    ∃ decision : Bool → Option Bool,
      (∀ state, decision state = some false) ∧ ¬ (∃ state, decision state = some true) := by
  refine ⟨fun _ => some false, fun _ => rfl, ?_⟩
  rintro ⟨_, positive⟩
  exact nomatch positive

/-- 01085–01097. Determinate and classified contents need not have variable status. -/
theorem assigned_status_can_remain_fixed :
    ∃ content : Bool → Bool, ∃ status : Bool → Status,
      content true ≠ content false ∧
      (∀ state, status state = .fixed) ∧
      ¬ (∃ first second : Bool, content first = content second ∧ status first ≠ status second) := by
  exact ⟨id, fun _ => .fixed, by decide, fun _ => rfl,
    fun ⟨_, _, _, different⟩ => different rfl⟩

/-- 01139 and 01285. A missing status for one state does not exclude other assignments. -/
theorem one_missing_status_does_not_exclude_every_status :
    ∃ status : Bool → Option Status,
      status true = none ∧ status false = some .fixed :=
  ⟨fun state => if state then none else some .fixed, rfl, rfl⟩

/-- 01488–01509. The final conjunction is assembled positively from its six components.
These inputs represent the stated target clauses, and do not certify their source proofs. -/
theorem conjunction_of_sections {S D I T W M F G C : Prop}
    (system : S) (semantic : S → D) (admissible : S → I)
    (status : S → T) (transition : S → W)
    (movement : S → M → F) (grades : S → G → C) :
    D ∧ I ∧ T ∧ W ∧ (M → F) ∧ (G → C) :=
  ⟨semantic system, admissible system, status system, transition system,
    movement system, grades system⟩

#print axioms instance_does_not_prove_universality
#print axioms mutual_entailment_with_independent_proofs
#print axioms refutation_introduces_double_negation
#print axioms differentiated_admission_without_transfer
#print axioms prohibition_is_a_ruling_and_silence_is_not
#print axioms ruling_without_any_positive_transfer
#print axioms positive_transfer_absence_not_sufficient
#print axioms explicit_actor_target_warrant_ruling_yields_transition
#print axioms determinate_content_with_suspended_assessment
#print axioms a_defined_status_supplies_a_witness
#print axioms no_admission_eligible_under_total_negative_rule
#print axioms assigned_status_can_remain_fixed
#print axioms one_missing_status_does_not_exclude_every_status
#print axioms conjunction_of_sections

end WaslFasl.PreliminariesZeroAudit
