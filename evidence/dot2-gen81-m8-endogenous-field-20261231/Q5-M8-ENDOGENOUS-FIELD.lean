/- D2 GEN81 endogenous collective field restrictions and actual normative grant.
   Concatenate after exact Q5-M8-RECONSTRUCTED-ACYCLIC.lean.
   No Word changes. -/
namespace D2Endogenous
open D2Q5M8
open D2Q5M8.Point
open D2Q5M8.Direction

-- Q2 M10 classifies actual positive grant occurrences. Both branches
-- keep the full collective source family: no single input must suffice.
theorem classify_actual_grant {P : Type} (Right : P → Prop)
    (Target : Prop) (Operative : P → Prop)
    (actual : Target) (materials : ∀ q, Operative q → Right q)
    (classified : (∀ q, ¬ Operative q) ∨ (∃ q, Operative q)) :
    (Target ∧ ∀ q, ¬ Operative q) ∨
    (Target ∧ (∃ q, Operative q) ∧ ∀ q, Operative q → Right q) :=
  match classified with
  | .inl d => .inl ⟨actual,d⟩
  | .inr s => .inr ⟨actual,s,materials⟩

-- A genuinely nonseparable collective restriction, not an individual
-- positive-right requirement substituted under another name.
structure Marks where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def noneMarks : Marks := ⟨false,false,false,false⟩
def leftPair : Marks := ⟨true,true,false,false⟩
def rightPair : Marks := ⟨false,false,true,true⟩

inductive Slot where
  | a | b | c | d
  deriving DecidableEq

def readMark (v : Marks) : Slot → Bool
  | .a => v.a
  | .b => v.b
  | .c => v.c
  | .d => v.d

def single (s : Slot) : Marks :=
  ⟨s == .a,s == .b,s == .c,s == .d⟩

def Bundle (v : Marks) : Prop :=
  (v.a = true ∧ v.b = true) ∨ (v.c = true ∧ v.d = true)

theorem left_pair_allowed : Bundle leftPair := Or.inl ⟨rfl,rfl⟩
theorem right_pair_allowed : Bundle rightPair := Or.inr ⟨rfl,rfl⟩

theorem zero_marks_excluded : ¬ Bundle noneMarks := by
  intro h
  cases h with
  | inl h => exact Bool.noConfusion h.1
  | inr h => exact Bool.noConfusion h.1

theorem no_fixed_positive_slot_required (s : Slot) :
    ¬ ∀ v, Bundle v → readMark v s = true := by
  intro h
  cases s with
  | a => exact Bool.noConfusion (h rightPair right_pair_allowed)
  | b => exact Bool.noConfusion (h rightPair right_pair_allowed)
  | c => exact Bool.noConfusion (h leftPair left_pair_allowed)
  | d => exact Bool.noConfusion (h leftPair left_pair_allowed)

theorem one_positive_slot_insufficient (s : Slot) :
    ¬ Bundle (single s) := by
  intro h
  cases s <;> cases h with
  | inl h => first | exact Bool.noConfusion h.1 | exact Bool.noConfusion h.2
  | inr h => first | exact Bool.noConfusion h.1 | exact Bool.noConfusion h.2

-- Not a conjunction of independent unary admissibility constraints.
theorem no_separable_admission (A B C D : Bool → Prop) :
    ¬ ∀ v, Bundle v ↔ A v.a ∧ B v.b ∧ C v.c ∧ D v.d := by
  intro h
  have l := (h leftPair).mp left_pair_allowed
  have r := (h rightPair).mp right_pair_allowed
  have z : A noneMarks.a ∧ B noneMarks.b ∧ C noneMarks.c ∧ D noneMarks.d :=
    ⟨r.1,r.2.1,l.2.2.1,l.2.2.2⟩
  exact zero_marks_excluded ((h noneMarks).mpr z)

-- A negative collective restriction is a double-negated existential,
-- not a positive identified source witness in constructive logic.
theorem negative_exclusion_double_witness {P : Type} (R : P → Prop) :
    (¬ ∀ p, ¬ R p) ↔ ¬ ¬ ∃ p, R p := by
  constructor
  · intro no hn
    apply no
    intro p hp
    exact hn ⟨p,hp⟩
  · intro nn nz
    apply nn
    rintro ⟨p,hp⟩
    exact nz p hp

-- Re-use the EXACT actual acyclic normative law and source structure.
-- Scope criterion requires one of two collective pairs, not a
-- distinguished fixed positive source role across all assignments.
def CollectiveField (s : Profile) : Prop :=
  (H s (chain 1) ∧ H s (chain 2)) ∨
  (H s (chain 3) ∧ H s (chain 4))

def NegativeField (s : Profile) : Prop := ¬ ∀ n, ¬ H s (chain n)

theorem collective_gives_admitted (s : Profile) :
    CollectiveField s → Admitted s := by
  intro h
  cases h with
  | inl h => exact ⟨1,h.1⟩
  | inr h => exact ⟨3,h.1⟩

theorem negative_field_is_double_existence (s : Profile) :
    NegativeField s ↔ ¬ ¬ Admitted s :=
  negative_exclusion_double_witness (fun n => H s (chain n))

theorem collective_from_actual_source (s : Profile) (c : Coherent s)
    (q : Point) (sourceRight : H s q) :
    CollectiveField s := by
  have ad := admitted_of_right s c q sourceRight
  exact Or.inl ⟨all_rights_of_admitted s c ad (chain 1),
    all_rights_of_admitted s c ad (chain 2)⟩

-- With the independent coherence clauses, the negative field condition
-- does produce a positive actual right, constructively. This is a
-- joint effect, not an independent source grant attributed to the
-- field condition standing alone.
theorem negative_field_with_laws_gives_actual_right (s : Profile)
    (c : Coherent s) (nf : NegativeField s) : H s (chain 1) := by
  cases h : s (chain 1) with
  | false =>
    exfalso
    apply nf
    intro n hn
    have hp := (right_iff_flag s c (chain n)).mp hn
    have bad : s (chain 1) = true :=
      (all_flags_agree s c (chain n)).symm.trans hp
    exact Bool.noConfusion (h.symm.trans bad)
  | true => exact (right_iff_flag s c (chain 1)).mpr h

theorem collective_field_laws_preserve_target (s : Profile)
    (c : Coherent s) (f : CollectiveField s) :
    H s (chain 0) :=
  all_rights_of_admitted s c (collective_gives_admitted s f) (chain 0)

theorem negative_field_laws_preserve_target (s : Profile)
    (c : Coherent s) (f : NegativeField s) :
    H s (chain 0) :=
  all_rights_of_admitted s c ⟨1,negative_field_with_laws_gives_actual_right s c f⟩
    (chain 0)

theorem positive_collective_field : CollectiveField positive :=
  Or.inl ⟨positive_right (chain 1),positive_right (chain 2)⟩

theorem positive_negative_field : NegativeField positive :=
  fun h => h 1 (positive_right (chain 1))

theorem zero_collective_field : ¬ CollectiveField zero := by
  intro h
  cases h with
  | inl h => exact zero_no_right (chain 1) h.1
  | inr h => exact zero_no_right (chain 3) h.1

theorem zero_negative_field : ¬ NegativeField zero :=
  fun h => h (fun n => zero_no_right (chain n))

-- Actual permission status here is not a grant of comparative normative
-- right to a new proposition 'this field is eligible'.
inductive Claim where
  | actualRight : Point → Claim
  | fieldEligibilityClaim

def ClaimLic (s : Profile) : Claim → Direction → Prop
  | .actualRight p => Licensed s p
  | .fieldEligibilityClaim => fun _ => False

def ClaimRight (s : Profile) (q : Claim) : Prop :=
  (ClaimLic s q reject → ClaimLic s q accept) ∧
  ¬ (ClaimLic s q accept → ClaimLic s q reject)

def actualPermission (s : Profile) : Prop := CollectiveField s

theorem no_separate_field_claim_grant (s : Profile) :
    ¬ ClaimRight s Claim.fieldEligibilityClaim := by
  intro h
  exact h.2 (fun z => z)

theorem actual_permission_without_extra_claim_grant :
    actualPermission positive ∧ ¬ ClaimRight positive Claim.fieldEligibilityClaim :=
  ⟨positive_collective_field,no_separate_field_claim_grant positive⟩

theorem actual_right_claims_still_positive (p : Point) :
    ClaimRight positive (.actualRight p) := positive_right p

-- The local actual proof-bearing grant operates on all its rights
-- and content witnesses, with actual collective permission. Permission
-- is logically used, but no separate claim-right is manufactured.
def ActualCollectiveGrant (s : Profile) (p : Point) : Prop :=
  CollectiveField s ∧ Coherent s ∧ ActualGrant s p

theorem actual_positive_collective_grants (p : Point) :
    ActualCollectiveGrant positive p :=
  ⟨positive_collective_field,positive_coherent,positive_all_grants p⟩

theorem collective_global_scope_rootless_despite_actual_grants :
    (∀ p, ActualCollectiveGrant positive p) ∧
    (∀ s, Coherent s → CollectiveField s → H s (chain 0)) ∧
    (∀ p, ¬ Root positive p) ∧
    Coherent zero ∧
    (∀ p, Licensed zero p accept ↔ ∀ q, Prior q p → H zero q) ∧
    ¬ CollectiveField zero :=
  ⟨actual_positive_collective_grants,collective_field_laws_preserve_target,
    positive_has_no_root,zero_coherent,zero_local_law_valid,zero_collective_field⟩

theorem negative_global_scope_rootless_despite_actual_grants :
    NegativeField positive ∧ (∀ p, ActualGrant positive p) ∧
    (∀ s, Coherent s → NegativeField s → H s (chain 0)) ∧
    (∀ p, ¬ Root positive p) ∧ Coherent zero ∧ ¬ NegativeField zero :=
  ⟨positive_negative_field,positive_all_grants,negative_field_laws_preserve_target,
    positive_has_no_root,zero_coherent,zero_negative_field⟩

-- Even adding the endogenous field condition as a local extra
-- antecedent in the rule gives no origin and does not make it true
-- independently as a global membership condition.
def GuardedLaw (s : Profile) (p : Point) : Prop :=
  (Coherent s ∧ CollectiveField s ∧ (∀ q, Prior q p → H s q)) → H s p

theorem every_guarded_local_law (s : Profile) (p : Point) : GuardedLaw s p :=
  fun h => local_law_preserves_right s h.1 p h.2.2

theorem zero_preserves_conditional_guarded_laws_but_excluded :
    (∀ p, GuardedLaw zero p) ∧ ¬ CollectiveField zero :=
  ⟨every_guarded_local_law zero,zero_collective_field⟩

-- Positive field-normalization criterion, proved in arbitrary systems:
-- each *global* membership restriction must independently follow from
-- actual direct grants plus local conditional transfer laws, or be an
-- invariant field fact. This is an actual domain-coverage obligation,
-- not the mere grant-vs-permission classification.
structure SourceNet (P : Type) where
  Direct : P → Prop
  Transfer : P → Prop
  Prior : P → P → Prop
  sourceExists : ∀ p, Transfer p → ∃ q, Prior q p

inductive Grounded {P : Type} (N : SourceNet P) : P → Prop where
  | initial {p} : N.Direct p → Grounded N p
  | step {p q} : Grounded N q → N.Prior q p → Grounded N p

def DirectPreserved {P : Type} (N : SourceNet P) (v : P → Prop) : Prop :=
  ∀ p, N.Direct p → v p

def TransferPreserved {P : Type} (N : SourceNet P) (v : P → Prop) : Prop :=
  ∀ p, N.Transfer p → (∀ q, N.Prior q p → v q) → v p

theorem grounded_preserves_direct {P : Type} (N : SourceNet P) :
    DirectPreserved N (Grounded N) :=
  fun _ h => Grounded.initial h

theorem grounded_preserves_transfer {P : Type} (N : SourceNet P) :
    TransferPreserved N (Grounded N) := by
  intro p h inputs
  obtain ⟨q,e⟩ := N.sourceExists p h
  exact Grounded.step (inputs q e) e

-- The field may have arbitrary many collective restrictions. A
-- positive local proof of each restriction from the normalized material
-- suffices, whether invariant, from direct grants, or conditional laws.
theorem grounded_field_if_each_restriction_normalizes
    {P I : Type} (N : SourceNet P) (restr : I → (P → Prop) → Prop)
    (certificate : ∀ i v, DirectPreserved N v →
      TransferPreserved N v → restr i v) :
    ∀ i, restr i (Grounded N) :=
  fun i => certificate i (Grounded N) (grounded_preserves_direct N)
    (grounded_preserves_transfer N)

theorem full_original_root_claim_if_each_restriction_normalizes
    {P I : Type} (N : SourceNet P) (restr : I → (P → Prop) → Prop)
    (certificate : ∀ i v, DirectPreserved N v →
      TransferPreserved N v → restr i v)
    (p : P)
    (M1 : ∀ v, (∀ i, restr i v) → DirectPreserved N v →
      TransferPreserved N v → v p) :
    Grounded N p :=
  M1 (Grounded N) (grounded_field_if_each_restriction_normalizes N restr certificate)
    (grounded_preserves_direct N) (grounded_preserves_transfer N)

-- Normalization of endogenous global membership is precisely absent
-- here despite the actual locally reciprocal grant classification.
theorem no_collective_field_normalization_from_local_laws :
    ¬ (∀ s, Coherent s →
      (∀ p, (∀ q, Prior q p → H s q) → H s p) →
        CollectiveField s) := by
  intro h
  exact zero_collective_field
    (h zero zero_coherent (local_law_preserves_right zero zero_coherent))

theorem no_negative_field_normalization_from_local_laws :
    ¬ (∀ s, Coherent s →
      (∀ p, (∀ q, Prior q p → H s q) → H s p) →
        NegativeField s) := by
  intro h
  exact zero_negative_field
    (h zero zero_coherent (local_law_preserves_right zero zero_coherent))

end D2Endogenous

#print axioms D2Endogenous.classify_actual_grant
#print axioms D2Endogenous.left_pair_allowed
#print axioms D2Endogenous.right_pair_allowed
#print axioms D2Endogenous.zero_marks_excluded
#print axioms D2Endogenous.no_fixed_positive_slot_required
#print axioms D2Endogenous.one_positive_slot_insufficient
#print axioms D2Endogenous.no_separable_admission
#print axioms D2Endogenous.negative_exclusion_double_witness
#print axioms D2Endogenous.collective_gives_admitted
#print axioms D2Endogenous.negative_field_is_double_existence
#print axioms D2Endogenous.collective_from_actual_source
#print axioms D2Endogenous.negative_field_with_laws_gives_actual_right
#print axioms D2Endogenous.collective_field_laws_preserve_target
#print axioms D2Endogenous.negative_field_laws_preserve_target
#print axioms D2Endogenous.positive_collective_field
#print axioms D2Endogenous.positive_negative_field
#print axioms D2Endogenous.zero_collective_field
#print axioms D2Endogenous.zero_negative_field
#print axioms D2Endogenous.no_separate_field_claim_grant
#print axioms D2Endogenous.actual_permission_without_extra_claim_grant
#print axioms D2Endogenous.actual_right_claims_still_positive
#print axioms D2Endogenous.actual_positive_collective_grants
#print axioms D2Endogenous.collective_global_scope_rootless_despite_actual_grants
#print axioms D2Endogenous.negative_global_scope_rootless_despite_actual_grants
#print axioms D2Endogenous.every_guarded_local_law
#print axioms D2Endogenous.zero_preserves_conditional_guarded_laws_but_excluded
#print axioms D2Endogenous.grounded_preserves_direct
#print axioms D2Endogenous.grounded_preserves_transfer
#print axioms D2Endogenous.grounded_field_if_each_restriction_normalizes
#print axioms D2Endogenous.full_original_root_claim_if_each_restriction_normalizes
#print axioms D2Endogenous.no_collective_field_normalization_from_local_laws
#print axioms D2Endogenous.no_negative_field_normalization_from_local_laws
