/- Exact original occurrence records, not content-merged nodes. 
   No hypothesis of H-at-all positions; actual comparative scores are computed
   from a finite independently specified evidence semantics for each entire suffix.
   This is a semantics for source-record occurrence / actual material, not an
   assertion that GEN81 already universally accepts coinductive certificates. -/

inductive World | w0 | w1 | w2 | w3 | w4 | w5 | w6 | w7
  deriving DecidableEq, Repr

def worlds : List World := [.w0,.w1,.w2,.w3,.w4,.w5,.w6,.w7]
def report : World → Bool
  | .w0 | .w1 | .w2 | .w3 => true
  | _ => false

-- Distinct addressed contents q_n have the same truth-event in this field.
-- World truth of q is neither H nor a designated H flag.
def qTruth (_n : Nat) : World → Bool
  | .w0 | .w1 | .w2 | .w4 => true
  | _ => false

structure Rec where 
  loc : Nat
  source : Nat
  sign : Bool
  deriving DecidableEq, Repr

-- The exact operand address is part of each realized evidence direction.
def rec (b : Bool) (n : Nat) : Rec := ⟨n,n+1,b⟩
def worldRec (w : World) (n : Nat) : Rec := rec (report w) n
def actualWorld : World := .w0
def actualSign : Bool := report actualWorld
theorem actual_positive_observation : actualSign = true := rfl
theorem actual_word_record_exact (n : Nat) :
    worldRec actualWorld n = rec true n := rfl

def SuffixMatches (b : Bool) (n : Nat) (w : World) : Prop :=
  ∀ k : Nat, worldRec w (n+k) = rec b (n+k)

theorem full_suffix_iff (b : Bool) (n : Nat) (w : World) :
    SuffixMatches b n w ↔ report w = b := by
  constructor
  · intro h
    exact congrArg Rec.sign (h 0)
  · intro h k
    change rec (report w) (n+k) = rec b (n+k)
    rw [h]

-- Score compatibility tests the entire record direction by full_suffix_iff.
-- Equally weighted worlds; accept/reject loss is error (0/1) in this direction.
-- Division by the equal positive denominator is unnecessary for comparison.
def compatible (b : Bool) (n : Nat) (w : World) : Bool :=
  decide ((worldRec w n).sign = (rec b n).sign)

theorem compatible_entire_suffix (b : Bool) (n : Nat) (w : World) :
    compatible b n w = true ↔ SuffixMatches b n w := by
  constructor
  · intro h
    have e : report w = b := of_decide_eq_true h
    exact (full_suffix_iff b n w).2 e
  · intro h
    have e := (full_suffix_iff b n w).1 h
    change decide (report w = b) = true
    rw [e]
    cases b <;> rfl

def sampleCount (b : Bool) (n : Nat) : Nat :=
  (worlds.filter (fun w => compatible b n w)).length
def acceptLoss (b : Bool) (n : Nat) : Nat :=
  (worlds.filter (fun w => compatible b n w && !(qTruth n w))).length
def rejectLoss (b : Bool) (n : Nat) : Nat :=
  (worlds.filter (fun w => compatible b n w && qTruth n w)).length

def H (b : Bool) (n : Nat) : Prop := acceptLoss b n < rejectLoss b n
def RejectRight (b : Bool) (n : Nat) : Prop := rejectLoss b n < acceptLoss b n

theorem uncertain_in_exact_direction (n : Nat) :
    SuffixMatches true n World.w0 ∧ SuffixMatches true n World.w3 ∧
    qTruth n World.w0 = true ∧ qTruth n World.w3 = false :=
  ⟨(full_suffix_iff true n World.w0).2 rfl,
   (full_suffix_iff true n World.w3).2 rfl, rfl, rfl⟩

theorem denominator (b : Bool) (n : Nat) : sampleCount b n = 4 := by
  cases b <;> rfl
theorem sign_positive_counts (n : Nat) :
    acceptLoss true n = 1 ∧ rejectLoss true n = 3 := ⟨rfl, rfl⟩
theorem sign_negative_counts (n : Nat) :
    acceptLoss false n = 3 ∧ rejectLoss false n = 1 := ⟨rfl, rfl⟩
theorem unbiased_background (n : Nat) :
    (worlds.filter (qTruth n)).length = 4 := rfl

-- Meta-verification of a precise originally addressed direction, without taking
-- an input H or appealing to a direct-slot q proof.
theorem exact_record_H (n : Nat) : H true n :=
  Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)
theorem negative_profile_not_H (n : Nat) : ¬ H false n := by
  intro h
  exact Nat.not_lt_of_ge (by decide : 1 ≤ 3) h
theorem negative_profile_reject (n : Nat) : RejectRight false n :=
  Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)
theorem no_same_direction_conflict (b : Bool) (n : Nat) :
    H b n → ¬ RejectRight b n := by
  intro a r
  exact Nat.lt_asymm a r

-- The fixed law is independent of which side the norm strictly favors;
-- its material is the exact prior comparative right, not the global score audit.
theorem law_sign_neutral (b : Bool) (n : Nat) :
    acceptLoss b (n+1) = acceptLoss b n ∧
    rejectLoss b (n+1) = rejectLoss b n := ⟨rfl,rfl⟩
theorem actual_transport_law (b : Bool) (n : Nat) :
    H b (n+1) → H b n := by
  intro h
  unfold H at *
  rw [(law_sign_neutral b n).1, (law_sign_neutral b n).2] at h
  exact h

-- Actual records, operation address and operand receipt are distinguished from
-- the metatheoretic proof of their normative interpretation.
inductive Rule | transportComparativeRight
  deriving DecidableEq, Repr
structure Operation where
  input : Rec
  output : Rec
  rule : Rule
  deriving DecidableEq, Repr

def ledger (b : Bool) (n : Nat) : Operation :=
  ⟨rec b (n+1), rec b n, Rule.transportComparativeRight⟩

def TypedOperation (b : Bool) (n : Nat) (op : Operation) : Prop :=
  op.input = rec b (n+1) ∧ op.output = rec b n ∧
  op.output.source = op.input.loc ∧ op.output.sign = op.input.sign ∧
  op.rule = Rule.transportComparativeRight

theorem exact_operation_typed (b : Bool) (n : Nat) :
    TypedOperation b n (ledger b n) := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- This is an explicit criterion of valid operative transfer, independent of the
-- output's preexisting H: the operation's candidate is a record in the actual
-- ledger, and its exact source comparative entitlement must be strict.
def ValidOperation (b : Bool) (n : Nat) (op : Operation) : Prop :=
  op = ledger b n ∧ TypedOperation b n op ∧ H b op.input.loc

theorem operation_grants (b : Bool) (n : Nat) (op : Operation) :
    ValidOperation b n op → H b op.output.loc := by
  intro h
  rcases h with ⟨rfl, _, hs⟩
  exact actual_transport_law b n hs

theorem all_actual_operations_verified (n : Nat) :
    ValidOperation true n (ledger true n) :=
  ⟨rfl, exact_operation_typed true n, exact_record_H (n+1)⟩

-- The object operation uses its original operand record; this receipt is a
-- meta-level validation of that execution, NOT an extra object proof node.
-- In a generative reading the semantic receipt would not by itself be a
-- recursively founded proof certificate; that would be an extra condition.
structure ExecutionReceipt (b : Bool) (n : Nat) where
  op : Operation
  occurrence : op = ledger b n
  typed : TypedOperation b n op
  actualOperandRight : H b op.input.loc

def actualExecution (n : Nat) : ExecutionReceipt true n :=
  ⟨ledger true n, rfl, exact_operation_typed true n, exact_record_H (n+1)⟩

def ExecutionReceipt.granted {b : Bool} {n : Nat} (e : ExecutionReceipt b n) :
    H b e.op.output.loc :=
  operation_grants b n e.op ⟨e.occurrence, e.typed, e.actualOperandRight⟩

theorem all_actual_operation_outputs (n : Nat) :
    H true (ledger true n).output.loc :=
  (actualExecution n).granted

theorem original_execution_has_exact_operand (n : Nat) :
    (actualExecution n).op.input = worldRec actualWorld (n+1) ∧
    (actualExecution n).op.output = worldRec actualWorld n ∧
    H true (actualExecution n).op.input.loc ∧
    H true (actualExecution n).op.output.loc :=
  ⟨rfl,rfl,(actualExecution n).actualOperandRight,(actualExecution n).granted⟩

theorem negative_same_law_no_grant (n : Nat) :
    ¬ ValidOperation false n (ledger false n) := by
  intro h
  exact negative_profile_not_H (n+1) h.2.2

-- Exact operative ablation does not deny possible other proof occurrences.
-- Removing a needed prior H necessarily destroys attribution to THIS operation.
theorem exact_source_ablation (b : Bool) (n : Nat) (op : Operation) :
    ¬ H b op.input.loc → ¬ ValidOperation b n op := by
  intro h v
  exact h v.2.2

-- Keep only original transfer slots.  Actual N tracks the exact working
-- entitlement of the recorded operation, which is valid, not merely a link.
def N (s t : Nat) : Prop :=
  ValidOperation true t (ledger true t) ∧ s = (ledger true t).input.loc

def A (n : Nat) : Prop := H true n ∧ ∀ s : Nat, ¬ N s n

theorem exact_actual_N (n : Nat) : N (n+1) n :=
  ⟨all_actual_operations_verified n, rfl⟩
theorem no_original_root (n : Nat) : ¬ A n := by
  intro a
  exact a.2 (n+1) (exact_actual_N n)

theorem N_strict_priority (s t : Nat) : N s t → t < s := by
  intro h
  rw [h.2]
  exact Nat.lt_succ_self t

theorem priority_transitive (a b c : Nat) :
    b < a → c < b → c < a :=
  fun h k => Nat.lt_trans k h

theorem no_return (s t : Nat) : N s t → ¬ N t s := by
  intro h k
  exact Nat.lt_asymm (N_strict_priority s t h) (N_strict_priority t s k)

inductive Path : Nat → Nat → Prop
  | refl (a : Nat) : Path a a
  | step {a b c : Nat} : Path a b → N b c → Path a c

theorem target_used_actually : H true 1 ∧ N 1 0 :=
  ⟨all_actual_operation_outputs 1, exact_actual_N 0⟩

theorem no_connected_original_root :
    ¬ ∃ a, A a ∧ Path a 1 := by
  intro ⟨a, h, _⟩
  exact no_original_root a h

-- Admission in the original actual report direction means matching the verified
-- actual record field, not arbitrary assignment of normative statuses.
def Admitted (b : Bool) : Prop := b = true

theorem admitted_field_target_strict (b : Bool) : Admitted b → H b 1 := by
  intro h
  subst b
  exact exact_record_H 1
theorem admitted_field_actual_replay (b : Bool) :
    Admitted b → ∀ n, ValidOperation b n (ledger b n) := by
  intro h
  subst b
  exact all_actual_operations_verified
theorem all_zero_not_admitted (b : Bool) :
    (∀ n, ¬ H b n) → ¬ Admitted b := by
  intro h a
  exact h 1 (admitted_field_target_strict b a)

-- Conservative addition of the separate arithmetic-audit slots.  These are
-- actual direct comparative rights if the audit itself is taken as an object
-- proof of its different meta-claim, but are not operands of ledger operations.
def metaTruth (n : Nat) (_w : World) : Bool :=
  decide (acceptLoss true n < rejectLoss true n)
def metaAcceptLoss (n : Nat) : Nat :=
  (worlds.filter (fun w => compatible true n w && !(metaTruth n w))).length
def metaRejectLoss (n : Nat) : Nat :=
  (worlds.filter (fun w => compatible true n w && metaTruth n w)).length
def MetaRight (n : Nat) : Prop := metaAcceptLoss n < metaRejectLoss n

theorem meta_comparison_direct (n : Nat) :
    metaAcceptLoss n = 0 ∧ metaRejectLoss n = 4 := ⟨rfl,rfl⟩
theorem meta_arithmetic_is_right (n : Nat) : MetaRight n :=
  Nat.lt_trans (Nat.zero_lt_succ 0)
    (Nat.lt_trans (Nat.lt_succ_self 1)
      (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)))

inductive Node | original (n : Nat) | audit (n : Nat)
  deriving DecidableEq, Repr

def ExtH : Node → Prop
  | .original n => H true n
  | .audit n => MetaRight n

-- The additional direct audit operation proves its own meta proposition.
-- The exact original operation code and operand address are unchanged.
def ExtN : Node → Node → Prop
  | .original s, .original t => N s t
  | _, _ => False

def ExtA (x : Node) : Prop := ExtH x ∧ ∀ y, ¬ ExtN y x
inductive ExtPath : Node → Node → Prop
  | refl (x : Node) : ExtPath x x
  | step {x y z : Node} : ExtPath x y → ExtN y z → ExtPath x z

theorem audit_slot_direct (n : Nat) : ExtA (.audit n) := by
  refine ⟨meta_arithmetic_is_right n, ?_⟩
  intro y
  cases y <;> exact fun h => h

theorem original_slot_still_not_direct (n : Nat) : ¬ ExtA (.original n) := by
  intro h
  exact h.2 (.original (n+1)) (exact_actual_N n)

theorem no_audit_edge_into_original (s t : Nat) :
    ¬ ExtN (.audit s) (.original t) := fun h => h

theorem audit_path_stays_audit (s : Nat) (y : Node) :
    ExtPath (.audit s) y → y = .audit s := by
  intro h
  induction h with
  | refl => rfl
  | step _ edge ih =>
    rw [ih] at edge
    cases edge

theorem no_audit_path_to_original (s t : Nat) :
    ¬ ExtPath (.audit s) (.original t) := by
  intro p
  have e := audit_path_stays_audit s (.original t) p
  cases e

theorem no_connected_root_even_with_direct_audit_slots :
    ¬ ∃ x, ExtA x ∧ ExtPath x (.original 1) := by
  intro ⟨x, ha, hp⟩
  cases x with
  | original n => exact original_slot_still_not_direct n ha
  | audit n => exact no_audit_path_to_original n 1 hp

-- Stronger scope check: if one demands deductive truth rather than merely
-- strictly better expected accuracy, keep the exact same records/operations
-- but use the independently specified truth event given by the report.
namespace Certain
def truth (_n : Nat) (w : World) : Bool := report w

theorem suffix_deductively_entails_content (n : Nat) (w : World) :
    SuffixMatches true n w → truth n w = true :=
  (full_suffix_iff true n w).1
theorem suffix_negative_entails_rejection (n : Nat) (w : World) :
    SuffixMatches false n w → truth n w = false :=
  (full_suffix_iff false n w).1

def acceptLoss (b : Bool) (n : Nat) : Nat :=
  (worlds.filter (fun w => compatible b n w && !(truth n w))).length
def rejectLoss (b : Bool) (n : Nat) : Nat :=
  (worlds.filter (fun w => compatible b n w && truth n w)).length
def H (b : Bool) (n : Nat) : Prop := acceptLoss b n < rejectLoss b n

theorem certain_positive_counts (n : Nat) :
    acceptLoss true n = 0 ∧ rejectLoss true n = 4 := ⟨rfl,rfl⟩
theorem certain_negative_counts (n : Nat) :
    acceptLoss false n = 4 ∧ rejectLoss false n = 0 := ⟨rfl,rfl⟩
theorem exact_H (n : Nat) : H true n :=
  Nat.lt_trans (Nat.zero_lt_succ 0)
    (Nat.lt_trans (Nat.lt_succ_self 1)
      (Nat.lt_trans (Nat.lt_succ_self 2) (Nat.lt_succ_self 3)))

theorem law_preserves_truth (n : Nat) (w : World) :
    truth (n+1) w = true → truth n w = true := fun h => h
theorem law_preserves_H (b : Bool) (n : Nat) :
    H b (n+1) → H b n := fun h => h

def ValidOperation (b : Bool) (n : Nat) (op : Operation) : Prop :=
  op = ledger b n ∧ TypedOperation b n op ∧ H b op.input.loc

theorem original_execution_certified (n : Nat) :
    ValidOperation true n (ledger true n) :=
  ⟨rfl,exact_operation_typed true n,exact_H (n+1)⟩

theorem output_from_exact_operand (b : Bool) (n : Nat) (op : Operation) :
    ValidOperation b n op → H b op.output.loc := by
  intro h
  rcases h with ⟨rfl,_,hs⟩
  exact law_preserves_H b n hs

theorem original_actual_entitlement (n : Nat) :
    H true (ledger true n).output.loc :=
  output_from_exact_operand true n (ledger true n) (original_execution_certified n)

theorem exact_original_source_ablation (b : Bool) (n : Nat) (op : Operation) :
    ¬ H b op.input.loc → ¬ ValidOperation b n op :=
  fun h v => h v.2.2

def N (s t : Nat) : Prop :=
  ValidOperation true t (ledger true t) ∧ s = (ledger true t).input.loc
def A (n : Nat) : Prop := H true n ∧ ∀ s, ¬ N s n
inductive Path : Nat → Nat → Prop
  | refl (n : Nat) : Path n n
  | step {a b c : Nat} : Path a b → N b c → Path a c

theorem actual_N (n : Nat) : N (n+1) n :=
  ⟨original_execution_certified n,rfl⟩

theorem no_roots (n : Nat) : ¬ A n :=
  fun h => h.2 (n+1) (actual_N n)

theorem certainly_true_right_actually_used :
    (∀ w, SuffixMatches true 1 w → truth 1 w = true) ∧
    H true 1 ∧ N 1 0 :=
  ⟨suffix_deductively_entails_content 1, original_actual_entitlement 1, actual_N 0⟩

theorem no_original_connected_root :
    ¬ ∃ a, A a ∧ Path a 1 :=
  fun ⟨a,h,_⟩ => no_roots a h

theorem actual_binding_conditional (b : Bool) :
    Admitted b → ∀ n, H b (n+1) → H b n :=
  fun _ n => law_preserves_H b n

theorem actual_field_binding_target (b : Bool) : Admitted b → H b 1 := by
  intro h
  subst b
  exact exact_H 1

theorem actual_zero_excluded (b : Bool) :
    (∀ n, ¬ H b n) → ¬ Admitted b :=
  fun no admitted => no 1 (actual_field_binding_target b admitted)
end Certain

#print axioms actual_positive_observation
#print axioms actual_word_record_exact
#print axioms full_suffix_iff
#print axioms compatible_entire_suffix
#print axioms uncertain_in_exact_direction
#print axioms denominator
#print axioms sign_positive_counts
#print axioms sign_negative_counts
#print axioms unbiased_background
#print axioms exact_record_H
#print axioms negative_profile_not_H
#print axioms negative_profile_reject
#print axioms no_same_direction_conflict
#print axioms law_sign_neutral
#print axioms actual_transport_law
#print axioms exact_operation_typed
#print axioms operation_grants
#print axioms all_actual_operations_verified
#print axioms actualExecution
#print axioms ExecutionReceipt.granted
#print axioms all_actual_operation_outputs
#print axioms original_execution_has_exact_operand
#print axioms negative_same_law_no_grant
#print axioms exact_source_ablation
#print axioms exact_actual_N
#print axioms no_original_root
#print axioms N_strict_priority
#print axioms priority_transitive
#print axioms no_return
#print axioms target_used_actually
#print axioms no_connected_original_root
#print axioms admitted_field_target_strict
#print axioms admitted_field_actual_replay
#print axioms all_zero_not_admitted
#print axioms meta_comparison_direct
#print axioms meta_arithmetic_is_right
#print axioms audit_slot_direct
#print axioms original_slot_still_not_direct
#print axioms no_audit_edge_into_original
#print axioms audit_path_stays_audit
#print axioms no_audit_path_to_original
#print axioms no_connected_root_even_with_direct_audit_slots
#print axioms Certain.suffix_deductively_entails_content
#print axioms Certain.suffix_negative_entails_rejection
#print axioms Certain.certain_positive_counts
#print axioms Certain.certain_negative_counts
#print axioms Certain.exact_H
#print axioms Certain.law_preserves_truth
#print axioms Certain.law_preserves_H
#print axioms Certain.original_execution_certified
#print axioms Certain.output_from_exact_operand
#print axioms Certain.original_actual_entitlement
#print axioms Certain.exact_original_source_ablation
#print axioms Certain.actual_N
#print axioms Certain.no_roots
#print axioms Certain.certainly_true_right_actually_used
#print axioms Certain.no_original_connected_root
#print axioms Certain.actual_binding_conditional
#print axioms Certain.actual_field_binding_target
#print axioms Certain.actual_zero_excluded
