import Init
namespace NativeP0Trace
universe u

-- Native Q0 77A20003–04, 76D00A14: applying the decisive refuter
-- to its very witness; not a derivation of normative ought from truth.
def P0 (W : Type u) : Prop := ¬(Nonempty W ∧ (W → False))
theorem raw_P0 (W : Type u) : P0 W := by
  intro both
  rcases both with ⟨⟨w⟩,r⟩
  exact r w

structure Comparison where
  forward : Prop
  reverse : Prop
def Right (c : Comparison) : Prop := c.forward ∧ ¬c.reverse

-- Calibration is the actual native normative comparison proved/used
-- for P0 in the book, separately from the raw proof-object. The
-- parameter does not encode a past granting occurrence or a root.
structure RawNorm (W : Type u) where
  object : P0 W
  compare : Comparison
  forward : compare.forward
  noReverse : ¬compare.reverse

variable {W : Type u} (raw : RawNorm W)
theorem raw_comparison : Right raw.compare := ⟨raw.forward,raw.noReverse⟩

def jointCriterion (a b : Comparison) : Comparison :=
  ⟨a.forward ∧ b.forward,a.reverse ∨ b.reverse⟩

theorem both_strict_iff_joint_strict (a b : Comparison) :
    Right (jointCriterion a b) ↔ Right a ∧ Right b :=
  ⟨fun h=>⟨⟨h.1.1,fun v=>h.2 (Or.inl v)⟩,⟨h.1.2,fun v=>h.2 (Or.inr v)⟩⟩,
    fun h=>⟨⟨h.1.1,h.2.1⟩,fun v=>v.elim h.1.2 h.2.2⟩⟩

theorem joint_law (prior : Right raw.compare) :
    Right (jointCriterion raw.compare raw.compare) :=
  (both_strict_iff_joint_strict _ _).2 ⟨raw_comparison raw,prior⟩

-- Occurrence identity and original term are DATA, while a separate
-- actual execution of that term is the role/provenance certificate.
inductive Occ | direct | chain (n : Nat) deriving DecidableEq
inductive Term | raw | mixed (source : Occ) deriving DecidableEq

structure Datum (o : Occ) where
  content : P0 W
  compareWitness : Right raw.compare
  originalTerm : Term

-- Actual joint operation. Its output proof consumes the prior RIGHT:
-- joint forward relies on raw and prior, exclusion of reversal
-- on both; projection uses the prior forward/actual raw no-reverse.
-- No occurrence of a direct H token is its argument.
def mixedOutput (n : Nat) (prior : Datum raw (.chain (n+1))) : Datum raw (.chain n) :=
  let j := joint_law raw prior.compareWitness
  ⟨raw.object,⟨j.1.2,fun v=>j.2 (Or.inl v)⟩,.mixed (.chain (n+1))⟩

-- A proof-relevant executed application, indexed by exact source and
-- output data. The constructor evaluates the material/rule, rather
-- than requiring a proposition that the result could be obtained.
inductive Execution (n : Nat) : Datum raw (.chain (n+1)) → Datum raw (.chain n) → Type
| performed (source : Datum raw (.chain (n+1))) :
    Execution n source (mixedOutput raw n source)

-- Complete simultaneous original actual history. Independent proof
-- construction records the data and verifies EVERY local concrete
-- execution directly on its exact preceding output. Each execution
-- field is a value of the executed-application TYPE.
structure History where
  outputs : (n : Nat) → Datum raw (.chain n)
  executed : ∀ n,Execution raw n (outputs (n+1)) (outputs n)

-- These are semantic output data, NOT grant occurrences created by
-- their construction. Actualness is certified by executed below,
-- and source material is directly the previous history output.
def data (n : Nat) : Datum raw (.chain n) :=
  ⟨raw.object,raw_comparison raw,.mixed (.chain (n+1))⟩

def history : History raw :=
  { outputs := data raw,
    executed := fun n=>Execution.performed (data raw (n+1)) }

-- Executed original term against actual source-output environment.
-- This evaluator must fetch the exact prior original output; a
-- removed source lookup defeats result, not just its label.
def run (lookup : (n : Nat) → Option (Datum raw (.chain n))) (n : Nat) :
    Option (Datum raw (.chain n)) :=
  match lookup (n+1) with
  | none => none
  | some prior => some (mixedOutput raw n prior)

def actualLookup (n : Nat) : Option (Datum raw (.chain n)) :=
  some ((history raw).outputs n)

theorem original_actual_execution (n : Nat) :
    Nonempty (Execution raw n ((history raw).outputs (n+1)) ((history raw).outputs n)) :=
  ⟨(history raw).executed n⟩

theorem run_uses_actual_previous_output (n : Nat) :
    actualLookup raw (n+1) = some ((history raw).outputs (n+1)) := rfl
theorem run_actual_output (n : Nat) :
    run raw (actualLookup raw) n = some ((history raw).outputs n) := rfl
theorem actual_earlier_comparison_own_witness (n : Nat) :
    Right raw.compare := ((history raw).outputs (n+1)).compareWitness

theorem withdrawal_kills_run (lookup : (n : Nat) → Option (Datum raw (.chain n)))
    (n : Nat) (missing : lookup (n+1) = none) :
    run raw lookup n = none := by
  unfold run; rw [missing]

-- The genuine original direct P0 grant is separate. Its rights are
-- not read by any of the executed mixed terms.
structure DirectGrant where
  witness : Datum raw .direct
  term : witness.originalTerm = Term.raw
def directGrant : DirectGrant raw :=
  ⟨⟨raw.object,raw_comparison raw,.raw⟩,rfl⟩

-- Actual H contains both the independently warranted comparative
-- result and the actual original execution witness (direct or mixed).
-- In particular raw data alone do not instantiate an actual transfer H.
def H (o : Occ) : Prop :=
  match o with
  | .direct => Nonempty (DirectGrant raw) ∧ Right raw.compare
  | .chain n =>
      Nonempty (Execution raw n ((history raw).outputs (n+1)) ((history raw).outputs n)) ∧
      Right raw.compare

theorem actual_H (o : Occ) : H raw o := by
  cases o with
  | direct => exact ⟨⟨directGrant raw⟩,(directGrant raw).witness.compareWitness⟩
  | chain n => exact ⟨original_actual_execution raw n,((history raw).outputs n).compareWitness⟩

-- The actual binding applications are concretely witnessed, not
-- inferred from permitted formulas or tags. Their exact comparative
-- result is available from the application which occurred.
def Binding (o : Occ) : Prop :=
  match o with
  | .direct => ∃ d : DirectGrant raw,d = directGrant raw ∧ Right raw.compare
  | .chain n =>
      Nonempty (Execution raw n ((history raw).outputs (n+1)) ((history raw).outputs n)) ∧
      (run raw (actualLookup raw) n = some ((history raw).outputs n)) ∧
      Right raw.compare

theorem actual_binding (o : Occ) : Binding raw o := by
  cases o with
  | direct => exact ⟨directGrant raw,rfl,(directGrant raw).witness.compareWitness⟩
  | chain n => exact ⟨original_actual_execution raw n,run_actual_output raw n,((history raw).outputs n).compareWitness⟩
theorem M1_binding_implies_H (o : Occ) (b : Binding raw o) : H raw o := by
  cases o with
  | direct => rcases b with ⟨d,_,r⟩; exact ⟨⟨d⟩,r⟩
  | chain n => exact ⟨b.1,b.2.2⟩

-- Source role is now an actual executed mixed term with a lookup
-- of the exact earlier ORIGINAL output. Both endpoint actual H
-- witnesses are certified from their own actual execution receipts.
def ActualWork (s t : Occ) : Prop :=
  match t with
  | .direct => False
  | .chain n =>
    s = .chain (n+1) ∧
    Nonempty (Execution raw n ((history raw).outputs (n+1)) ((history raw).outputs n)) ∧
    (actualLookup raw (n+1) = some ((history raw).outputs (n+1))) ∧
    run raw (actualLookup raw) n = some ((history raw).outputs n)
def N (s t : Occ) : Prop := H raw s ∧ H raw t ∧ ActualWork raw s t

theorem N_endpoints {s t : Occ} (e : N raw s t) : H raw s ∧ H raw t := ⟨e.1,e.2.1⟩
theorem actual_N_chain (n : Nat) : N raw (.chain (n+1)) (.chain n) :=
  ⟨actual_H raw _,actual_H raw _,rfl,original_actual_execution raw n,
    run_uses_actual_previous_output raw n,run_actual_output raw n⟩
theorem no_N_from_direct (o : Occ) : ¬N raw .direct o := by
  cases o with
  | direct => intro e; exact e.2.2
  | chain n => intro e; have impossible := e.2.2.1; cases impossible
theorem no_N_to_direct (o : Occ) : ¬N raw o .direct := fun e=>e.2.2

theorem no_same_actual_output_on_source_withdrawal
    (lookup : (n : Nat) → Option (Datum raw (.chain n))) (n : Nat)
    (missing : lookup (n+1) = none) :
    ¬run raw lookup n = some ((history raw).outputs n) := by
  rw [withdrawal_kills_run raw lookup n missing]
  intro impossible; cases impossible

theorem direct_other_right_survives_withdrawal
    (lookup : (n : Nat) → Option (Datum raw (.chain n))) (n : Nat)
    (missing : lookup (n+1) = none) :
    H raw .direct ∧ ¬run raw lookup n = some ((history raw).outputs n) :=
  ⟨actual_H raw _,no_same_actual_output_on_source_withdrawal raw lookup n missing⟩

inductive Path : Occ → Occ → Prop
| refl (o : Occ) : Path o o
| cons {s t u : Occ} : N raw s t → Path t u → Path s u

def A (o : Occ) : Prop := H raw o ∧ ∀ s,¬N raw s o
def B (o : Occ) : Prop := ∃ r,A raw r ∧ Path raw r o
def Used (o : Occ) : Prop := ∃ t,Binding raw t ∧ N raw o t

theorem A_direct : A raw .direct := ⟨actual_H raw _,no_N_to_direct raw⟩
theorem not_A_chain (n : Nat) : ¬A raw (.chain n) := fun a=>a.2 _ (actual_N_chain raw n)
theorem only_A_direct {o : Occ} (a : A raw o) : o = .direct := by
  cases o with
  | direct => rfl
  | chain n => exact False.elim (not_A_chain raw n a)

theorem path_direct_only {o : Occ} (p : Path raw .direct o) : o = .direct := by
  cases p with
  | refl => rfl
  | cons e _ => exact False.elim (no_N_from_direct raw _ e)

theorem no_connected_A (n : Nat) : ¬B raw (.chain n) := by
  intro b
  rcases b with ⟨r,a,p⟩
  have eq := only_A_direct raw a
  subst r
  have impossible := path_direct_only raw p
  cases impossible

theorem used_chain (n : Nat) : Used raw (.chain (n+1)) :=
  ⟨.chain n,actual_binding raw _,actual_N_chain raw n⟩

theorem native_calibrated_title_counterinterpretation :
    ∃ t,H raw t ∧ Used raw t ∧ ¬B raw t :=
  ⟨.chain 1,actual_H raw _,used_chain raw 0,no_connected_A raw 1⟩

-- Actual profile criterion is tied to the SAME verified normative
-- comparison of raw P0. This is role/evidence calibration, not bare
-- logical conditionals of H. Does not create an actual new grant.
def Calibration (v : Occ → Prop) : Prop :=
  ∀ n,v (.chain n) ↔ Right raw.compare
def DirectPreserved (v : Occ → Prop) : Prop := v .direct
def LawsPreserved (v : Occ → Prop) : Prop :=
  ∀ n,v (.chain (n+1)) → v (.chain n)
def Eligible (v : Occ → Prop) : Prop :=
  Calibration raw v ∧ DirectPreserved v ∧ LawsPreserved v

theorem actual_profile_eligible : Eligible raw (H raw) :=
  ⟨fun n=>⟨fun h=>h.2,fun h=>⟨original_actual_execution raw n,h⟩⟩,
    actual_H raw .direct,fun n _=>actual_H raw (.chain n)⟩

theorem M1_preserved_all_eligible (v : Occ → Prop) (e : Eligible raw v) (o : Occ) : v o := by
  cases o with
  | direct => exact e.2.1
  | chain n => exact (e.1 n).2 (((history raw).outputs n).compareWitness)

def zeroChain (o : Occ) : Prop :=
  match o with
  | .direct => True
  | .chain _ => False
theorem zero_chain_preserves_laws : DirectPreserved zeroChain ∧ LawsPreserved zeroChain :=
  ⟨True.intro,fun _ h=>h⟩

theorem zero_chain_exact_B (o : Occ) : zeroChain o ↔ B raw o := by
  cases o with
  | direct => exact ⟨fun _=>⟨.direct,A_direct raw,Path.refl _⟩,fun _=>True.intro⟩
  | chain n => exact ⟨fun h=>False.elim h,fun b=>False.elim (no_connected_A raw n b)⟩

theorem zero_chain_not_calibrated : ¬Calibration raw zeroChain :=
  fun e=>(e 0).2 (raw_comparison raw)
theorem zero_chain_not_eligible : ¬Eligible raw zeroChain :=
  fun e=>zero_chain_not_calibrated raw e.1


-- The SAME raw normative comparison in the actual mixed respect is
-- idempotent under the explicit joint-law criterion. The meta-check
-- of its strictness does not itself perform the original application,
-- and does not assume any H occurrence for its proof.
theorem joint_same_comparison_forward (c : Comparison) :
    (jointCriterion c c).forward ↔ c.forward :=
  ⟨fun h=>h.1,fun h=>⟨h,h⟩⟩
theorem joint_same_comparison_reverse (c : Comparison) :
    (jointCriterion c c).reverse ↔ c.reverse :=
  ⟨fun h=>h.elim id id,Or.inl⟩
theorem actual_mixed_comparison_meta_positive :
    Right (jointCriterion raw.compare raw.compare) :=
  (both_strict_iff_joint_strict _ _).2 ⟨raw_comparison raw,raw_comparison raw⟩

-- IMPORTANT calibration limit: if valuation of the right at an
-- ORIGINAL mixed slot tracks the execution of THAT grant in the
-- alternative material profile, raw normative positivity alone does
-- NOT entail that slot's positive value after removing prior input.
-- This is distinct from the actual verified positive history and from
-- the separate available direct grant.
def ReceiptProfileH (lookup : (n : Nat) → Option (Datum raw (.chain n))) (n : Nat) : Prop :=
  ∃ output,run raw lookup n = some output ∧ Right raw.compare

theorem actual_receipt_profile_positive (n : Nat) :
    ReceiptProfileH raw (actualLookup raw) n :=
  ⟨(history raw).outputs n,run_actual_output raw n,actual_earlier_comparison_own_witness raw n⟩

theorem raw_norm_positive_but_same_slot_can_fail_when_source_withdrawn
    (lookup : (n : Nat) → Option (Datum raw (.chain n))) (n : Nat)
    (missing : lookup (n+1) = none) :
    Right raw.compare ∧ ¬ReceiptProfileH raw lookup n := by
  refine ⟨raw_comparison raw,?_⟩
  intro h
  rcases h with ⟨output,ran,_⟩
  rw [withdrawal_kills_run raw lookup n missing] at ran
  cases ran

def emptyChainLookup (n : Nat) : Option (Datum raw (.chain n)) := none

theorem raw_positive_does_not_impose_receipt_profile_calibration :
    Right raw.compare ∧ ∀ n,¬ReceiptProfileH raw (emptyChainLookup raw) n :=
  ⟨raw_comparison raw,fun n=>(raw_norm_positive_but_same_slot_can_fail_when_source_withdrawn raw _ n rfl).2⟩

end NativeP0Trace

#print axioms NativeP0Trace.raw_P0
#print axioms NativeP0Trace.raw_comparison
#print axioms NativeP0Trace.both_strict_iff_joint_strict
#print axioms NativeP0Trace.joint_law
#print axioms NativeP0Trace.original_actual_execution
#print axioms NativeP0Trace.run_uses_actual_previous_output
#print axioms NativeP0Trace.run_actual_output
#print axioms NativeP0Trace.actual_earlier_comparison_own_witness
#print axioms NativeP0Trace.withdrawal_kills_run
#print axioms NativeP0Trace.actual_H
#print axioms NativeP0Trace.actual_binding
#print axioms NativeP0Trace.M1_binding_implies_H
#print axioms NativeP0Trace.N_endpoints
#print axioms NativeP0Trace.actual_N_chain
#print axioms NativeP0Trace.no_N_from_direct
#print axioms NativeP0Trace.no_N_to_direct
#print axioms NativeP0Trace.no_same_actual_output_on_source_withdrawal
#print axioms NativeP0Trace.direct_other_right_survives_withdrawal
#print axioms NativeP0Trace.A_direct
#print axioms NativeP0Trace.not_A_chain
#print axioms NativeP0Trace.only_A_direct
#print axioms NativeP0Trace.path_direct_only
#print axioms NativeP0Trace.no_connected_A
#print axioms NativeP0Trace.used_chain
#print axioms NativeP0Trace.native_calibrated_title_counterinterpretation
#print axioms NativeP0Trace.actual_profile_eligible
#print axioms NativeP0Trace.M1_preserved_all_eligible
#print axioms NativeP0Trace.zero_chain_preserves_laws
#print axioms NativeP0Trace.zero_chain_exact_B
#print axioms NativeP0Trace.zero_chain_not_calibrated
#print axioms NativeP0Trace.zero_chain_not_eligible

#print axioms NativeP0Trace.joint_same_comparison_forward
#print axioms NativeP0Trace.joint_same_comparison_reverse
#print axioms NativeP0Trace.actual_mixed_comparison_meta_positive
#print axioms NativeP0Trace.actual_receipt_profile_positive
#print axioms NativeP0Trace.raw_norm_positive_but_same_slot_can_fail_when_source_withdrawn
#print axioms NativeP0Trace.raw_positive_does_not_impose_receipt_profile_calibration
