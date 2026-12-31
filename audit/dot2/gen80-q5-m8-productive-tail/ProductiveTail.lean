import Init
namespace ProductiveTail

-- Entire tail with its precise indexed domain, equivalent to all k≥n.
def Tail (P : Nat → Prop) (n : Nat) : Prop := ∀ d : Nat, P (n+d)

theorem tail_domain (P : Nat → Prop) (n : Nat) :
    Tail P n ↔ ∀ k, n ≤ k → P k := by
  constructor
  · intro h k hk
    rcases Nat.le.dest hk with ⟨d,e⟩
    exact e ▸ h d
  · intro h d
    exact h (n+d) (Nat.le_add_right n d)

-- One exact source step; the non-head branch actually consumes the
-- tail WITNESS, not merely a tag for the continuation.
def join {P : Nat → Prop} (n : Nat) (head : P n)
    (priorWitness : Tail P (n+1)) : Tail P n
  | 0 => by simpa using head
  | d+1 => by
    have h := priorWitness d
    simpa only [Nat.add_succ, Nat.succ_add] using h

-- Disjoint coverage is structural for arbitrary P, not a numerical tag.
-- These are tests of the formula schema; they are not admitted countervaluations
-- for the tautological actual P0 family below.
theorem head_alone_not_tail (n : Nat) :
    (n = n) ∧ ¬ Tail (fun k => k = n) n := by
  refine ⟨rfl, ?_⟩
  intro h
  exact Nat.succ_ne_self n (h 1)
theorem tail_alone_not_head (n : Nat) :
    Tail (fun k => n < k) (n+1) ∧ ¬ n < n := by
  refine ⟨?_, Nat.lt_irrefl n⟩
  intro d
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n+1) d)

-- Exact source trace and raw terminal point witness as ordinary data.
structure PointReceipt (P : Nat → Prop) (n d : Nat) where
  visited : List Nat
  endpoint : Nat
  endpointExact : endpoint = n+d
  rawPoint : P endpoint

-- Productive continuation unfolds solely by the remaining query offset.
-- The infinite ledger is never globally unfolded. No entitlement variable
-- occurs anywhere in this positive point-evidence construction.
def query {P : Nat → Prop} (heads : ∀ k, P k) :
    (d n : Nat) → PointReceipt P n d
  | 0, n => ⟨[n],n,rfl,heads n⟩
  | d+1, n =>
    let t := query heads d (n+1)
    ⟨n :: t.visited,t.endpoint,by
      exact t.endpointExact.trans ((Nat.succ_add n d).trans (Nat.add_succ n d).symm),t.rawPoint⟩

theorem query_trace_head {P : Nat → Prop} (heads : ∀ k, P k) (n : Nat) :
    (query heads 0 n).visited = [n] := rfl
theorem query_trace_step {P : Nat → Prop} (heads : ∀ k, P k) (n d : Nat) :
    (query heads (d+1) n).visited = n :: (query heads d (n+1)).visited := rfl
theorem query_trace_length {P : Nat → Prop} (heads : ∀ k, P k) (n d : Nat) :
    (query heads d n).visited.length = d+1 := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [query_trace_step, List.length_cons, ih (n+1)]
theorem query_endpoint {P : Nat → Prop} (heads : ∀ k, P k) (n d : Nat) :
    (query heads d n).endpoint = n+d := (query heads d n).endpointExact

def fullTail {P : Nat → Prop} (heads : ∀ k, P k) (n : Nat) : Tail P n :=
  fun d => (query heads d n).endpointExact ▸ (query heads d n).rawPoint

-- Local join yields the same extensional proof result at each branch.
-- Prop proof equality itself is not an actual provenance receipt.
theorem whole_query_agrees_with_local_join {P : Nat → Prop}
    (heads : ∀ k, P k) (n d : Nat) :
    fullTail heads n d = join n (heads n) (fullTail heads (n+1)) d :=
  Subsingleton.elim _ _

-- Native Q0 76D00A14 and 77A20004: direct witness + decisive reply
-- form a pair whose elimination gives the empty result. S varies by index;
-- no classical excluded middle or prior proposition-right is needed.
def P0 (S : Nat → Prop) (k : Nat) : Prop := ¬ (S k ∧ ¬ S k)
def rawP0 (S : Nat → Prop) (k : Nat) : P0 S k := fun x => x.2 x.1

theorem actual_native_tail (S : Nat → Prop) (n : Nat) :
    ∀ k, n ≤ k → P0 S k := (tail_domain _ n).1 (fullTail (rawP0 S) n)

-- Non-numeric positive proof-selection comparison: genuine positive
-- whole witness plus no validated contrary witness, in exactly that domain.
-- This is a proof-assessment criterion, not a definition of normative H.
structure ProofComparison (P : Nat → Prop) (n : Nat) where
  acceptedWitness : Tail P n
  noTailReply : (Tail P n → False) → False
  noPointCounterWitness : ∀ d, (P (n+d) → False) → False

def comparisonFromTotal {P : Nat → Prop} (heads : ∀ k, P k) (n : Nat) :
    ProofComparison P n :=
  let W := fullTail heads n
  ⟨W,fun reply => reply W,fun d reply => reply (W d)⟩

theorem actual_native_comparison (S : Nat → Prop) (n : Nat) :
    Nonempty (ProofComparison (P0 S) n) := ⟨comparisonFromTotal (rawP0 S) n⟩

-- Normative interfaces retained separately.  If the independently warranted
-- actual norm confers H by this whole positive witness, its computational
-- proof has no earlier H input. This is NOT a proof of that norm itself.
theorem whole_witness_can_supply_H_if_authorized {P : Nat → Prop}
    (heads : ∀ k,P k) (H : Nat → Prop)
    (actualNorm : ∀ n, ProofComparison P n → H n) (n : Nat) : H n :=
  actualNorm n (comparisonFromTotal heads n)

-- A mixed object grant with an actual earlier right is a different receipt.
structure MixedReceipt (P : Nat → Prop) (H : Nat → Prop) (n : Nat) where
  rawHead : P n
  actualTailProof : Tail P (n+1)
  actualTailRight : H (n+1)
  validNormativeLaw : P n → Tail P (n+1) → H (n+1) → H n

def MixedReceipt.granted {P : Nat → Prop} {H : Nat → Prop} {n : Nat}
    (r : MixedReceipt P H n) : H n := r.validNormativeLaw r.rawHead r.actualTailProof r.actualTailRight

def MixedReceipt.content {P : Nat → Prop} {H : Nat → Prop} {n : Nat}
    (r : MixedReceipt P H n) : Tail P n := join n r.rawHead r.actualTailProof

theorem lost_tail_right_prevents_mixed_receipt {P : Nat → Prop} {H : Nat → Prop}
    (n : Nat) (noRight : ¬ H (n+1)) : ¬ Nonempty (MixedReceipt P H n) := by
  intro r
  rcases r with ⟨m⟩
  exact noRight m.actualTailRight

-- Precise type-level separation: the same genuine content witness from
-- the productive ledger is available even when the prior-right field
-- is absent. H here is a formal parameter; this is NOT an epistemic field
-- asserting any actual no-right valuation is admissible.
theorem complete_productivity_does_not_fill_missing_normative_operand
    {P : Nat → Prop} (heads : ∀ k,P k) (H : Nat → Prop) (n : Nat)
    (noRight : ¬ H (n+1)) : Tail P n ∧ ¬ Nonempty (MixedReceipt P H n) :=
  ⟨fullTail heads n,lost_tail_right_prevents_mixed_receipt n noRight⟩

-- A formal structure preserving the exact local predecessor at every n
-- could be assembled once actual H and the normative law are independently
-- supplied; the point-query receipt alone does not supply those fields.
def conditionalMixed {P : Nat → Prop} (heads : ∀ k,P k) (H : Nat → Prop)
    (actualPrior : ∀ k,H k)
    (law : ∀ k,P k → Tail P (k+1) → H (k+1) → H k)
    (n : Nat) : MixedReceipt P H n :=
  ⟨heads n,fullTail heads (n+1),actualPrior (n+1),law n⟩

end ProductiveTail

#print axioms ProductiveTail.tail_domain
#print axioms ProductiveTail.join
#print axioms ProductiveTail.head_alone_not_tail
#print axioms ProductiveTail.tail_alone_not_head
#print axioms ProductiveTail.query
#print axioms ProductiveTail.query_trace_head
#print axioms ProductiveTail.query_trace_step
#print axioms ProductiveTail.query_trace_length
#print axioms ProductiveTail.query_endpoint
#print axioms ProductiveTail.fullTail
#print axioms ProductiveTail.whole_query_agrees_with_local_join
#print axioms ProductiveTail.rawP0
#print axioms ProductiveTail.actual_native_tail
#print axioms ProductiveTail.comparisonFromTotal
#print axioms ProductiveTail.actual_native_comparison
#print axioms ProductiveTail.whole_witness_can_supply_H_if_authorized
#print axioms ProductiveTail.MixedReceipt.granted
#print axioms ProductiveTail.MixedReceipt.content
#print axioms ProductiveTail.lost_tail_right_prevents_mixed_receipt
#print axioms ProductiveTail.complete_productivity_does_not_fill_missing_normative_operand
#print axioms ProductiveTail.conditionalMixed
