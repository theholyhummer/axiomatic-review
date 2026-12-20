import BookProofs

namespace WaslFasl.QabliThreeD1D2Review
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneRankedSource

-- Edges stand for actual checked sources, not textual references.
inductive WorkPath {Occurrence : Type} (edge : Occurrence → Occurrence → Prop) :
    Occurrence → Occurrence → Prop where
  | step {a b} : edge a b → WorkPath edge a b
  | more {a b c} : WorkPath edge a b → edge b c → WorkPath edge a c

theorem path_rank {Occurrence : Type} {edge : Occurrence → Occurrence → Prop}
    (rank : Occurrence → Nat) (earlier : ∀ {a b}, edge a b → rank a < rank b)
    {a b : Occurrence} (p : WorkPath edge a b) : rank a < rank b := by
  induction p with
  | step h => exact earlier h
  | more _ last ih => exact Nat.lt_trans ih (earlier last)

theorem no_actual_local_cycle {Occurrence : Type} {edge : Occurrence → Occurrence → Prop}
    (rank : Occurrence → Nat) (earlier : ∀ {a b}, edge a b → rank a < rank b)
    (proofNode : Occurrence) : ¬ WorkPath edge proofNode proofNode :=
  fun path => Nat.lt_irrefl (rank proofNode) (path_rank rank earlier path)

theorem license_cannot_return_to_same_proof {Occurrence : Type}
    {edge : Occurrence → Occurrence → Prop} (rank : Occurrence → Nat)
    (earlier : ∀ {a b}, edge a b → rank a < rank b)
    {origin name use : Occurrence}
    (licensed : WorkPath edge origin name) (used : WorkPath edge name use) :
    ¬ (use = origin ∨ WorkPath edge use origin) := by
  intro returnPath
  have rise := Nat.lt_trans (path_rank rank earlier licensed) (path_rank rank earlier used)
  cases returnPath with
  | inl same => subst use; exact Nat.lt_irrefl _ rise
  | inr later => exact Nat.lt_irrefl _ (Nat.lt_trans rise (path_rank rank earlier later))

theorem no_unending_certificate_descent (bound : Nat) :
    ∀ chain : Nat → Nat, chain 0 = bound →
      (∀ i, chain (i + 1) < chain i) → False := by
  induction bound using Nat.strongRecOn with
  | ind bound previous =>
    intro chain starts step
    have smaller : chain 1 < bound := by
      rw [← starts]
      exact step 0
    exact previous (chain 1) smaller (fun i => chain (i+1)) rfl (fun i => step (i+1))

-- Only the ranked, certified local expansion is asserted to replay.
theorem named_proof_replays_at_its_own_context {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (certificates : ∀ t, RankedUse (fun x => base x ∨ inputs t x) premise result inputs output rank
        (rank t) (output t))
    (bound : Nat) (ctx : Claim → Prop) (goal : Claim)
    (proof : RankedUse (fun x => base x ∨ ctx x) premise result inputs output rank bound goal) :
    PriorProof (fun x => base x ∨ ctx x) premise result goal :=
  erase_ranked_uses_in_every_context certificates bound ctx goal proof

theorem an_unrelated_relation_admits_unending_predecessors :
    ∃ path : Nat → Nat, ∀ i, path (i+1) = path i + 1 :=
  ⟨id, fun _ => rfl⟩

#print axioms path_rank
#print axioms no_actual_local_cycle
#print axioms license_cannot_return_to_same_proof
#print axioms no_unending_certificate_descent
#print axioms named_proof_replays_at_its_own_context
#print axioms an_unrelated_relation_admits_unending_predecessors

end WaslFasl.QabliThreeD1D2Review
