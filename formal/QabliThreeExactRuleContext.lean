import BookProofs

namespace WaslFasl.QabliThreeExactRuleContext
open ArityAndErasureAudit PreliminariesOneRankedSource

-- Before the extension there are no rules. One new rule takes true to false.
def OldPremise (r : Empty) (_ : Bool) : Prop := nomatch r
def OldOutput (_ : Empty) : Bool := false
def NewInputs (_ : Unit) (c : Bool) : Prop := c = true
def NewOutput (_ : Unit) : Bool := false
def EntryRank (_ : Unit) : Nat := 0

theorem no_closed_extension_result (bound : Nat) (c : Bool)
    (p : RankedUse (fun _ => False) OldPremise OldOutput NewInputs NewOutput EntryRank bound c) :
    False := by
  induction p with
  | given h => exact h
  | inferred r _ _ => exact nomatch r
  | used t _ _ ih => exact ih true rfl

theorem closed_conservation_does_not_give_exact_local_conservation :
    (∀ bound c,
      RankedUse (fun _ => False) OldPremise OldOutput NewInputs NewOutput EntryRank bound c →
      PriorProof (fun _ => False) OldPremise OldOutput c) ∧
    RankedUse (NewInputs ()) OldPremise OldOutput NewInputs NewOutput EntryRank 1 false ∧
    ¬ PriorProof (NewInputs ()) OldPremise OldOutput false := by
  refine ⟨fun bound c p => False.elim (no_closed_extension_result bound c p), ?_, ?_⟩
  · exact .used () (Nat.zero_lt_succ 0) (fun _ h => .given h)
  · intro p
    cases p with
    | given h => exact Bool.noConfusion h
    | inferred r _ => exact nomatch r

end WaslFasl.QabliThreeExactRuleContext
