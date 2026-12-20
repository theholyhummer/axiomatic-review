import BookProofs
import QabliThreeClosingObjection

namespace WaslFasl.QabliThreeThirteenFourteenReview
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneRankedSource

/-- A genuine added consequence under the same original hypotheses contradicts
the certificates required for a starred introduction. -/
theorem added_old_consequence_refutes_ranked_certificates
    {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    {Γ : Claim → Prop} {bound : Nat} {c : Claim}
    (extended : RankedUse (fun x => base x ∨ Γ x) premise result inputs output rank bound c)
    (notOld : ¬ PriorProof (fun x => base x ∨ Γ x) premise result c) :
    ¬ (∀ t, RankedUse (fun x => base x ∨ inputs t x) premise result inputs output rank
      (rank t) (output t)) := by
  intro certified
  exact notOld ((conservativity_in_every_context certified bound Γ c).mp extended)

/-- Recover each operative role at the pre-admission rank. Roles not used do
not need to be supplied: callers select the actual index of active roles. -/
theorem active_role_warrants_precede_name
    {Claim Rule Token Role : Type}
    {base roots : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (name : Token) (claims : Role → Claim)
    (before : ∀ i, RankedUse (fun c => base c ∨ False) premise result inputs output rank
      (rank name) (claims i))
    (certified : ∀ t, RankedUse (fun c => base c ∨ inputs t c) premise result inputs output rank
      (rank t) (output t))
    (basis : ∀ c, base c → PriorProof roots premise result c) :
    (∀ i, PriorProof roots premise result (claims i)) ∧ ¬ rank name < rank name := by
  refine ⟨?_, own_token_at_own_rank_is_excluded rank name⟩
  intro i
  have old := erase_ranked_uses_in_every_context certified (rank name) (fun _ => False) (claims i) (before i)
  apply substitute_prior_base (proof := old)
  intro c hc
  cases hc with
  | inl hb => exact basis c hb
  | inr absurd => exact False.elim absurd

#print axioms added_old_consequence_refutes_ranked_certificates
#print axioms active_role_warrants_precede_name

end WaslFasl.QabliThreeThirteenFourteenReview
