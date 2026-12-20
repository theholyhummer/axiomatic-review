import BookProofs

namespace WaslFasl.QabliThreeElevenTwelveReview
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneRankedSource

/-- A single fixed decision rule, on the same effective inputs, cannot settle
    two settlements whose required answers differ. This says nothing about
    whether either material is true, or about finding a discriminator. -/
theorem different_settlements_require_different_inputs
    {Input Answer : Type} (decideUse : Input → Answer)
    {i j : Input} {first second : Answer}
    (answersDiffer : first ≠ second)
    (soundFirst : decideUse i = first) (soundSecond : decideUse j = second) :
    i ≠ j :=
  fun equal => answersDiffer (soundFirst.symm.trans ((congrArg decideUse equal).trans soundSecond))

/-- Fix the observed mark: any difference in sound settlement must depend
    on some other operative input. -/
theorem same_mark_requires_distinguishing_ground
    {Mark Input Answer : Type} (decideUse : Mark → Input → Answer) (mark : Mark)
    {i j : Input} {first second : Answer}
    (answersDiffer : first ≠ second)
    (soundFirst : decideUse mark i = first) (soundSecond : decideUse mark j = second) :
    i ≠ j :=
  different_settlements_require_different_inputs (decideUse mark) answersDiffer soundFirst soundSecond

/-- Implicit packages may supply a family of local old-language derivations;
    exact contextual preservation is equivalent to that family. The test
    has no hypothesis of a single formula replacing the whole package. -/
theorem implicit_package_exact_criterion {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat} :
    (∀ bound (ctx : Claim → Prop) c,
       RankedUse (fun x => base x ∨ ctx x) premise result inputs output rank bound c →
       PriorProof (fun x => base x ∨ ctx x) premise result c) ↔
    (∀ t, PriorProof (fun c => base c ∨ inputs t c) premise result (output t)) := by
  refine exact_contextual_preservation_criterion.trans ⟨?_, ?_⟩
  · intro certified t
    exact erase_ranked_uses_in_every_context certified (rank t) (inputs t) (output t) (certified t)
  · intro certified t
    exact retain_prior_in_ranked_use inputs output rank (rank t) (certified t)

theorem actual_unrecoverable_implicit_use_refutes_preservation {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat} (t : Token)
    (impossible : ¬ PriorProof (fun c => base c ∨ inputs t c) premise result (output t)) :
    ¬ (∀ bound (ctx : Claim → Prop) c,
       RankedUse (fun x => base x ∨ ctx x) premise result inputs output rank bound c →
       PriorProof (fun x => base x ∨ ctx x) premise result c) :=
  fun preserves =>
    impossible ((implicit_package_exact_criterion (rank := rank)).mp preserves t)

#print axioms different_settlements_require_different_inputs
#print axioms same_mark_requires_distinguishing_ground
#print axioms implicit_package_exact_criterion
#print axioms actual_unrecoverable_implicit_use_refutes_preservation

end WaslFasl.QabliThreeElevenTwelveReview
