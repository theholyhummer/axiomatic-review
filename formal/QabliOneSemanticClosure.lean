import BookProofs

namespace WaslFasl.QabliOneSemanticClosure

open WaslFasl.PreliminariesOneRankedSource
open WaslFasl.PreliminariesOneMaterialWitnesses
open WaslFasl.PreliminariesOneExactEvidence

/-- The current name cannot be used as an earlier name at its own rank.
This is the rank-theoretic core of the author's "previous language" boundary. -/
theorem previous_language_excludes_own_name {Token : Type}
    (rank : Token → Nat) (t : Token) : ¬ rank t < rank t :=
  own_token_at_own_rank_is_excluded rank t

/-- Every use below the current introduction rank expands to the previous
calculus using certificates that are themselves strictly earlier. -/
theorem erase_strictly_earlier_author {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat} :
    ∀ bound,
      (∀ t, rank t < bound → RankedUse (fun c => base c ∨ inputs t c)
        premise result inputs output rank (rank t) (output t)) →
      ∀ (ctx : Claim → Prop) c,
        RankedUse (fun x => base x ∨ ctx x)
          premise result inputs output rank bound c →
        WaslFasl.ArityAndErasureAudit.PriorProof
          (fun x => base x ∨ ctx x) premise result c := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound previous =>
    intro certificates ctx c proof
    induction proof with
    | given h => exact .given h
    | inferred r _ ih => exact .inferred r ih
    | used t earlier _ ih =>
      have prior := previous (rank t) earlier
        (fun u hu => certificates u (Nat.lt_trans hu earlier))
        (inputs t) (output t) (certificates t earlier)
      apply substitute_prior_base (proof := prior)
      intro x h
      cases h with
      | inl hb => exact .given (Or.inl hb)
      | inr hi => exact ih x hi

/-- All eight boundary materials used by Qabli One are theorems of the
previous calculus; none is inserted as an unproved object-level axiom. -/
theorem all_eight_boundaries :
    ExpandedMaterial .language ∧
    ExpandedMaterial .material ∧
    ExpandedMaterial .coverage ∧
    ExpandedMaterial .failure ∧
    ExpandedMaterial .independence ∧
    ExpandedMaterial .deletion ∧
    ExpandedMaterial .preservation ∧
    ExpandedMaterial .star := by
  constructor
  · exact expanded_material_proof .language
  constructor
  · exact expanded_material_proof .material
  constructor
  · exact expanded_material_proof .coverage
  constructor
  · exact expanded_material_proof .failure
  constructor
  · exact expanded_material_proof .independence
  constructor
  · exact expanded_material_proof .deletion
  constructor
  · exact expanded_material_proof .preservation
  · exact expanded_material_proof .star

/-- The author's material boundary: a nullary named output backed by the
actual local derivation certificates is already derivable before its name. -/
theorem material_is_prior
    (k : EarlierCalculus) (cert : LocalDerivations k)
    (t : k.Token) (nullary : ∀ c, ¬ k.inputs t c) :
    old k k.base (k.output t) :=
  nullary_material_is_established cert t nullary

/-- The author's coverage boundary is exactly an independently supplied
exhaustive partition; refuting all failure branches yields the positive case. -/
theorem coverage_and_refutation_yield_material {Case Branch : Type}
    {domain law : Case → Prop} {failure : Branch → Case → Prop}
    (coverage : ∀ x, domain x → law x ∨ ∃ b, failure b x)
    (refute : ∀ b x, domain x → failure b x → False) :
    ∀ x, domain x → law x :=
  coverage_and_all_refutations_give_material coverage refute

/-- A failure witness is fixed by violation of an independently necessary
condition of the material, not by the mere label "opposite of T". -/
theorem failure_is_prior_condition_violation {Case Condition : Type}
    {law : Case → Prop} {condition : Condition → Case → Prop}
    (necessity : ∀ x, law x → ∀ k, condition k x)
    (x : Case) (k : Condition) (violation : ¬ condition k x) : ¬ law x :=
  actual_failure_of_condition necessity x k violation

/-- Deletion is actual proof expansion: every strictly earlier named use is
replaced by its certificate, in the same local context. -/
theorem deletion_is_contextual_expansion {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat} (bound : Nat)
    (certificates : ∀ t, rank t < bound →
      RankedUse (fun c => base c ∨ inputs t c)
        premise result inputs output rank (rank t) (output t)) :
    ∀ (ctx : Claim → Prop) c,
      RankedUse (fun x => base x ∨ ctx x)
        premise result inputs output rank bound c →
      WaslFasl.ArityAndErasureAudit.PriorProof (fun x => base x ∨ ctx x) premise result c :=
  erase_strictly_earlier_author bound certificates

/-- D3 is witnessed on the actual eight proofs: each is clean, has no open
use of its own target, and recovers its material. -/
theorem d3_no_boundary_is_assumed (target : Prop) :
    ∀ kind, Clean (actualEight target kind) ∧
      ¬ OpenUse (actualEight target kind) ∧ ExpandedMaterial kind :=
  d3_actual_eight_have_no_open_assumption target

#print axioms previous_language_excludes_own_name
#print axioms erase_strictly_earlier_author
#print axioms all_eight_boundaries
#print axioms material_is_prior
#print axioms coverage_and_refutation_yield_material
#print axioms failure_is_prior_condition_violation
#print axioms deletion_is_contextual_expansion
#print axioms d3_no_boundary_is_assumed

end WaslFasl.QabliOneSemanticClosure
