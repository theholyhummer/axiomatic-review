import BookProofs

namespace WaslFasl.QabliThreeSeventeenReview
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneRankedSource

inductive DisplayRef where
  | name
  | expanded (entries : List Nat)

def expandRef (entries : List Nat) : DisplayRef → List Nat
  | .name => entries
  | .expanded material => material

def refWidth : DisplayRef → Nat
  | .name => 1
  | .expanded material => material.length

/-- Explicit witness: two named references to the same fixed two-entry
material use fewer display positions, and both expand to the same material. -/
theorem repeated_reference_has_editorial_use (first second : Nat) :
    let material := [first, second]
    let short : List DisplayRef := [.name, .name]
    let long : List DisplayRef := [.expanded material, .expanded material]
    short.map (expandRef material) = long.map (expandRef material) ∧
    (short.map refWidth).sum < (long.map refWidth).sum := by
  refine ⟨rfl, ?_⟩
  change 2 < 4
  decide

/-- The shared referent can itself be the output of an actual prior proof,
not a new assertion introduced by the display name. -/
theorem named_referent_has_its_prior_proof (first second : Nat) :
    let base : List Nat → Prop := fun x => x = [first] ∨ x = [second]
    let premise : Unit → List Nat → Prop := fun _ x => base x
    let result : Unit → List Nat := fun _ => [first, second]
    PriorProof base premise result (expandRef [first, second] .name) := by
  exact .inferred () (fun _ hx => .given hx)

/-- The explicit display gain can coexist with conservative deletion
in every context. Display width supplies no rule for derivability. -/
theorem repeated_reference_and_conservative_deletion
    {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (certified : ∀ t, RankedUse (fun x => base x ∨ inputs t x) premise result inputs output rank
      (rank t) (output t)) :
    (∀ first second : Nat,
      let material := [first, second]
      let short : List DisplayRef := [.name, .name]
      let long : List DisplayRef := [.expanded material, .expanded material]
      short.map (expandRef material) = long.map (expandRef material) ∧
      (short.map refWidth).sum < (long.map refWidth).sum) ∧
    (∀ (bound : Nat) (Γ : Claim → Prop) (c : Claim),
      RankedUse (fun x => base x ∨ Γ x) premise result inputs output rank bound c ↔
      PriorProof (fun x => base x ∨ Γ x) premise result c) := by
  exact ⟨repeated_reference_has_editorial_use, conservativity_in_every_context certified⟩

#print axioms repeated_reference_has_editorial_use
#print axioms named_referent_has_its_prior_proof
#print axioms repeated_reference_and_conservative_deletion
end WaslFasl.QabliThreeSeventeenReview

