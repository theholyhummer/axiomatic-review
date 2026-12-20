import BookProofs
import QabliThreeBareOpposition

namespace WaslFasl.QabliThreeFifteenSixteenReview
open WaslFasl.ArityAndErasureAudit

/-- An independence certificate that carries a proof gives the conclusion
through that proof, not by replacing it. -/
theorem carried_independent_proof
    {Claim Rule : Type} {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {c : Claim}
    {Checks : PriorProof base premise result c → Prop}
    (cert : ∃ proof, Checks proof) : PriorProof base premise result c := by
  obtain ⟨proof, _⟩ := cert
  exact proof

inductive Claim where
  | source | output | other

def starting : Claim → Prop := fun c => c = .source
def inputs : Unit → Claim → Prop := fun _ c => c = .source
def yields : Unit → Claim := fun _ => .output

/-- The valid fixed route has an actual output. Its no-self-input condition
does not make the route a proof of an unrelated target. -/
theorem independent_route_does_not_produce_another_target :
    (∀ r c, inputs r c → c ≠ yields r) ∧
    PriorProof starting inputs yields .output ∧
    ¬ PriorProof starting inputs yields .other := by
  refine ⟨?_, .inferred () (fun c hc => .given hc), ?_⟩
  · intro r c hc
    cases hc
    intro same
    cases same
  · intro proof
    cases proof with
    | given h => cases h

/-- Both exclusion and a covering disjunction are compatible with the
failure branch actually obtaining. No genuine star certificate is assumed. -/
theorem opposed_and_covered_may_still_be_failure :
    ∃ Material Failure : Prop, ¬ (Material ∧ Failure) ∧
      (Material ∨ Failure) ∧ Failure ∧ ¬ Material := by
  exact ⟨False, True, fun h => h.1, Or.inr True.intro, True.intro, fun h => h⟩

/-- Coverage yields the material when each actually selected branch
can be rejected using its warrant at the same resource. -/
theorem local_coverage_and_actual_earlier_refutations
    {Resource Branch : Type} {Material : Resource → Prop}
    {Failure Warrant : Branch → Resource → Prop}
    {r : Resource}
    (covered : Material r ∨ ∃ b, Failure b r)
    (prior : ∀ b, Failure b r → Warrant b r)
    (refute : ∀ b, Warrant b r → ¬ Failure b r) : Material r := by
  cases covered with
  | inl h => exact h
  | inr h =>
    obtain ⟨b, fails⟩ := h
    exact False.elim (refute b (prior b fails) fails)

#print axioms carried_independent_proof
#print axioms independent_route_does_not_produce_another_target
#print axioms opposed_and_covered_may_still_be_failure
#print axioms local_coverage_and_actual_earlier_refutations
end WaslFasl.QabliThreeFifteenSixteenReview
