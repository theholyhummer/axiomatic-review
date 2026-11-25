namespace PreliminariesOneAudit

/--
The accepted case in Section I, definition 3 is accepted as belonging to the
extension of the same rule. Merely considering a case does not supply this
premise. See document:01579, document:01591, and document:01605–01609.
-/
theorem sameRuleExcludesContrary
    {Case : Type} {enters admitted contrary : Case → Prop}
    (sameRule : ∀ k, admitted k → enters k)
    (exclusion : ∀ k, contrary k → ¬ enters k) :
    ∀ k, contrary k → ¬ admitted k := by
  intro k hContrary hAdmitted
  exact exclusion k hContrary (sameRule k hAdmitted)

/--
Section I, proposition 4. The positive assertion uses the encompassing
division and the refutation stated at document:01671 and document:01672.
The conclusion ranges only over the domain those premises govern.
-/
theorem affirmedAfterExhaustiveDivision
    {Case : Type} {domain enters contrary : Case → Prop}
    (division : ∀ k, domain k → enters k ∨ contrary k)
    (refutation : ∀ k, domain k → ¬ contrary k) :
    ∀ k, domain k → enters k := by
  intro k inDomain
  cases division k inDomain with
  | inl hEntry => exact hEntry
  | inr hContrary => exact False.elim (refutation k inDomain hContrary)

/--
The matching reductio presentation. The positive entry is already available
from the two source premises, so discharging the negation requires no appeal
to unrestricted double-negation elimination. See document:01673–01677.
-/
theorem exhaustiveDivisionWithReductio
    {Case : Type} {domain enters contrary : Case → Prop}
    (division : ∀ k, domain k → enters k ∨ contrary k)
    (refutation : ∀ k, domain k → ¬ contrary k) :
    ∀ k, domain k → (enters k ∧ (¬ enters k → False)) := by
  intro k inDomain
  have entersByDivision := affirmedAfterExhaustiveDivision division refutation k inDomain
  exact ⟨entersByDivision, fun deniesEntry => deniesEntry entersByDivision⟩

/--
The asserted evidence can be absent while the contrary is still impossible.
The assumptions model only the evidence and completeness distinctions in
document:01618; no modal frame or claim about the whole book is encoded.
-/
theorem missingEvidenceDoesNotProduceAnAdmissibleContrary :
    ∃ complete proofAvailable contraryAdmissible : Prop,
      complete ∧
      (proofAvailable → complete) ∧
      (complete → ¬ contraryAdmissible) ∧
      ¬ proofAvailable ∧
      ¬ contraryAdmissible := by
  exact ⟨True, False, False, True.intro, fun _ => True.intro,
    fun _ h => h, fun h => h, fun h => h⟩

/--
Refuting a named branch cannot substitute for proving the coverage of the
division. The model isolates the relevant inference in document:01654–01665
and its use in document:02085–02093.
-/
theorem refutationWithoutCoverageIsInsufficient :
    ¬ (∀ inDomain enters contrary : Prop, inDomain → ¬ contrary → enters) := by
  intro claimedInference
  exact claimedInference True False False True.intro (fun h => h)

/-- Each determination law rejects its own contrary. No comparison of the extensions is used. -/
theorem eachLawExcludesItsOwnContrary {Law Case : Type}
    {enters admitted contrary : Law → Case → Prop}
    (respectsLaw : ∀ law k, admitted law k → enters law k)
    (contraryExcludesEntry : ∀ law k, contrary law k → ¬ enters law k) :
    ∀ law k, contrary law k → ¬ admitted law k := by
  intro law
  exact sameRuleExcludesContrary (respectsLaw law) (contraryExcludesEntry law)

/-- The alleged witness would give the implication that section I proposition 9 rejects. -/
theorem nonentailmentRulesOutDefinitionAsWitness {Complete ExternalMatch : Prop}
    (noEntailment : ¬ (Complete → ExternalMatch))
    (definitionAsWitness : Complete → ExternalMatch) : False :=
  noEntailment definitionAsWitness

/-- A putative refutation must demonstrate a violation of the same law. -/
theorem absentBreachEvidencePrecludesRefutation {Refutes DemonstratesBreach : Prop}
    (needed : Refutes → DemonstratesBreach) (missing : ¬ DemonstratesBreach) : ¬ Refutes :=
  fun refutes => missing (needed refutes)

/-- A derivation of an old-language claim survives the elimination of the new name. -/
theorem eliminateNamePreservesOldClaim {Claim : Type}
    {oldLanguage before after : Claim → Prop}
    (eliminate : ∀ c, oldLanguage c → after c → before c)
    (claim : Claim) (old : oldLanguage claim) (derivation : after claim) :
    before claim ∧ (¬ before claim → False) := by
  have retained := eliminate claim old derivation
  exact ⟨retained, fun denied => denied retained⟩

#print axioms sameRuleExcludesContrary
#print axioms affirmedAfterExhaustiveDivision
#print axioms exhaustiveDivisionWithReductio
#print axioms missingEvidenceDoesNotProduceAnAdmissibleContrary
#print axioms refutationWithoutCoverageIsInsufficient
#print axioms eachLawExcludesItsOwnContrary
#print axioms nonentailmentRulesOutDefinitionAsWitness
#print axioms absentBreachEvidencePrecludesRefutation
#print axioms eliminateNamePreservesOldClaim

end PreliminariesOneAudit
