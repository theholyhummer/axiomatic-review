namespace WaslFasl.EthicsPracticalConnections

/-- Every licensed route to evidence has been exhausted.  The conclusion is
epistemic only: no entitlement to the target judgment follows. -/
theorem other_mind_evidence_route_exhaustion
    {Direct Rational Sensory Evidence : Prop}
    (exhaust : Evidence → Direct ∨ Rational ∨ Sensory)
    (noDirect : ¬ Direct) (noRational : ¬ Rational) (noSensory : ¬ Sensory) :
    ¬ Evidence := by
  intro h
  rcases exhaust h with hd | hr | hs
  · exact noDirect hd
  · exact noRational hr
  · exact noSensory hs

/-- A mixed route cannot escape an exhaustive trichotomy merely by combining
components.  If each component is unavailable, every disjunctive mixture is unavailable. -/
theorem mixed_route_closure
    {A B C : Prop} (na : ¬ A) (nb : ¬ B) (nc : ¬ C) :
    ¬ (A ∨ B ∨ C) := by
  intro h
  rcases h with ha | hb | hc
  · exact na ha
  · exact nb hb
  · exact nc hc

/-- Epistemic failure alone is compatible with ontic truth.  This is the
countermodel blocking a bridge-free inference from non-knowledge to non-existence. -/
theorem epistemic_failure_is_compatible_with_ontic_truth :
    ∃ EpistemicallyEstablished OnticallyTrue : Prop,
      (¬ EpistemicallyEstablished) ∧ OnticallyTrue := by
  refine ⟨False, True, ?_⟩
  exact ⟨(fun h => h.elim), True.intro⟩

/-- The converse ontic valuation is also compatible with the same epistemic
failure, exhibiting two ontic expansions of one epistemic state. -/
theorem epistemic_failure_is_compatible_with_ontic_falsity :
    ∃ EpistemicallyEstablished OnticallyTrue : Prop,
      (¬ EpistemicallyEstablished) ∧ (¬ OnticallyTrue) := by
  refine ⟨False, False, ?_⟩
  exact ⟨(fun h => h.elim), (fun h => h.elim)⟩

/-- Once the explicitly added exhaustiveness bridge is supplied, epistemic
failure can yield ontic negation.  The bridge is a separate premise. -/
theorem ontic_negation_from_explicit_exhaustiveness_bridge
    {EpistemicallyEstablished OnticallyTrue : Prop}
    (bridge : OnticallyTrue → EpistemicallyEstablished)
    (notEstablished : ¬ EpistemicallyEstablished) :
    ¬ OnticallyTrue := by
  intro hOntic
  exact notEstablished (bridge hOntic)

/-- The external-world claim is logically independent of the other-mind claim:
one may keep an external existent while denying another mind. -/
theorem external_reality_is_compatible_with_no_other_mind :
    ∃ ExternalReality OtherMind : Prop,
      ExternalReality ∧ ¬ OtherMind := by
  refine ⟨True, False, ?_⟩
  exact ⟨True.intro, (fun h => h.elim)⟩

/-- A descriptive theory can be expanded with an empty obligation predicate
without changing any descriptive truth. -/
theorem description_is_compatible_with_no_norm :
    ∃ Descriptive Normative : Prop, Descriptive ∧ ¬ Normative := by
  refine ⟨True, False, ?_⟩
  exact ⟨True.intro, (fun h => h.elim)⟩

/-- The same descriptive truth can be paired with a normative truth.  Together
with the previous theorem this exhibits the model-theoretic independence used
for the is/ought separation. -/
theorem description_is_compatible_with_norm :
    ∃ Descriptive Normative : Prop, Descriptive ∧ Normative := by
  refine ⟨True, True, ?_⟩
  exact ⟨True.intro, True.intro⟩

/-- A normative conclusion follows only after an explicit normative bridge is
added; the bridge is not hidden in the descriptive premise. -/
theorem normative_conclusion_uses_bridge
    {Descriptive Normative : Prop}
    (description : Descriptive)
    (bridge : Descriptive → Normative) :
    Normative :=
  bridge description

/-- Universalizability by itself is compatible with absence of obligation. -/
theorem universalizable_is_compatible_with_no_obligation :
    ∃ Universalizable Obligatory : Prop,
      Universalizable ∧ ¬ Obligatory := by
  refine ⟨True, False, ?_⟩
  exact ⟨True.intro, (fun h => h.elim)⟩

/-- Legal validity by itself is compatible with absence of moral obligation. -/
theorem legal_validity_is_compatible_with_no_moral_obligation :
    ∃ LegallyRequired MorallyObligatory : Prop,
      LegallyRequired ∧ ¬ MorallyObligatory := by
  refine ⟨True, False, ?_⟩
  exact ⟨True.intro, (fun h => h.elim)⟩

/-- Practical usefulness and representational truth are independent without a
further rule connecting them. -/
theorem usefulness_is_compatible_with_falsity :
    ∃ Useful TrueRepresentation : Prop,
      Useful ∧ ¬ TrueRepresentation := by
  refine ⟨True, False, ?_⟩
  exact ⟨True.intro, (fun h => h.elim)⟩

/-- A policy may condition action on an appearance without asserting that the
appearance is a true representation of an external state. -/
theorem policy_can_use_appearance_without_truth_bridge
    {Appearance Goal Action : Prop}
    (policy : Appearance → Goal → Action) :
    Appearance → Goal → Action := by
  intro hA hG
  exact policy hA hG

/-- Instrumental ranking is conditional on an adopted end and therefore does
not by itself generate an unconditional moral obligation. -/
theorem instrumental_ranking_is_conditional
    {Goal Means : Prop}
    (policy : Goal → Means) :
    Goal → Means :=
  policy

/-- A self-interest policy can be adopted as a practical rule while the moral
obligation predicate remains false. -/
theorem self_interest_policy_without_moral_obligation :
    ∃ SelfInterestPolicy MorallyObligatory : Prop,
      SelfInterestPolicy ∧ ¬ MorallyObligatory := by
  refine ⟨True, False, ?_⟩
  exact ⟨True.intro, (fun h => h.elim)⟩

/-- Other agents' apparent interests may enter an instrumental policy without
becoming terminal moral values. -/
theorem instrumental_consideration_of_others_without_terminal_value :
    ∃ InstrumentallyConsidered TerminalMoralValue : Prop,
      InstrumentallyConsidered ∧ ¬ TerminalMoralValue := by
  refine ⟨True, False, ?_⟩
  exact ⟨True.intro, (fun h => h.elim)⟩

end WaslFasl.EthicsPracticalConnections
