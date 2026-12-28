namespace W20LocalPrimacy
/-- The author defines primacy in a given function by indispensable condition of that function. -/
def PrimeIn (condition function : Prop) : Prop := function → condition
/-- Particularity is stipulated in def.6, hecceity in def.14. -/
theorem particularRequiresLocalPrimacy
    (specific hecceity : Prop) (def6_def14 : specific → hecceity) :
    PrimeIn hecceity specific := def6_def14
/-- Actualization is stipulated in def.7, actuality in def.15. -/
theorem actualizationRequiresLocalPrimacy
    (actualizing actuality : Prop) (def7_def15 : actualizing → actuality) :
    PrimeIn actuality actualizing := def7_def15
/-- Each local primacy may hold without either strict priority between functions. -/
theorem localPrimacyNotMutualStrictPriority :
    ∃ (spec act h a : Prop) (before : Bool → Bool → Prop),
      spec ∧ act ∧ PrimeIn h spec ∧ PrimeIn a act ∧
      ¬ before true false ∧ ¬ before false true := by
  refine ⟨True,True,True,True,(fun _ _ => False), ?_⟩
  exact ⟨True.intro,True.intro,(fun h => h),(fun h => h),(fun f => f),(fun f => f)⟩
end W20LocalPrimacy
#print axioms W20LocalPrimacy.particularRequiresLocalPrimacy
#print axioms W20LocalPrimacy.actualizationRequiresLocalPrimacy
#print axioms W20LocalPrimacy.localPrimacyNotMutualStrictPriority

/- actual Lean4.19 --stdin --trust=0 result:
'W20LocalPrimacy.particularRequiresLocalPrimacy' does not depend on any axioms
'W20LocalPrimacy.actualizationRequiresLocalPrimacy' does not depend on any axioms
'W20LocalPrimacy.localPrimacyNotMutualStrictPriority' does not depend on any axioms
-/
