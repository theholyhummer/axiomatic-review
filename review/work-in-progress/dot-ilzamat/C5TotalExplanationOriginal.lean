namespace C5
-- Exact contradiction is universal strict external predecessor plus
-- well-foundedness of the explanatory ordering on a nonempty domain.
theorem noUniversalPredecessor {α : Type} (r : α → α → Prop)
    (wf : WellFounded r) (allPred : ∀ a, ∃ b, r b a) (a : α) : False :=
  wf.induction a (fun x ih =>
    let ⟨y,h⟩ := allPred x
    ih y h)
theorem firstGroundCannotHavePredecessor {α : Type} (r : α → α → Prop)
  (a : α) (minimal : ∀ b, ¬ r b a) (p : ∃ b, r b a) : False := by
  obtain ⟨b,h⟩ := p
  exact minimal b h
-- Sufficiency of a cause for a particular outcome is compatible with
-- contingent occurrence and a primitive or structural determination.
structure World where
  cause : Bool
  output : Bool
  deriving DecidableEq
def full (w : World) : Prop := w.cause = w.output
def actual : World := ⟨true,true⟩
def counter : World := ⟨false,false⟩
theorem sufficiency (w : World) (h : full w) (hc : w.cause = true) :
    w.output = true := h.symm.trans hc
theorem particularSufficiencyConsistent : full actual ∧ actual.cause = true ∧ actual.output = true :=
  ⟨rfl,rfl,rfl⟩
theorem contingencyCompatible : full actual ∧ full counter ∧ actual.output ≠ counter.output :=
  ⟨rfl,rfl,by decide⟩
-- Being a primitive specification is distinct from having no specification.
inductive Ground where | primitive | structured | external deriving DecidableEq
def specified (_ : Ground) : Prop := True
def externallyExplained (g : Ground) : Prop := g = .external
theorem primitiveSpecified : specified .primitive ∧ ¬ externallyExplained .primitive :=
  ⟨True.intro,by intro h; cases h⟩
theorem internalSpecified : specified .structured ∧ ¬ externallyExplained .structured :=
  ⟨True.intro,by intro h; cases h⟩
#print axioms noUniversalPredecessor
#print axioms firstGroundCannotHavePredecessor
#print axioms sufficiency
#print axioms particularSufficiencyConsistent
#print axioms contingencyCompatible
#print axioms primitiveSpecified
#print axioms internalSpecified
end C5
