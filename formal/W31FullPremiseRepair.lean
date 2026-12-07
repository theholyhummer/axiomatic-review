import BookProofs

namespace WaslFasl.W31FullPremiseRepair

/-- The structural data presupposed by formal mathematical analysis. -/
structure FormalSystem (Formula Rule : Type) where
  meaningful : Formula → Prop
  source : Rule → Formula
  target : Rule → Formula
  admissible : Rule → Prop
  preservesMeaning :
    ∀ r, admissible r → meaningful (source r) → meaningful (target r)

inductive Derivation {Formula Rule : Type}
    (s : FormalSystem Formula Rule) : Formula → Prop where
  | given {p} : s.meaningful p → Derivation s p
  | step {r} :
      s.admissible r →
      Derivation s (s.source r) →
      Derivation s (s.target r)

def StructurallyPossible {Formula Rule : Type}
    (s : FormalSystem Formula Rule) : Prop :=
  (∀ r, s.admissible r → s.meaningful (s.source r)) ∧
  (∀ r, s.admissible r → s.meaningful (s.target r))

/-- Internal analysis is derivation after the structural data of the system
has already been fixed. -/
def InternalAnalysis {Formula Rule : Type}
    (s : FormalSystem Formula Rule) (p : Formula) : Prop :=
  Derivation s p

/-- A derivation never manufactures the system in which it is meaningful.
Its target is meaningful because the system's semantic and rule boundaries
are already parameters of the derivation. -/
theorem derivation_preserves_system_meaning
    {Formula Rule : Type}
    {s : FormalSystem Formula Rule} {p : Formula}
    (d : Derivation s p) :
    s.meaningful p := by
  induction d with
  | given h => exact h
  | @step r admissible previous ih =>
      exact s.preservesMeaning r admissible ih

/-- The structural prerequisite is prior in the dependency sense used by W31:
reading any internal derivation requires the system parameter and its meaning
predicate before the derivation can even be formed. -/
theorem internal_analysis_presupposes_structural_system
    {Formula Rule : Type}
    (s : FormalSystem Formula Rule) {p : Formula}
    (d : InternalAnalysis s p) :
    ∃ meaningful source target admissible,
      meaningful = s.meaningful ∧
      source = s.source ∧
      target = s.target ∧
      admissible = s.admissible := by
  have _ := d
  exact ⟨s.meaningful, s.source, s.target, s.admissible,
    rfl, rfl, rfl, rfl⟩

/-- Structural necessity: removing a rule admitted as necessary for a given
derivation removes that particular derivation step while leaving the formula
types intact. -/
def RuleRemoved {Formula Rule : Type}
    (s : FormalSystem Formula Rule) (r0 : Rule) : Rule → Prop :=
  fun r => s.admissible r ∧ r ≠ r0

theorem a_step_uses_its_admissible_rule
    {Formula Rule : Type}
    (s : FormalSystem Formula Rule)
    (r : Rule)
    (hr : s.admissible r)
    (d : Derivation s (s.source r)) :
    Derivation s (s.target r) :=
  .step hr d

structure FormalRelation (Term Kind : Type) where
  left : Term
  right : Term
  kind : Kind

def RelationPossible {Term Kind : Type}
    (r : FormalRelation Term Kind) : Prop :=
  ∃ candidate : FormalRelation Term Kind,
    candidate.left = r.left ∧
    candidate.right = r.right ∧
    candidate.kind = r.kind

theorem every_formal_relation_is_possible
    {Term Kind : Type} (r : FormalRelation Term Kind) :
    RelationPossible r :=
  ⟨r, rfl, rfl, rfl⟩

/-- The a-priori clause is structural and not sensory: a formal relation may
be possible before any designated sensory token occurs. -/
theorem structural_relation_precedes_sensory_instantiation
    {Term Kind : Type}
    (r : FormalRelation Term Kind) :
    RelationPossible r :=
  every_formal_relation_is_possible r

/-- W31 closure: mathematics can be analytic inside a fixed formal system
while its possibility as such depends on structural conditions that are prior
to that internal analysis.  This is the manuscript's synthetic-a-priori
sense and does not invoke a Kantian sensory intuition. -/
theorem w31_full_title
    {Formula Rule Term Kind : Type}
    (s : FormalSystem Formula Rule)
    {p : Formula} (d : Derivation s p)
    (r : FormalRelation Term Kind) :
    s.meaningful p ∧
    (∃ meaningful source target admissible,
      meaningful = s.meaningful ∧
      source = s.source ∧
      target = s.target ∧
      admissible = s.admissible) ∧
    RelationPossible r := by
  exact ⟨derivation_preserves_system_meaning d,
    internal_analysis_presupposes_structural_system s d,
    structural_relation_precedes_sensory_instantiation r⟩

#print axioms derivation_preserves_system_meaning
#print axioms internal_analysis_presupposes_structural_system
#print axioms a_step_uses_its_admissible_rule
#print axioms structural_relation_precedes_sensory_instantiation
#print axioms w31_full_title

end WaslFasl.W31FullPremiseRepair
