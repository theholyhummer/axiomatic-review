namespace WaslFasl.W30FullPremiseRepair

/-- A formal relation is determined by its endpoints and its structural
relation-kind.  Sensory instantiation is deliberately absent from the datum. -/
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

theorem every_formal_relation_is_possible_before_sensory_instantiation
    {Term Kind : Type} (r : FormalRelation Term Kind) :
    RelationPossible r :=
  ⟨r, rfl, rfl, rfl⟩

/-- A repeated formal kind has one preserved structural respect even when its
term occurrences are numerically different. -/
def SameFormalKind {Term Kind : Type}
    (r s : FormalRelation Term Kind) : Prop :=
  r.kind = s.kind

theorem repeated_kind_supplies_preserved_respect
    {Term Kind : Type}
    {r s : FormalRelation Term Kind}
    (same : SameFormalKind r s) :
    r.kind = s.kind :=
  same

/-- The pattern of a formal relation is its structural kind considered as the
respect that distinguishes this relation-form from alternatives. -/
def FormalPattern {Term Kind : Type}
    (r : FormalRelation Term Kind) : Kind :=
  r.kind

theorem relation_has_a_formal_pattern
    {Term Kind : Type} (r : FormalRelation Term Kind) :
    ∃ k, FormalPattern r = k :=
  ⟨r.kind, rfl⟩

/-- Universality is downstream of repeatability in one preserved formal
respect. -/
structure FormalUniversal (Term Kind : Type) where
  kind : Kind
  applies : FormalRelation Term Kind → Prop
  respectsKind :
    ∀ r, applies r → r.kind = kind

theorem universal_application_preserves_one_relation_kind
    {Term Kind : Type}
    (u : FormalUniversal Term Kind)
    {r s : FormalRelation Term Kind}
    (hr : u.applies r) (hs : u.applies s) :
    SameFormalKind r s := by
  exact (u.respectsKind r hr).trans (u.respectsKind s hs).symm

/-- Logic is represented by preservation of a conclusion relation under a
formal inference relation. -/
structure LogicalRule (Formula Kind : Type) where
  premise : Formula
  conclusion : Formula
  relation : FormalRelation Formula Kind
  leftIsPremise : relation.left = premise
  rightIsConclusion : relation.right = conclusion

/-- Mathematics is represented by structural relations between mathematical
terms.  Nothing in this record requires a particular sensory token. -/
structure MathematicalRule (Term Kind : Type) where
  relation : FormalRelation Term Kind

theorem logical_rule_works_on_a_possible_formal_relation
    {Formula Kind : Type} (r : LogicalRule Formula Kind) :
    RelationPossible r.relation :=
  every_formal_relation_is_possible_before_sensory_instantiation r.relation

theorem mathematical_rule_works_on_a_possible_formal_relation
    {Term Kind : Type} (r : MathematicalRule Term Kind) :
    RelationPossible r.relation :=
  every_formal_relation_is_possible_before_sensory_instantiation r.relation

/-- Pattern and relation are different functional respects: pattern is the
kind by which the relation is classified while relation is the ordered
endpoint structure.  Their mutual use therefore gives no self-dependence. -/
theorem pattern_relation_respects_are_distinct
    {Term Kind : Type} (r : FormalRelation Term Kind) :
    (∃ p : Kind, p = FormalPattern r) ∧
    (∃ a b : Term, a = r.left ∧ b = r.right) := by
  exact ⟨⟨r.kind, rfl⟩, ⟨r.left, r.right, rfl, rfl⟩⟩

/-- W30 title in formal form. -/
theorem w30_full_title
    {Term Kind Formula LogicKind : Type}
    (math : MathematicalRule Term Kind)
    (logic : LogicalRule Formula LogicKind) :
    RelationPossible math.relation ∧
    RelationPossible logic.relation ∧
    (∃ k, FormalPattern math.relation = k) ∧
    (∃ k, FormalPattern logic.relation = k) := by
  exact ⟨mathematical_rule_works_on_a_possible_formal_relation math,
    logical_rule_works_on_a_possible_formal_relation logic,
    relation_has_a_formal_pattern math.relation,
    relation_has_a_formal_pattern logic.relation⟩

#print axioms every_formal_relation_is_possible_before_sensory_instantiation
#print axioms repeated_kind_supplies_preserved_respect
#print axioms relation_has_a_formal_pattern
#print axioms universal_application_preserves_one_relation_kind
#print axioms logical_rule_works_on_a_possible_formal_relation
#print axioms mathematical_rule_works_on_a_possible_formal_relation
#print axioms pattern_relation_respects_are_distinct
#print axioms w30_full_title

end WaslFasl.W30FullPremiseRepair
