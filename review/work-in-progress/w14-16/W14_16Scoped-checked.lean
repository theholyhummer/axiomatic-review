/- W14-W16: scoped inference checks only. Each nonlogical premise is an explicit
parameter or a structure field; no theorem asserts metaphysical premises merely
because they are formalized. The authorial term 'existence in a judgement' is
deliberately not identified with actual external existence. -/
namespace W14_16Scoped

-- W14 steps 2, 3, 5, 7: judgement requires a determinate subject.
def Necessary (condition event : Prop) : Prop := event → condition

theorem w14_report_subject (report topic : Prop)
    (q0_17 : report → topic) :
    Necessary topic report := q0_17

theorem w14_remove_subject (report topic : Prop)
    (q0_17 : report → topic) (removed : ¬ topic) : ¬ report :=
  fun h => removed (q0_17 h)

-- The actual external existence of a referent is not substituted for its
-- being the subject of a judgement. An actual report can have an impossible
-- referent; this is a supplied witness from Q15.5 / Q15.7, not an axiom.
theorem appearance_external_identity_refuted {α : Type}
    (appearance external : α → Prop) (impossible : α)
    (q15_5 : appearance impossible) (q15_7 : ¬ external impossible) :
    ¬ (∀ x, appearance x → external x) :=
  fun h => q15_7 (h impossible q15_5)

theorem actual_referent_report_identity_refuted {α : Type}
    (external report : α → Prop) (written : α)
    (q10_42_ext : external written) (independent_report : ¬ report written) :
    ¬ (∀ x, external x → report x) :=
  fun h => independent_report (h written q10_42_ext)

-- W15: two conditions from different aspects, not one cause asserted twice.
theorem w15_joint_conditions (acceptance completeMeaning subjectHyle : Prop)
    (existenceCondition : acceptance → subjectHyle)
    (appearanceCondition : completeMeaning → subjectHyle) :
    (acceptance ∧ completeMeaning) → (subjectHyle ∧ subjectHyle) :=
  fun h => ⟨existenceCondition h.1, appearanceCondition h.2⟩

-- Complete-appearance test: preserving completeness entails preserving all
-- expressly identified constituents. This does not identify the actual hyle
-- by an unproven metaphysical premise.
theorem w15_complete_appearance (complete capacity cognizedSubject : Prop)
    (motionDefinition : complete → capacity)
    (capacityRelation : capacity → cognizedSubject) :
    Necessary cognizedSubject complete :=
  fun h => capacityRelation (motionDefinition h)

theorem w15_no_strict_cycle {α : Type}
    (precedes : α → α → Prop)
    (irrefl : ∀ x, ¬ precedes x x)
    (trans : ∀ a b c, precedes a b → precedes b c → precedes a c)
    (a b : α) (hab : precedes a b) (hba : precedes b a) : False :=
  irrefl a (trans a b a hab hba)

-- The exhaustive two independent conditions partition covers all four cases.
theorem w15_four_way (p q : Prop) [Decidable p] [Decidable q] :
    (p ∧ q) ∨ (p ∧ ¬ q) ∨ (¬ p ∧ q) ∨ (¬ p ∧ ¬ q) := by
  by_cases hp : p
  · by_cases hq : q
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inl ⟨hp, hq⟩)
  · by_cases hq : q
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hq⟩))

-- W16: non-necessity of both alternatives is special possibility.
def NecessaryIn {α : Type} (P : α → Prop) : Prop := ∀ x, P x
def ImpossibleIn {α : Type} (P : α → Prop) : Prop := ∀ x, ¬ P x
def PossibleIn {α : Type} (P : α → Prop) : Prop := ¬ ImpossibleIn P
def ContingentIn {α : Type} (P : α → Prop) : Prop :=
  ¬ NecessaryIn P ∧ ¬ ImpossibleIn P

theorem w16_actual_not_impossible {α : Type} (P : α → Prop)
    (a : α) (ha : P a) : PossibleIn P :=
  fun h => h a ha

theorem w16_both_necessities_impossible {α : Type} (P : α → Prop)
    (a : α) : ¬ (NecessaryIn P ∧ ImpossibleIn P) :=
  fun h => h.2 a (h.1 a)

theorem w16_two_witnesses_contingency {α : Type} (P : α → Prop)
    (a b : α) (ha : P a) (hb : ¬ P b) : ContingentIn P :=
  ⟨fun h => hb (h b), fun h => h a ha⟩

theorem w16_negation_special_contingency {α : Type} (P : α → Prop)
    [Decidable (NecessaryIn P)] [Decidable (ImpossibleIn P)] :
    ¬ ContingentIn P → NecessaryIn P ∨ ImpossibleIn P := by
  intro h
  by_cases hn : NecessaryIn P
  · exact Or.inl hn
  · by_cases hi : ImpossibleIn P
    · exact Or.inr hi
    · exact False.elim (h ⟨hn, hi⟩)

-- A change of inferential reference cannot establish universal scope from
-- one positive witness. Q15 supplied the other witness.
theorem w16_invalid_generalization {α : Type} (P : α → Prop)
    (a b : α) (ha : P a) (hb : ¬ P b) :
    (∃ x, P x) ∧ ¬ (∀ x, P x) :=
  ⟨⟨a, ha⟩, fun h => hb (h b)⟩

-- Constitutive knowledge cause: when an act is defined by its material
-- components, removing any component destroys that completed act. The proof
-- is not a claim about an efficient cause of the thing conceived.
structure CognitiveMaterial where
  reception : Prop
  orientation : Prop
  discrimination : Prop
  composition : Prop
  aspect : Prop

def Complete (m : CognitiveMaterial) : Prop :=
  m.reception ∧ m.orientation ∧ m.discrimination ∧ m.composition ∧ m.aspect

theorem w16_complete_requires_reception (m : CognitiveMaterial) :
    Complete m → m.reception := fun h => h.1

theorem w16_removed_reception_not_complete (m : CognitiveMaterial)
    (h : ¬m.reception) : ¬Complete m := fun hc => h hc.1

theorem w16_cognitive_complete_not_external (m : CognitiveMaterial) (external : Prop)
    (actualCognitive : Complete m) (notExternal : ¬ external) :
    ¬ (Complete m → external) := fun h => notExternal (h actualCognitive)


-- The Avicennian inference is tested as a formula, not as a claim that
-- any actual metaphysical object is contingent and causeless.
theorem w16_ibnsina_modal_countermodel :
    ∃ (P : Bool → Prop) (actual : Bool) (otherCause selfCause : Prop),
      ContingentIn P ∧ P actual ∧ ¬ otherCause ∧ ¬ selfCause := by
  refine ⟨fun b => b = true, true, False, False, ?_⟩
  constructor
  · exact w16_two_witnesses_contingency (fun b => b = true) true false rfl Bool.noConfusion
  · exact ⟨rfl, id, id⟩

theorem w16_ibnsina_invalid_inference :
    ¬ (∀ (P : Bool → Prop) (actual : Bool) (otherCause selfCause : Prop),
       ContingentIn P → P actual → ¬ selfCause → otherCause) := by
  intro rule
  obtain ⟨P, a, C, S, hCtg, ha, nc, ns⟩ := w16_ibnsina_modal_countermodel
  exact nc (rule P a C S hCtg ha ns)

theorem w16_ibnsina_contraposition_restates (necessary otherCause : Prop)
    [Decidable otherCause] :
    ((¬ otherCause) → necessary) → ((¬ necessary) → otherCause) := by
  intro assumed notNec
  by_cases h : otherCause
  · exact h
  · exact False.elim (notNec (assumed h))

-- Q9: identity of the giver and the given, if asserted in exactly one
-- strict dependency relation, contradicts irreflexivity.
theorem w16_sadra_same_term_no_strict_cause {α : Type} (prior : α → α → Prop)
    (irrefl : ∀ a, ¬ prior a a) (giver effect : α)
    (causal : prior giver effect) (identity : giver = effect) : False := by
  subst effect
  exact irrefl giver causal

inductive Term where
  | giver
  | effect
  | relation
  deriving DecidableEq

def gives (a b : Term) : Prop := a = Term.giver ∧ b = Term.effect

-- A logical countermodel to the inference from causally given existence
-- to identity with a descriptive relation. Giving the existence itself
-- and later predicating the relation are distinct operations in this model.
theorem w16_sadra_dependence_without_identity :
    ∃ (g m rel : Term) (E G : Prop),
      gives g m ∧ (E ↔ G) ∧ E ∧ G ∧ m ≠ rel := by
  refine ⟨Term.giver, Term.effect, Term.relation, True, True, ?_⟩
  exact ⟨⟨rfl, rfl⟩, Iff.rfl, trivial, trivial, Term.noConfusion⟩

end W14_16Scoped


#print axioms W14_16Scoped.w14_report_subject
#print axioms W14_16Scoped.w14_remove_subject
#print axioms W14_16Scoped.appearance_external_identity_refuted
#print axioms W14_16Scoped.actual_referent_report_identity_refuted
#print axioms W14_16Scoped.w15_joint_conditions
#print axioms W14_16Scoped.w15_complete_appearance
#print axioms W14_16Scoped.w15_no_strict_cycle
#print axioms W14_16Scoped.w15_four_way
#print axioms W14_16Scoped.w16_actual_not_impossible
#print axioms W14_16Scoped.w16_both_necessities_impossible
#print axioms W14_16Scoped.w16_two_witnesses_contingency
#print axioms W14_16Scoped.w16_negation_special_contingency
#print axioms W14_16Scoped.w16_invalid_generalization
#print axioms W14_16Scoped.w16_complete_requires_reception
#print axioms W14_16Scoped.w16_removed_reception_not_complete
#print axioms W14_16Scoped.w16_cognitive_complete_not_external
#print axioms W14_16Scoped.w16_ibnsina_modal_countermodel
#print axioms W14_16Scoped.w16_ibnsina_invalid_inference
#print axioms W14_16Scoped.w16_ibnsina_contraposition_restates
#print axioms W14_16Scoped.w16_sadra_same_term_no_strict_cause
#print axioms W14_16Scoped.w16_sadra_dependence_without_identity
