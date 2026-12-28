-- W41 exact proof material: structural conditions, not temporal acquisition
-- These local implications do not identify all mathematics with a particular axiom system.
theorem analysis_condition (A C : Prop) (h : A → C) : ¬ (A ∧ ¬ C) :=
  fun a => a.2 (h a.1)

theorem asymmetric_ground (G : Prop → Prop → Prop)
    (asym : ∀ p q, G p q → ¬ G q p)
    (a b : Prop) (h : G a b) : ¬ G b a := asym a b h

theorem rule_rank (valid rule : Prop) (necessary : valid → rule) :
    ¬ (valid ∧ ¬rule) := fun h => h.2 (necessary h.1)

theorem representation_boundary (present criterion : Prop)
  (h : present → criterion) : ¬ (present ∧ ¬criterion) :=
  fun a => a.2 (h a.1)

theorem closure_cases (P Q C : Prop) (division : P ∨ Q)
  (p : P → C) (q : Q → C) : C := Or.elim division p q

theorem mathematical_structure (analytic representation rule : Prop)
  (r : analytic → representation) (g : analytic → rule) :
  analytic → representation ∧ rule := fun h => ⟨r h, g h⟩

theorem necessity_condition (Valid Condition : Prop)
  (h : Valid → Condition) : ¬Condition → ¬Valid :=
  fun n v => n (h v)

theorem logical_reduction_condition (reduction rule encoding : Prop)
  (hr : reduction → rule) (he : reduction → encoding) :
  reduction → rule ∧ encoding := fun h => ⟨hr h, he h⟩

theorem application_role (R : Nat → Bool) (same : ∀ i j, R i = R j)
  (i j : Nat) (hi : R i = true) : R j = true := by rw [← same i j]; exact hi

-- W41 objection Q: two rival rules agree on all specified observed inputs (0,1)
-- and disagree on an unobserved input; agreement does not determine unique rule.
inductive Case where | first | second | unseen
def ruleA : Case → Bool
  | .first => true
  | .second => true
  | .unseen => false
def ruleB : Case → Bool
  | .first => true
  | .second => true
  | .unseen => true
theorem finite_rival_rules :
  (ruleA .first = ruleB .first ∧ ruleA .second = ruleB .second) ∧ ruleA .unseen ≠ ruleB .unseen := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro h
    cases h

theorem separate_epistemic_grade (C A K : Prop)
  (app : A → C) (discover : A → K) :
  A → C ∧ K := fun h => ⟨app h, discover h⟩

theorem combined_conclusion (S A C : Prop) (proof : A → C)
  (science : S → A) : S → A ∧ C := fun h => ⟨science h, proof (science h)⟩

#print axioms analysis_condition
#print axioms asymmetric_ground
#print axioms rule_rank
#print axioms representation_boundary
#print axioms closure_cases
#print axioms mathematical_structure
#print axioms necessity_condition
#print axioms logical_reduction_condition
#print axioms application_role
#print axioms finite_rival_rules
#print axioms separate_epistemic_grade
#print axioms combined_conclusion
