set_option autoImplicit false
theorem genealogy_not_false (q g : Prop) (h : q ∧ g) : ¬ (g → ¬q) := by
  intro bad
  exact bad h.2 h.1
theorem genealogy_not_true (q g : Prop) (h : ¬q ∧ g) : ¬ (g → q) := by
  intro bad
  exact h.1 (bad h.2)
theorem perspective_does_not_determine (w : Type) (p q : w → Prop)
    (a b : w) (pa : p a) (pb : p b) (qa : q a) (qb : ¬q b) :
    ¬(∀ x, p x → q x) ∧ ¬(∀ x, p x → ¬q x) := by
  constructor
  · intro h; exact qb (h b pb)
  · intro h; exact h a pa qa
theorem benefit_not_truth (q u : Prop) (h : u ∧ ¬q) : ¬ (u → q) := by
  intro k; exact h.2 (k h.1)
theorem common_feature_not_exclusive (a b : Prop)
    (k : a ↔ b) : ¬ (a ∧ ¬b) := by
  intro h; exact h.2 (k.mp h.1)
theorem practical_rank_counterexample (w : Type) (facts rank : w → Prop)
    (a b : w) (fa : facts a) (fb : facts b) (ra : rank a) (rb : ¬rank b) :
    ¬(∀ x, facts x → rank x) ∧ ¬(∀ x, facts x → ¬rank x) := by
  constructor
  · intro h; exact rb (h b fb)
  · intro h; exact h a fa ra
theorem agency_not_extra_bearer (report extra : Prop) (h : report ∧ ¬extra) :
    ¬(¬extra → ¬report) := by
  intro k; exact k h.2 h.1
theorem bodily_condition_not_no_report (report condition : Prop) (h : report ∧ condition) :
    ¬(condition → ¬report) := by
  intro k; exact k h.2 h.1
theorem no_moral_telos_from_belief (rank factual : Prop) (h : factual ∧ ¬rank) :
    ¬(factual → rank) := by
  intro k; exact h.2 (k h.1)
theorem causal_not_all_association (organize cause : Prop) (h : organize ∧ ¬cause) :
    ¬(¬cause → ¬organize) := by
  intro k; exact k h.2 h.1
#print axioms genealogy_not_false
#print axioms genealogy_not_true
#print axioms perspective_does_not_determine
#print axioms benefit_not_truth
#print axioms common_feature_not_exclusive
#print axioms practical_rank_counterexample
#print axioms agency_not_extra_bearer
#print axioms bodily_condition_not_no_report
#print axioms no_moral_telos_from_belief
#print axioms causal_not_all_association
inductive FieldRank where | aimS | aimT
def powerS (_ : FieldRank) : Nat := 2
def powerT (_ : FieldRank) : Nat := 3
def present (f : FieldRank) : Prop := powerS f = 2 ∧ powerT f = 3
def preferA : FieldRank → Prop | .aimS => True | .aimT => False
theorem distinct_aims_keep_descriptive_data :
  present .aimS ∧ present .aimT ∧ preferA .aimS ∧ ¬preferA .aimT := by
  exact ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,⟨True.intro,fun h => h⟩⟩⟩
#print axioms distinct_aims_keep_descriptive_data
