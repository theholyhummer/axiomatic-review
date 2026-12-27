-- Structural falsifiers for the precisely limited entailments. No semantic substitution for manuscript.
def susp (posited : Bool) : Prop := posited = false
def coherent (c : Bool) : Prop := c = true
def occurs (e : Bool) : Prop := e = true
def depends (d : Bool) : Prop := d = true
theorem suspension_not_no_dependence :
  ¬ (∀ p c e d : Bool, susp p → ¬ coherent c → occurs e → ¬ depends d) := by
  intro h
  exact h false false true true rfl (by intro x; cases x) rfl rfl
theorem identical_material_variable_dependence :
  ∃ (p c e d1 d2 : Bool), susp p ∧ ¬ coherent c ∧ occurs e ∧ depends d1 ∧ ¬ depends d2 :=
  ⟨false,false,true,true,false,rfl,(by intro x; cases x),rfl,rfl,(by intro x; cases x)⟩
theorem belief_not_factive : ¬ (∀ b t : Bool, b = true → t = true) := by
  intro h; have k := h true false rfl; cases k
theorem factive_evidence (b t : Bool) (h : b = true ∧ t = true) : t = true := h.2
theorem finite_samples_not_all :
  ¬ (∀ q : Bool → Bool, q false = true → ∀ x : Bool, q x = true) := by
  intro h; have k := h Bool.not rfl true; cases k
theorem exhaustive_coverage (P : Bool → Prop) (h0 : P false) (h1 : P true) :
  ∀ x : Bool, P x := by intro x; cases x <;> assumption
theorem other_appresentation_not_other :
  ¬ (∀ (appearance concordance realOther : Bool), appearance = true → concordance = true → realOther = true) := by
  intro h; have k := h true true false rfl rfl; cases k
theorem historical_condition_not_truth :
  ¬ (∀ historicalFormation truth : Bool, historicalFormation = true → truth = true) := by
  intro h; have k := h true false rfl; cases k
theorem scoped_nonentailment (M C : Prop) (h : M) (n : ¬ C) : ¬ (M → C) := fun k => n (k h)
#print axioms suspension_not_no_dependence
#print axioms identical_material_variable_dependence
#print axioms belief_not_factive
#print axioms factive_evidence
#print axioms finite_samples_not_all
#print axioms exhaustive_coverage
#print axioms other_appresentation_not_other
#print axioms historical_condition_not_truth
#print axioms scoped_nonentailment
