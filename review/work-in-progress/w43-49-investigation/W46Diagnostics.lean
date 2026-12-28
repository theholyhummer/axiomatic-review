-- Local inference and finite countermodel diagnostics, not a translation of entire W46 or Marx.
def Rule (a b : Bool) : Prop := a = true → b = true
def Success (b : Bool) : Prop := b = true

theorem common_rule_opposite_report : ∃ q₁ q₂ a b : Bool,
    Rule a b ∧ Success b ∧ q₁ = true ∧ q₂ = false := by
  exact ⟨true, false, true, true, (fun _ => rfl), rfl, rfl, rfl⟩

theorem success_not_truth : ¬ (∀ q a b : Bool, Rule a b → Success b → q = true) := by
  intro h
  have hq := h false true true (fun _ => rfl) rfl
  contradiction

theorem lack_warrant_not_false : ¬ (∀ q w : Bool, w = false → q = false) := by
  intro h
  have hh := h true false rfl
  contradiction

def sociallyOccur (instruction : Bool) : Bool := instruction

theorem causal_genesis_not_truth : ¬ (∀ instruction referent : Bool,
    sociallyOccur instruction = true → referent = true) := by
  intro h
  have hh := h true false rfl
  contradiction

theorem two_reports_not_both_true (P : Prop) (a : P) (b : ¬ P) : False := b a

inductive Ownership where | worker | capitalist | shared | group deriving DecidableEq

theorem double_negation_not_same_owner : Ownership.worker ≠ Ownership.capitalist := by
  decide

def namedStateA : Bool × Bool × Bool × Ownership := (true,true,true,Ownership.shared)
def namedStateB : Bool × Bool × Bool × Ownership := (true,true,true,Ownership.group)
def namedConditions (x : Bool × Bool × Bool × Ownership) : Bool := x.1 && x.2.1 && x.2.2.1

theorem named_conditions_not_unique_successor : namedConditions namedStateA = true ∧
    namedConditions namedStateB = true ∧ namedStateA.2.2.2 ≠ namedStateB.2.2.2 := by decide

theorem practical_profit_not_obligation : ¬ (∀ profit obligation : Bool, profit = true → obligation = true) := by
  intro h
  have hh := h true false rfl
  contradiction

theorem counterexample_refutes_entailment {α : Type} (M C : α → Prop) (x : α)
    (hm : M x) (hn : ¬ C x) : ¬ (∀ a, M a → C a) := by
  intro h
  exact hn (h x hm)

theorem repeated_common_output (n : Nat) : List.replicate n true = List.replicate n true ∧
    (true : Bool) ≠ false := ⟨rfl, by decide⟩

theorem true_conditional_false_condition : (false = true → true = true) ∧ false ≠ true := ⟨(fun _ => rfl), by decide⟩

#print axioms common_rule_opposite_report
#print axioms success_not_truth
#print axioms lack_warrant_not_false
#print axioms causal_genesis_not_truth
#print axioms two_reports_not_both_true
#print axioms double_negation_not_same_owner
#print axioms named_conditions_not_unique_successor
#print axioms practical_profit_not_obligation
#print axioms counterexample_refutes_entailment
#print axioms repeated_common_output
#print axioms true_conditional_false_condition
