import Lean
-- Conditional modus tollens, and independent countermodels for stronger conclusions.
theorem granted_moral {G M : Prop} (h : ¬G → ¬M) (hm : M) : ¬¬G :=
 fun ng => h ng hm
-- Constructive conclusion is double negation; classical elimination is not used.
theorem granted_moral_decidable {G M : Prop} [Decidable G] (h : ¬G → ¬M) (hm : M) : G := by
  by_cases hg : G
  · exact hg
  · exact False.elim (h hg hm)
theorem modal_scope_countermodel :
  (∀ w : Bool, ∃ x : Bool, x = w) ∧ ¬ (∃ x : Bool, ∀ w : Bool, x = w) :=
 ⟨fun w => ⟨w,rfl⟩, fun ⟨x,h⟩ => by
    cases x with
    | false => exact Bool.noConfusion (h true)
    | true => exact Bool.noConfusion (h false)⟩
theorem conditional_possibility_not_actual :
  ∃ (possible actual : Bool), possible = true ∧ actual = false :=
 ⟨true,false,rfl,rfl⟩
-- Finite normalized integer weights in tenths, table ordered AB,A-only,B-only,neither.
def fWeights : Nat × Nat × Nat × Nat := (1,4,4,1)
def nWeights : Nat × Nat × Nat × Nat := (3,1,1,5)
def sumW (w : Nat × Nat × Nat × Nat) := w.1+w.2.1+w.2.2.1+w.2.2.2
def presumA (w : Nat × Nat × Nat × Nat) := w.1+w.2.1
def presumB (w : Nat × Nat × Nat × Nat) := w.1+w.2.2.1
theorem joint_countermodel :
  sumW fWeights = 10 ∧ sumW nWeights = 10 ∧
  presumA fWeights > presumA nWeights ∧ presumB fWeights > presumB nWeights ∧
  fWeights.1 < nWeights.1 := by decide
theorem strong_not_necessary (p : Fin 10) : p.val = 9 → p.val < 10 :=
 fun _ => p.isLt
theorem same_effect_not_same_capacity :
  ∃ (effect fullCapacity : Bool → Bool), (∀ b,effect b=true) ∧ fullCapacity true ≠ fullCapacity false :=
 ⟨fun _ => true,id,fun _ => rfl,by decide⟩
theorem same_observed_knowledge_diff_extension :
  ∃ (knows : Bool → Bool → Bool), (∀ b,knows b false = true) ∧ knows true true ≠ knows false true :=
 ⟨fun b q => if q then b else true,fun _ => rfl,by decide⟩
#print axioms granted_moral
#print axioms granted_moral_decidable
#print axioms modal_scope_countermodel
#print axioms conditional_possibility_not_actual
#print axioms joint_countermodel
#print axioms strong_not_necessary
#print axioms same_effect_not_same_capacity
#print axioms same_observed_knowledge_diff_extension
