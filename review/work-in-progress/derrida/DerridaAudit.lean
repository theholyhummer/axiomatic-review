import Init
namespace DerridaAudit
theorem opposed_not_joint {P : Prop} (h : P) (n : ¬ P) : False := n h
theorem difference_implies_determinate {A : Type} (f : A → Bool) (a b : A)
    (h : f a ≠ f b) : a ≠ b := fun e => h (congrArg f e)
theorem translation_preserves {P Q R S : Prop} (mp : R → P)
    (ent : P → Q) (mr : Q → S) : R → S := fun r => mr (ent (mp r))
def markMeaning (P : Prop) (_n : Nat) : Prop := P
theorem open_chain (P : Prop) : ∀ n, markMeaning P n ↔ markMeaning P (n+1) :=
  fun _ => Iff.rfl
theorem no_last_mark : ∀ n : Nat, ∃ m : Nat, n < m :=
  fun n => ⟨n+1,Nat.lt_succ_self n⟩
theorem open_chain_finite_valid (P Q : Prop) (h : P → Q) (n m : Nat) :
  markMeaning P n → markMeaning Q m := h
def contextMeaning (ctx : Bool) : Bool := ctx
theorem same_mark_context_diff : contextMeaning true ≠ contextMeaning false := by decide
def reportOccurs (_ : Bool) : Prop := True
def reportFits (actual report : Bool) : Prop := actual=report
theorem occurrence_insufficient :
  reportOccurs true ∧ reportOccurs false ∧ reportFits true true ∧ ¬ reportFits true false :=
  ⟨True.intro,True.intro,rfl,by intro h; cases h⟩
def rightsEmpty (_ : Nat) : Prop := False
theorem pure_transfer_preserved (f : Nat → Nat) :
    ∀ n, rightsEmpty (f n) → rightsEmpty n := fun _ h => h
theorem pure_transfer_cannot_force (f : Nat → Nat) :
  (∀ n, rightsEmpty (f n) → rightsEmpty n) ∧ ¬ rightsEmpty 0 :=
  ⟨pure_transfer_preserved f,fun h => h⟩
inductive Derivable (initial : Nat → Prop) (edge : Nat → Nat → Prop) : Nat → Prop
  | source : initial n → Derivable initial edge n
  | transport : Derivable initial edge n → edge n m → Derivable initial edge m
theorem finite_transport_root {initial : Nat → Prop} {edge : Nat → Nat → Prop} {n}
    (h : Derivable initial edge n) : ∃ o, initial o := by
  induction h with
  | source hi => exact ⟨_, hi⟩
  | transport _ _ ih => exact ih
def iterable (_ : Bool) : Prop := True
def socialEffect (ctx : Bool) : Bool := ctx
theorem common_iterability_different_effect :
  iterable true ∧ iterable false ∧ socialEffect true ≠ socialEffect false :=
  ⟨True.intro,True.intro,by decide⟩
theorem effects_require_distinguishing_input {A B : Type} (f : A → B) (a b : A)
  (h : f a ≠ f b) : a ≠ b := fun e => h (congrArg f e)
theorem denying_constitutive_function {F : Prop} (active : F) (denial : ¬ F) : False := denial active
#print axioms opposed_not_joint
#print axioms difference_implies_determinate
#print axioms translation_preserves
#print axioms open_chain
#print axioms no_last_mark
#print axioms open_chain_finite_valid
#print axioms same_mark_context_diff
#print axioms occurrence_insufficient
#print axioms pure_transfer_preserved
#print axioms pure_transfer_cannot_force
#print axioms finite_transport_root
#print axioms common_iterability_different_effect
#print axioms effects_require_distinguishing_input
#print axioms denying_constitutive_function
end DerridaAudit
