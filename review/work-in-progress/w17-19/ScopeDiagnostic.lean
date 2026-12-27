import Init
namespace W17Review
-- Only the exact logical transfer; no hypothesis presented as a proof of the book's metaphysics.
theorem exhaustive_of_decision (P : Prop) (h : P ∨ ¬ P) : ¬ (¬ P ∧ ¬ (¬ P)) := by
  intro k; exact Or.elim h k.1 k.2

theorem allFive (A B C D E T : Prop) (t : T)
  (ha : ¬ A → ¬ T) (hb : ¬ B → ¬ T) (hc : ¬ C → ¬ T)
  (hd : ¬ D → ¬ T) (he : ¬ E → ¬ T)
  (a : A ∨ ¬ A) (b : B ∨ ¬ B) (c : C ∨ ¬ C)
  (d : D ∨ ¬ D) (e : E ∨ ¬ E) : A ∧ B ∧ C ∧ D ∧ E := by
  exact ⟨a.elim id (fun n => False.elim (ha n t)), b.elim id (fun n => False.elim (hb n t)), c.elim id (fun n => False.elim (hc n t)), d.elim id (fun n => False.elim (hd n t)), e.elim id (fun n => False.elim (he n t))⟩

theorem exactPotencyNotSufficient (P F : Prop) (p : P) (n : ¬ F) : ¬ (P → F) := fun h => n (h p)

theorem cycle (R : Nat → Nat → Prop) (a b : Nat)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (irrefl : ∀ x, ¬ R x x) (r : R a b) (s : R b a) : False :=
  irrefl a (trans a b a r s)

theorem necessityNotSufficiency : ∃ P Q : Prop, (P → Q) ∧ ¬ (Q → P) :=
  ⟨False, True, False.elim, fun h => h True.intro⟩

-- Two worlds with identical determination but contrary intrinsic limitation.
theorem intrinsicLimitNotDerived : ∃ d l : Bool → Prop,
    d false ∧ d true ∧ l false ∧ ¬ l true := by
  exact ⟨fun _ => True, fun w => w = false, True.intro, True.intro, rfl, fun h => Bool.noConfusion h⟩

-- If the asserted act is merely constitutive of cognitive form, this does not entail lack of any other causal role.
theorem cognitiveRoleCompatibleOtherRole : ∃ c a : Bool → Prop,
    (∀ w, c w) ∧ a true ∧ ¬ a false := by
  exact ⟨fun _ => True, fun w => w = true, fun _ => True.intro, rfl, fun h => Bool.noConfusion h⟩

#print axioms exhaustive_of_decision
#print axioms allFive
#print axioms exactPotencyNotSufficient
#print axioms cycle
#print axioms necessityNotSufficiency
#print axioms intrinsicLimitNotDerived
#print axioms cognitiveRoleCompatibleOtherRole
end W17Review
