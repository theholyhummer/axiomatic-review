import Std
namespace CarrierDirection
def InWorld (k n : Nat) : Prop := k ≤ n
def Direct (b x : Nat) : Prop := b = x+1
def Condition (k n : Nat) : Prop := k ≤ n
theorem allActual : ∀ n, InWorld 0 n := by intro n; exact Nat.zero_le n
theorem requiredSupport (b x : Nat) (h : Direct b x) :
  ∀ k, InWorld k x → InWorld k b := by
  subst b; intro k hh
  exact Nat.le_trans hh (Nat.le_succ _)
theorem removalLifts (b x : Nat) (h : Direct b x) :
  ∀ k, ¬ InWorld k b → ¬ InWorld k x :=
  fun k nh hx => nh (requiredSupport b x h k hx)
theorem reverseNecessityFalse (x : Nat) :
    ∃ k, InWorld k (x+1) ∧ ¬ InWorld k x := by
  refine ⟨x+1,Nat.le_refl _,?_⟩
  exact Nat.not_succ_le_self _
theorem localGivingRule (k n : Nat) :
    InWorld k (n+1) ∧ Condition k n → InWorld k n := fun h => h.2
theorem actualGiving (n : Nat) :
    InWorld 0 (n+1) ∧ Condition 0 n :=
    ⟨Nat.zero_le _,Nat.zero_le _⟩
theorem noStrictCycles (x : Nat) : ¬ x < x := Nat.lt_irrefl x
#print axioms allActual
#print axioms requiredSupport
#print axioms removalLifts
#print axioms reverseNecessityFalse
#print axioms localGivingRule
#print axioms actualGiving
#print axioms noStrictCycles
end CarrierDirection