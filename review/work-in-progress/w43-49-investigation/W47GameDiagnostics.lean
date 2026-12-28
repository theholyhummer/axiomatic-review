-- Exact finite-game/countermodel diagnostics, not full translation of W47 philosophical claims.
inductive Act where | a | b deriving DecidableEq, Repr
open Act

def pd : Act → Act → Nat × Nat
 | a,a => (3,3)
 | a,b => (0,4)
 | b,a => (4,0)
 | b,b => (1,1)

def best (g : Act → Act → Nat × Nat) (x y : Act) : Prop :=
 (g x y).1 ≥ (g a y).1 ∧ (g x y).1 ≥ (g b y).1 ∧
 (g x y).2 ≥ (g x a).2 ∧ (g x y).2 ≥ (g x b).2

theorem pd_dominance1 (y : Act) : (pd b y).1 > (pd a y).1 := by cases y <;> decide
theorem pd_dominance2 (x : Act) : (pd x b).2 > (pd x a).2 := by cases x <;> decide

theorem pd_unique_pure (x y : Act) : best pd x y ↔ x = b ∧ y = b := by
 cases x <;> cases y <;> unfold best pd <;> decide

theorem pd_pareto : (pd a a).1 > (pd b b).1 ∧ (pd a a).2 > (pd b b).2 := by decide

theorem mixed_pd_delta (wa wb : Nat) : 4*wa + wb = 3*wa + (wa+wb) := by
  calc
    4*wa+wb = (3*wa+wa)+wb := congrArg (fun v => v+wb) (Nat.succ_mul 3 wa)
    _ = 3*wa+(wa+wb) := Nat.add_assoc ..

theorem mixed_pd_strict (wa wb : Nat) (h : wa+wb>0) : 4*wa+wb > 3*wa := by
  exact Eq.mpr (congrArg (fun v : Nat => v > 3*wa) (mixed_pd_delta wa wb)) (Nat.lt_add_of_pos_right h)

def coord : Act → Act → Nat × Nat
 | a,a => (2,2)
 | b,b => (1,1)
 | _,_ => (0,0)

theorem coord_two_pure : best coord a a ∧ best coord b b := by unfold best coord; decide

theorem coord_mixed_third : 2*1 = (3 : Nat)-1 := by decide

theorem affine_strict (x y k c : Nat) (hk : k>0) (h : x<y) : k*x+c < k*y+c := by
 exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hk) c

theorem aggregation_reversal : (4+1 : Nat) < 3+3 ∧ (4*4+1 : Nat) > 3*4+3 := by decide

theorem cancel_add_left_zero (a b c : Nat) (h : a+b ≤ a+c) : b ≤ c := by
  induction a with
  | zero =>
    have h1 : b ≤ 0+c := Eq.mp (congrArg (fun v => v ≤ 0+c) (Nat.zero_add b)) h
    exact Eq.mp (congrArg (fun v => b ≤ v) (Nat.zero_add c)) h1
  | succ a ih =>
    have h1 : (a+b).succ ≤ a.succ+c := Eq.mp (congrArg (fun v => v ≤ a.succ+c) (Nat.succ_add a b)) h
    have h2 : (a+b).succ ≤ (a+c).succ := Eq.mp (congrArg (fun v => (a+b).succ ≤ v) (Nat.succ_add a c)) h1
    exact ih (Nat.le_of_succ_le_succ h2)

theorem repetition_threshold (n d : Nat) : 3*d+3*n ≥ 4*d ↔ 3*n ≥ d := by
  have e : 4*d = 3*d+d := Nat.succ_mul 3 d
  exact ⟨fun h => cancel_add_left_zero (3*d) d (3*n) (Eq.mp (congrArg (fun v : Nat => v ≤ 3*d+3*n) e) h),
    fun h => Eq.mpr (congrArg (fun v : Nat => v ≤ 3*d+3*n) e) (Nat.add_le_add_left h _)⟩

theorem bargaining_first : ∀ x : Fin 11, x.val*(10-x.val) ≤ 25 := by decide

theorem bargaining_second : ∀ x : Fin 9, x.val*(8-x.val) ≤ 16 := by decide

theorem stable_game_not_external : ¬ (∀ equilibrium external : Bool, equilibrium=true → external=true) := by
 intro h
 have hh := h true false rfl
 contradiction

theorem ordinal_not_obligation : ¬ (∀ bestAction obligation : Bool, bestAction=true → obligation=true) := by
 intro h
 have hh := h true false rfl
 contradiction

theorem all_rows_fixed : (pd a a).1 = 3 ∧ (pd a b).2 = 4 ∧ (pd b a).1 = 4 ∧ (pd b b).2 = 1 := by decide

#print axioms pd_dominance1
#print axioms pd_dominance2
#print axioms pd_unique_pure
#print axioms pd_pareto
#print axioms mixed_pd_delta
#print axioms mixed_pd_strict
#print axioms coord_two_pure
#print axioms coord_mixed_third
#print axioms affine_strict
#print axioms aggregation_reversal
#print axioms repetition_threshold
#print axioms bargaining_first
#print axioms bargaining_second
#print axioms stable_game_not_external
#print axioms ordinal_not_obligation
#print axioms all_rows_fixed
