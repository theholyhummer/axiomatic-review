set_option autoImplicit false
theorem mixed_types_not_disjoint (x y : Prop) (h : x ∧ y) : ¬(x → ¬y) := by
 intro k; exact k h.1 h.2
inductive Motive where | abundance | distress
def sameEffect (_ : Motive) : Nat := 1
theorem mixed_origins_same_effect :
  Motive.abundance ≠ Motive.distress ∧
   sameEffect Motive.abundance = sameEffect Motive.distress := by
  constructor
  · intro h; cases h
  · rfl
theorem origin_diff_not_entails_effect_diff :
  ¬(∀ (a b : Motive), a ≠ b → sameEffect a ≠ sameEffect b) := by
 intro h
 have hd : Motive.abundance ≠ Motive.distress := by intro hh; cases hh
 exact h Motive.abundance Motive.distress hd rfl
inductive RankGoal where | strength | harmAvoidance
def strengthEffect (_ : RankGoal) := (4 : Nat)
def damageEffect (_ : RankGoal) := (2 : Nat)
def chooseStrength : RankGoal → Prop | .strength => True | .harmAvoidance => False
theorem rank_pair :
  strengthEffect .strength = strengthEffect .harmAvoidance ∧
  damageEffect .strength = damageEffect .harmAvoidance ∧
  chooseStrength .strength ∧ ¬chooseStrength .harmAvoidance := by
 exact ⟨rfl,rfl,True.intro,fun h => h⟩
#print axioms mixed_types_not_disjoint
#print axioms mixed_origins_same_effect
#print axioms origin_diff_not_entails_effect_diff
#print axioms rank_pair
