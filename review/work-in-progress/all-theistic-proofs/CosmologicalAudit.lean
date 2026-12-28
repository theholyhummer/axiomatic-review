-- Local formal checks of stated inference functions, not an ontological proof.
-- Truth in these finite/constructive structures establishes failure of entailment.
def existsAt (a t : Bool) : Prop := a = t
theorem someAtEveryT_not_fixed :
  (∀ t : Bool, ∃ a : Bool, existsAt a t) ∧ ¬ (∃ a : Bool, ∀ t : Bool, existsAt a t) := by
  constructor
  · intro t
    exact ⟨t, rfl⟩
  · intro h
    obtain ⟨a, ha⟩ := h
    cases a
    · have h := ha true
      contradiction
    · have h := ha false
      contradiction

def ConditionFull (t : Bool) : Prop := t = true
def Effect (t : Bool) : Prop := t = true
theorem sufficient_not_necessary_existence :
  (∀ t, ConditionFull t → Effect t) ∧ Effect true ∧ ¬ (∀ t, ConditionFull t) := by
  refine ⟨fun _ h => h, rfl, ?_⟩
  intro h; have h' := h false; contradiction

theorem same_complete_determinant_contradiction
  (C E : Bool → Prop) (suff : ∀ t, C t → E t)
  (cBefore : C false) (notBefore : ¬ E false) : False := notBefore (suff false cBefore)

-- Predecessor relation for a sequence without first rank; it preserves
-- the distributed witness but does not add a claim about real causality.
def HasPrior (n p : Nat) : Prop := p = n+1
theorem every_has_prior : (∀ n, ∃ p, HasPrior n p) ∧ ¬ (∃ n, ∀ p, ¬ HasPrior n p) := by
  constructor
  · exact fun n => ⟨n+1,rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := h
    exact hn (n+1) rfl

-- Even granting an origin independent of two effects, another independent
-- origin distinct from the first is not ruled out merely by that grant.
inductive Item | rootA | rootB | effectA | effectB deriving DecidableEq
def Root : Item → Prop | .rootA => True | .rootB => True | _ => False
def Gives : Item → Item → Prop | .rootA, .effectA => True | .rootA, .effectB => True | _, _ => False
theorem common_origin_not_unique :
  (Root .rootA ∧ Gives .rootA .effectA ∧ Gives .rootA .effectB) ∧
  ¬ (∀ x, Root x → x = Item.rootA) := by
  constructor
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro h
    have e := h .rootB True.intro
    contradiction

-- A universal external determinant over all actual entities includes the
-- purported independent entity. In this precise scope, independence and
-- the universal assumption conflict.
theorem universal_external_warrant_conflicts
  (A : Type) (Actual : A → Prop) (Dependent : A → Prop) (a : A)
  (allDet : ∀ x, Actual x → Dependent x)
  (act : Actual a) (independent : ¬ Dependent a) : False :=
  independent (allDet a act)

#print axioms someAtEveryT_not_fixed
#print axioms sufficient_not_necessary_existence
#print axioms same_complete_determinant_contradiction
#print axioms every_has_prior
#print axioms common_origin_not_unique
#print axioms universal_external_warrant_conflicts
