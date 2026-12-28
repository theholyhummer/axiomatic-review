import Init

set_option warningAsError true

namespace MiracleAutonomy

/-- This is the original target's notion of independent differentia:
an additional distinction despite identity of the actual event's complete
constitution/origin profile and all its pertinent relational determinations.
Ordinary intrinsic and sign predicates are not denied. -/
abbrev Profile (I R : Type) := I × R

def IndependentDifference {I R : Type} (M : Profile I R → Prop) : Prop :=
  ∃ x y : Profile I R, x.1 = y.1 ∧ x.2 = y.2 ∧ M x ∧ ¬ M y

theorem identical_profiles {I R : Type} (M : Profile I R → Prop)
    (x y : Profile I R)
    (sameIntrinsic : x.1 = y.1) (sameRelational : x.2 = y.2) :
    M x ↔ M y := by
  have xy : x = y := Prod.ext sameIntrinsic sameRelational
  cases xy
  exact Iff.rfl

theorem independent_differentia_impossible {I R : Type}
    (M : Profile I R → Prop) : ¬ IndependentDifference M := by
  intro h
  rcases h with ⟨x,y,hi,hr,hx,hny⟩
  exact hny ((identical_profiles M x y hi hr).mp hx)

/-- Actual role division.  The labels concern the claimed distinguishing
work, not names of philosophical schools or unknown causal mechanisms. -/
inductive GroundRole
  | incompatibleWithComplete
  | determinesOccurrence
  | constitutiveState
  | relational
  | noDistinction
  deriving DecidableEq

def classifyRole (contraryComplete occurs constitutive relation : Bool) : GroundRole :=
  if contraryComplete then .incompatibleWithComplete
  else if occurs then .determinesOccurrence
  else if constitutive then .constitutiveState
  else if relation then .relational
  else .noDistinction

theorem role_exhaustive (c o i r : Bool) :
    classifyRole c o i r = .incompatibleWithComplete ∨
    classifyRole c o i r = .determinesOccurrence ∨
    classifyRole c o i r = .constitutiveState ∨
    classifyRole c o i r = .relational ∨
    classifyRole c o i r = .noDistinction := by
  cases c <;> cases o <;> cases i <;> cases r <;> decide

theorem role_disjoint (c o i r : Bool) (x y : GroundRole)
    (hx : classifyRole c o i r = x) (hy : classifyRole c o i r = y) :
    x = y :=
  hx.symm.trans hy

/-- m4: the same respect of privation cannot be a sufficient proof
of actual possession while privation is preserved. -/
theorem power_as_privation_not_the_sufficient_actuality (Act : Prop)
    (privation : ¬ Act) (producesActuality : Act) : False :=
  privation producesActuality

/-- m5: possibility in itself is the two negated intrinsic entailments.
It does not establish a universal exterior cause. -/
def IntrinsicPossible (EntailsExistence EntailsNonexistence : Prop) : Prop :=
  ¬ EntailsExistence ∧ ¬ EntailsNonexistence

theorem possibility_not_intrinsic_positive_entailment (E N : Prop)
    (h : IntrinsicPossible E N) : ¬ E :=
  h.1

theorem possibility_not_intrinsic_negative_entailment (E N : Prop)
    (h : IntrinsicPossible E N) : ¬ N :=
  h.2

/-- m6–7/t4/t6: completeness means actual sufficiency in the fixed
respect, not a mere collection of necessary conditions. -/
def CompleteGround (G A : Prop) : Prop := G → A

theorem preserved_complete_ground (G A : Prop)
    (g : G) (sufficient : CompleteGround G A) : A :=
  sufficient g

theorem ontological_break_impossible (G A : Prop)
    (g : G) (completeForContrary : CompleteGround G (¬ A))
    (claimedBreak : A) : False :=
  completeForContrary g claimedBreak

theorem necessary_condition_not_complete_ground :
    ¬ (∀ G A : Prop, (A → G) → (G → A)) := by
  intro h
  exact h True False (fun u => False.elim u) True.intro

/-- m11: necessity in the asserted sign relation.  This leaves open
whether the relation is independently established. -/
theorem genuine_sign_entails (S D : Prop) (s : S) (sign : S → D) : D :=
  sign s

theorem genuine_sign_not_contrary (S D : Prop) (s : S)
    (sign : S → D) (notD : ¬ D) : False :=
  notD (sign s)

/-- The original note admits differentiated relational labels. A model
shows that real sign relations can distinguish while the intrinsic event
profile is unchanged; they do not furnish a distinct autonomous grade. -/
theorem relational_classification_consistent :
    ∃ (x y : Profile Unit Bool),
      x.1 = y.1 ∧ x.2 = true ∧ y.2 = false :=
  ⟨((),true), ((),false), rfl, rfl, rfl⟩

theorem relational_predicate_is_not_an_autonomous_grade {I R : Type}
    (Q : R → Prop) :
    ¬ IndependentDifference (fun x : Profile I R => Q x.2) :=
  independent_differentia_impossible _

theorem intrinsic_predicate_is_not_an_autonomous_grade {I R : Type}
    (Q : I → Prop) :
    ¬ IndependentDifference (fun x : Profile I R => Q x.1) :=
  independent_differentia_impossible _

theorem composed_predicate_not_autonomous {I R : Type}
    (P Q : Profile I R → Prop) :
    ¬ IndependentDifference (fun x => P x ∧ Q x) :=
  independent_differentia_impossible _

#print axioms identical_profiles
#print axioms independent_differentia_impossible
#print axioms role_exhaustive
#print axioms role_disjoint
#print axioms power_as_privation_not_the_sufficient_actuality
#print axioms possibility_not_intrinsic_positive_entailment
#print axioms possibility_not_intrinsic_negative_entailment
#print axioms preserved_complete_ground
#print axioms ontological_break_impossible
#print axioms necessary_condition_not_complete_ground
#print axioms genuine_sign_entails
#print axioms genuine_sign_not_contrary
#print axioms relational_classification_consistent
#print axioms relational_predicate_is_not_an_autonomous_grade
#print axioms intrinsic_predicate_is_not_an_autonomous_grade
#print axioms composed_predicate_not_autonomous

end MiracleAutonomy
