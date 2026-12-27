import Init
namespace W08UniformRuleAndRole

/- The distinction in W08/first proof is a distinction of roles in the
   exact relation, not an inequality of bearers. A same-bearer judgment
   is a counterexample to the stronger numerical interpretation. -/
inductive Role where
  | conceptual
  | instance
  deriving DecidableEq
structure Taken (A : Type) where
  bearer : A
  role : Role

theorem roles_not_identical {A : Type} (x y : A) :
    Taken.mk x Role.conceptual ≠ Taken.mk y Role.instance := by
  intro h
  have hr := congrArg Taken.role h
  cases hr

theorem role_difference_compatible_with_bearer_identity {A : Type} (x : A) :
    (Taken.mk x Role.conceptual).bearer = (Taken.mk x Role.instance).bearer ∧
    Taken.mk x Role.conceptual ≠ Taken.mk x Role.instance :=
  ⟨rfl, roles_not_identical x x⟩

/- W08/VI: The notion of one abstracted meaning at the level of a
   shared rule is given by composition, not by postulating a common
   entity or a prior successful abstraction. The rule determines the
   judgment for each material ground; ground values may differ. -/
def takeRule {E G : Type} (ground : E → G) (rule : G → Prop) : E → Prop :=
  fun e => rule (ground e)

theorem takeRule_adequate {E G : Type}
    (ground : E → G) (rule : G → Prop) (e : E) :
    takeRule ground rule e ↔ rule (ground e) :=
  Iff.rfl

theorem one_meaning_all_subjects {E G : Type}
    (ground : E → G) (rule : G → Prop) (subjects : E → Prop)
    (h : ∀ e, subjects e → rule (ground e)) :
    ∃ meaning : E → Prop,
      (∀ e, meaning e ↔ rule (ground e)) ∧
      (∀ e, subjects e → meaning e) := by
  refine ⟨takeRule ground rule, ?_, ?_⟩
  · intro e
    exact takeRule_adequate ground rule e
  · intro e he
    exact h e he

theorem distinct_ground_does_not_obstruct_common_rule {E G : Type}
    (ground : E → G) (rule : G → Prop) (x y : E)
    (hx : rule (ground x)) (hy : rule (ground y))
    (hd : ground x ≠ ground y) :
    ∃ meaning : E → Prop, meaning x ∧ meaning y ∧ ground x ≠ ground y :=
  ⟨takeRule ground rule, hx, hy, hd⟩

/- A common truth-rule is not sufficient to infer identity (or
   any specified physical/ontological common nature) of grounds. -/
inductive G where
  | left
  | right
def ground : Bool → G
  | false => .left
  | true => .right
def accepts (_ : G) : Prop := True

theorem distinct_actual_grounds :
    ∃ meaning : Bool → Prop, meaning false ∧ meaning true ∧
      ground false ≠ ground true :=
  distinct_ground_does_not_obstruct_common_rule ground accepts false true
    True.intro True.intro (by intro h; cases h)

/- W08/VIII: the intension of existence as a predicate of its
   subjects is recovered from actuality. This is a structural
   operation on the rule; it is not a psychological thesis
   concerning the chronology of a person's acquisition. -/
def existenceMeaning {E : Type} (actual : E → Prop) : E → Prop :=
  takeRule id actual

theorem existenceMeaning_adequate {E : Type} (actual : E → Prop) :
    ∀ e, existenceMeaning actual e ↔ actual e := by
  intro e
  exact Iff.rfl

#print axioms roles_not_identical
#print axioms role_difference_compatible_with_bearer_identity
#print axioms takeRule_adequate
#print axioms one_meaning_all_subjects
#print axioms distinct_ground_does_not_obstruct_common_rule
#print axioms distinct_actual_grounds
#print axioms existenceMeaning_adequate
end W08UniformRuleAndRole
