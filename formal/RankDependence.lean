namespace WaslFasl.RankDependence

inductive Claim where
  | commonGround
  | existence
  | specification

-- A common ground can support two distinct claims without ordering them.
def Prior : Claim → Claim → Prop
  | .commonGround, .existence => True
  | .commonGround, .specification => True
  | _, _ => False

theorem prior_irreflexive (a : Claim) : ¬ Prior a a := by
  cases a <;> intro h <;> exact h

theorem prior_transitive (a b c : Claim) :
    Prior a b → Prior b c → Prior a c := by
  intro hab hbc
  cases a <;> cases b <;> cases c <;>
    first | exact False.elim hab | exact False.elim hbc

theorem joint_support_with_no_order_between_claims :
    Prior .commonGround .existence ∧ Prior .commonGround .specification ∧
    ¬ Prior .existence .specification ∧ ¬ Prior .specification .existence :=
  ⟨True.intro, True.intro, id, id⟩

#print axioms prior_irreflexive
#print axioms prior_transitive
#print axioms joint_support_with_no_order_between_claims

end WaslFasl.RankDependence
