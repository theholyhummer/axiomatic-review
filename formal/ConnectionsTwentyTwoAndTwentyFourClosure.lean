import BookProofs

namespace WaslFasl.ConnectionsTwentyTwoAndTwentyFourClosure

namespace W22

structure Appearance where
  actualLimit : Nat

theorem every_actual_appearance_has_a_finite_limit
    (a : Appearance) :
    ∃ n : Nat, a.actualLimit = n :=
  ⟨a.actualLimit, rfl⟩

structure PotentialSuccession (Stage : Type) where
  canContinue : Stage → Prop
  persistent : ∀ s, canContinue s

def HasFinalStop {Stage : Type} (s : PotentialSuccession Stage) : Prop :=
  ∃ x, ¬ s.canContinue x

def TypeInfiniteByNontermination {Stage : Type}
    (s : PotentialSuccession Stage) : Prop :=
  ¬ HasFinalStop s

theorem persistent_capacity_excludes_final_type_stop
    {Stage : Type} (s : PotentialSuccession Stage) :
    TypeInfiniteByNontermination s := by
  intro h
  obtain ⟨x, hx⟩ := h
  exact hx (s.persistent x)

theorem repeated_type_names_are_compatible_with_nonterminal_succession :
    ∃ kind : Nat → Unit, (∀ n, kind n = ()) ∧
      (∀ n, ∃ m, n < m ∧ kind m = kind n) := by
  refine ⟨fun _ => (), ?_, ?_⟩
  · intro n
    rfl
  · intro n
    refine ⟨Nat.succ n, Nat.lt_succ_self n, ?_⟩
    rfl

#print axioms every_actual_appearance_has_a_finite_limit
#print axioms persistent_capacity_excludes_final_type_stop
#print axioms repeated_type_names_are_compatible_with_nonterminal_succession

end W22

namespace W24

def TypeQuiddityKey (Limit Readiness : Type) :=
  Limit × Readiness

theorem type_quiddity_is_stable_to_the_extent_limit_and_readiness_are_stable
    {Limit Readiness : Type}
    (l1 l2 : Limit) (r1 r2 : Readiness)
    (sameLimit : l1 = l2) (sameReadiness : r1 = r2) :
    ((l1, r1) : TypeQuiddityKey Limit Readiness) =
      ((l2, r2) : TypeQuiddityKey Limit Readiness) := by
  cases sameLimit
  cases sameReadiness
  rfl

theorem an_appearance_limit_alone_does_not_determine_the_full_type_quiddity_key
    {Limit Readiness : Type}
    (l : Limit) (r1 r2 : Readiness) (different : r1 ≠ r2) :
    ((l, r1) : TypeQuiddityKey Limit Readiness) ≠
      ((l, r2) : TypeQuiddityKey Limit Readiness) := by
  intro same
  exact different (congrArg Prod.snd same)

#print axioms type_quiddity_is_stable_to_the_extent_limit_and_readiness_are_stable
#print axioms an_appearance_limit_alone_does_not_determine_the_full_type_quiddity_key

end W24

end WaslFasl.ConnectionsTwentyTwoAndTwentyFourClosure
