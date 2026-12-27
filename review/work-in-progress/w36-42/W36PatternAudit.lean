-- W36 local pattern inference, corresponding to actual steps 19–29.
-- The major premise D -> P is the definition of appearance-pattern;
-- I -> D is the role of distinction in a determinate included appearance.
theorem pattern_of_determinate_inclusion
  {I D P : Prop} (id : I → D) (dp : D → P) (i : I) : P :=
  dp (id i)
theorem pattern_with_explicit_division
  {I D P : Prop} (id : I → D) (dp : D → P)
  (i : I) (casesD : D ∨ ¬ D) (notP : ¬ P) : False := by
  cases casesD with
  | inl d => exact notP (dp d)
  | inr nd => exact nd (id i)
-- A useful role in determinate inclusion is enough to refute denial
-- of every useful role. It says nothing about all laws or metaphysical
-- explanatory completeness.
theorem one_useful_role_refutes_total_negation
  {R : Type} {Useful : R → Prop}
  (r : R) (witness : Useful r) : ¬ (∀ x, ¬ Useful x) :=
  fun allDeny => allDeny r witness

#print axioms pattern_of_determinate_inclusion
#print axioms pattern_with_explicit_division
#print axioms one_useful_role_refutes_total_negation
