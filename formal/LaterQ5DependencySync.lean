import BookProofs

namespace WaslFasl.LaterQ5DependencySync

theorem strict_cycle_contradicts_irreflexivity
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ {a b c}, prior a b → prior b c → prior a c)
    {a b : A} (hab : prior a b) (hba : prior b a) : False :=
  irrefl a (trans hab hba)

theorem irreflexivity_allows_an_unending_chain :
    ∃ prior : Nat → Nat → Prop,
      (∀ n, ¬ prior n n) ∧
      (∀ n, prior n (n + 1)) :=
  ⟨fun a b => a < b, Nat.lt_irrefl, Nat.lt_succ_self⟩

theorem baseless_complete_constitutive_ground_is_impossible
    {Node : Type} {basis : Node → Prop} {transfer : Node → Node → Prop}
    {target : Node}
    (noBasis : ∀ source, ¬ basis source) :
    ¬ WaslFasl.PriorTwo.Generated basis transfer target := by
  intro generated
  obtain ⟨source, hs⟩ := WaslFasl.PriorTwo.generated_has_basis generated
  exact noBasis source hs

#print axioms strict_cycle_contradicts_irreflexivity
#print axioms irreflexivity_allows_an_unending_chain
#print axioms baseless_complete_constitutive_ground_is_impossible

end WaslFasl.LaterQ5DependencySync
