namespace ProductiveTail
universe u

-- Raw positive P0 core witness: the input and its exact refuter cannot
-- occur together in one typed operation. This is not a claim that
-- arbitrary P(k) is true merely because no refuter has appeared.
def P0 (D : Nat → Prop) (k : Nat) : Prop := ¬ (D k ∧ (D k → False))
theorem rawP0 (D : Nat → Prop) (k : Nat) : P0 D k :=
  fun w => w.2 w.1

def Tail (P : Nat → Prop) (n : Nat) : Prop := ∀ k, n ≤ k → P k

theorem fullHead {P : Nat → Prop} {n : Nat} (q : Tail P n) : P n :=
  q n (Nat.le_refl _)

theorem fullTail {P : Nat → Prop} {n : Nat} (q : Tail P n) : Tail P (n+1) :=
  fun k h => q k (Nat.le_trans (Nat.le_succ n) h)

theorem fullMerge {P : Nat → Prop} {n : Nat} (head : P n)
    (tail : Tail P (n+1)) : Tail P n := by
  intro k h
  rcases Nat.eq_or_lt_of_le h with eq | lt
  · exact eq ▸ head
  · exact tail k (Nat.succ_le_of_lt lt)

theorem exact_tail_decomposition (P : Nat → Prop) (n : Nat) :
    Tail P n ↔ P n ∧ Tail P (n+1) :=
  ⟨fun q => ⟨fullHead q, fullTail q⟩,fun q => fullMerge q.1 q.2⟩

-- Productive pointwise traversal. It visits only the finite distance,
-- and all raw witnesses are verified, without earlier normative H.
def evaluateDistance {P : Nat → Prop} (raw : ∀ k, P k) (n gap : Nat) : P (n+gap) :=
  Nat.rec (motive := fun g => ∀ n, P (n+g))
    (fun n => raw n)
    (fun g ih n =>
      ((Nat.succ_add n g).trans (Nat.add_succ n g).symm) ▸ (ih (n+1)))
    gap n

theorem exact_distance_exists {n k : Nat} (hk : n ≤ k) : ∃ gap, n+gap = k := by
  induction hk with
  | refl => exact ⟨0,rfl⟩
  | @step m _ ih =>
    rcases ih with ⟨gap,eq⟩
    exact ⟨gap+1,(Nat.add_succ n gap).trans (congrArg Nat.succ eq)⟩

theorem whole_from_productive_raw_family {P : Nat → Prop} (raw : ∀ k, P k)
    (n : Nat) : Tail P n := by
  intro k hk
  rcases exact_distance_exists hk with ⟨gap,eq⟩
  exact eq ▸ (evaluateDistance raw n gap)

theorem all_exact_universal_P0_tail_witnesses (D : Nat → Prop) (n : Nat) :
    Tail (P0 D) n :=
  whole_from_productive_raw_family (rawP0 D) n

theorem full_universal_refutation_excluded {D : Nat → Prop} {n : Nat}
    (rebut : Tail (P0 D) n → False) : False :=
  rebut (all_exact_universal_P0_tail_witnesses D n)

-- Normative positive right and exact original source roles are separate
-- from the foregoing proof of the universal CONTENT.
def A {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  H t ∧ ∀ s, ¬N s t
inductive Path {α : Type u} (N : α → α → Prop) : α → α → Prop
| refl (t : α) : Path N t t
| append {s t v} : Path N s t → N t v → Path N s v
def B {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  ∃ s, A H N s ∧ Path N s t

-- Native Q4 t3/M6/9 requires joint permission, actual operation,
-- and separately verified criterion of strict H in the exact direction.
theorem positive_whole_from_actual_productive_witness {α : Type u} {H : α → Prop}
    {P : Nat → Prop} {n : Nat} {p : α} {Joint Work : Prop}
    (raw : ∀ k, P k) (admitted : Joint) (performed : Work)
    (strictCriterion : Tail P n → Joint → Work → H p) : H p :=
  strictCriterion (whole_from_productive_raw_family raw n) admitted performed

-- If this whole verified witness is the actual earlier grant's own
-- operative positive matter, and its source roles exhaust actual
-- rights with none working, THAT earlier occurrence is A.
theorem direct_whole_grant {α : Type u} {H : α → Prop} {N : α → α → Prop}
    {P : Nat → Prop} {n : Nat} {p : α} {Joint Work : Prop}
    {RightSlot : α → Prop}
    (raw : ∀ k, P k) (admitted : Joint) (performed : Work)
    (strictCriterion : Tail P n → Joint → Work → H p)
    (roles : ∀ x, N x p → RightSlot x)
    (noneWorks : ∀ x, ¬ RightSlot x) : A H N p :=
  ⟨positive_whole_from_actual_productive_witness raw admitted performed strictCriterion,
   fun x edge => noneWorks x (roles x edge)⟩

theorem productive_prior_actual_use_connects {α : Type u} {H : α → Prop}
    {N : α → α → Prop} {P : Nat → Prop} {n : Nat} {p t : α}
    {Joint Work : Prop} {RightSlot : α → Prop}
    (raw : ∀ k, P k) (admitted : Joint) (performed : Work)
    (strictCriterion : Tail P (n+1) → Joint → Work → H p)
    (roles : ∀ x, N x p → RightSlot x)
    (noneWorks : ∀ x, ¬ RightSlot x) (edge : N p t) : B H N t :=
  ⟨p,direct_whole_grant raw admitted performed strictCriterion roles noneWorks,
   .append (.refl p) edge⟩

-- Mixed grant soundness is distinct: head content and actual earlier
-- ENTIRE tail right consumed under a separately warranted norm law.
theorem authorized_mixed_whole_grant {α : Type u} {H : α → Prop}
    {P : Nat → Prop} {n : Nat} {s t : α} {Joint Work : Prop}
    (rawHead : P n) (previousRight : H s) (actualJoint : Joint) (performed : Work)
    (normLaw : P n → H s → Joint → Work → H t) : H t :=
  normLaw rawHead previousRight actualJoint performed

theorem mixed_has_exact_whole_content {P : Nat → Prop} {n : Nat}
    (head : P n) (tailWitness : Tail P (n+1)) : Tail P n :=
  fullMerge head tailWitness

-- Necessity under the *actual* direct-source interpretation of the
-- constructive earlier token, not an equality of proposition contents.
theorem direct_source_used_in_tail_transfer {α : Type u} {H : α → Prop}
    {N : α → α → Prop} {P : Nat → Prop} {n : Nat} {p t : α}
    {Joint Work : Prop} {Slot : α → Prop}
    (raw : ∀ k, P k) (admitted : Joint) (performed : Work)
    (criterion : Tail P (n+1) → Joint → Work → H p)
    (roles : ∀ x,N x p → Slot x) (noEarlierRight : ∀ x, ¬ Slot x)
    (actualPriorUse : N p t) :
    A H N p ∧ B H N t :=
  ⟨direct_whole_grant raw admitted performed criterion roles noEarlierRight,
   productive_prior_actual_use_connects raw admitted performed criterion roles noEarlierRight actualPriorUse⟩

end ProductiveTail

#print axioms ProductiveTail.evaluateDistance
#print axioms ProductiveTail.rawP0
#print axioms ProductiveTail.fullHead
#print axioms ProductiveTail.fullTail
#print axioms ProductiveTail.fullMerge
#print axioms ProductiveTail.exact_tail_decomposition
#print axioms ProductiveTail.exact_distance_exists
#print axioms ProductiveTail.whole_from_productive_raw_family
#print axioms ProductiveTail.all_exact_universal_P0_tail_witnesses
#print axioms ProductiveTail.full_universal_refutation_excluded
#print axioms ProductiveTail.positive_whole_from_actual_productive_witness
#print axioms ProductiveTail.direct_whole_grant
#print axioms ProductiveTail.productive_prior_actual_use_connects
#print axioms ProductiveTail.authorized_mixed_whole_grant
#print axioms ProductiveTail.mixed_has_exact_whole_content
#print axioms ProductiveTail.direct_source_used_in_tail_transfer
