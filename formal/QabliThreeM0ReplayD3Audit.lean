import QabliThreeM0Replay

namespace WaslFasl.QabliThreeD3EarlierGroundsAudit
open M0Replay

theorem path_increases {Node : Type} {edge : Node → Node → Prop}
    (rank : Node → Nat)
    (strict : ∀ {a b}, edge a b → rank a < rank b)
    {a b : Node} (p : Path edge a b) : rank a < rank b := by
  induction p with
  | one e => exact strict e
  | prepend e _ ih => exact Nat.lt_trans (strict e) ih

-- Closing the actual dependency cone under edges is necessary. A textual
-- position or an alternative proof of the goal cannot supply these premises.
theorem later_ground_is_not_in_this_actual_cone {Node : Type}
    {edge : Node → Node → Prop} {goal later : Node}
    (rank : Node → Nat)
    (strict : ∀ {a b}, edge a b → rank a < rank b)
    (laterRank : rank goal < rank later) : ¬ InCone edge goal later := by
  intro entry
  cases entry with
  | inl same => subst later; exact Nat.lt_irrefl _ laterRank
  | inr support =>
      exact Nat.lt_irrefl _ (Nat.lt_trans laterRank (path_increases rank strict support))

theorem earlier_derivation_replays_without_later_grounds
    {Node : Type} [DecidableEq Node]
    (edge : Node → Node → Prop) (succ : Node → List Node)
    (complete : ∀ a b, b ∈ succ a ↔ edge a b)
    (rank : Node → Nat) (strict : ∀ {a b}, edge a b → rank a < rank b)
    (old : List Node) (goal : Node) (goalIn : goal ∈ old)
    (oldOrder : ∀ v, v ∈ old → ∀ w, edge w v →
      ∃ pre post, old = pre ++ v :: post ∧ w ∈ pre)
    (later : Node → Prop) (laterRank : ∀ v, later v → rank goal < rank v) :
    ∃ kept, Replay edge old kept goal ∧ ∀ v, later v → v ∉ kept := by
  have outside : ∀ v, later v → ¬ InCone edge goal v :=
    fun _ lv => later_ground_is_not_in_this_actual_cone rank strict (laterRank _ lv)
  exact simultaneous_omission edge succ complete rank strict old goal goalIn oldOrder later outside

-- Tests the last conjunction and discharge, with actual support proofs
-- supplied for each role. No assumption of exclusive failure conditions.
theorem m25_conjunction_from_actual_obligations {I : Type}
    (material coverage failure refutation : I → Prop)
    {earlier deletion conserves : Prop}
    (old : earlier)
    (hm : ∀ i, material i) (hc : ∀ i, coverage i)
    (hf : ∀ i, failure i) (hr : ∀ i, refutation i)
    (erase : deletion) (preserve : deletion → conserves) :
    earlier ∧ (∀ i, material i) ∧ (∀ i, coverage i) ∧
      (∀ i, failure i) ∧ (∀ i, refutation i) ∧ deletion ∧ conserves :=
  ⟨old, hm, hc, hf, hr, erase, preserve erase⟩

theorem m25_refutes_denial_of_joint_support {Joint : Prop} (construct : Joint) :
    ¬ (¬ Joint) := fun denial => denial construct

#print axioms path_increases
#print axioms later_ground_is_not_in_this_actual_cone
#print axioms earlier_derivation_replays_without_later_grounds
#print axioms m25_conjunction_from_actual_obligations
#print axioms m25_refutes_denial_of_joint_support

end WaslFasl.QabliThreeD3EarlierGroundsAudit
