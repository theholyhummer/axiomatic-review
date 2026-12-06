import BookProofs

namespace WaslFasl.ConnectionsEightAndTwentyOneClosure

namespace W8

structure FirstMatter (Form : Type) where
  admissible : Form → Prop
  accepts : Form → Prop
  acceptsEveryAdmissible : ∀ f, admissible f → accepts f

def IntrinsicBlockingLimit {Form : Type} (m : FirstMatter Form) : Prop :=
  ∃ f, m.admissible f ∧ ¬ m.accepts f

def InfiniteInPossibility {Form : Type} (m : FirstMatter Form) : Prop :=
  ¬ IntrinsicBlockingLimit m

theorem first_matter_has_no_intrinsic_blocking_limit
    {Form : Type} (m : FirstMatter Form) :
    InfiniteInPossibility m := by
  intro h
  obtain ⟨f, hf, hnot⟩ := h
  exact hnot (m.acceptsEveryAdmissible f hf)

theorem potential_infinity_does_not_assert_actual_infinite_realization
    {Form : Type} (m : FirstMatter Form) :
    InfiniteInPossibility m →
      ¬ IntrinsicBlockingLimit m := by
  intro h
  exact h

#print axioms first_matter_has_no_intrinsic_blocking_limit
#print axioms potential_infinity_does_not_assert_actual_infinite_realization

end W8

namespace W21

def UniqueFirst {Matter : Type} (firstMatter : Matter → Prop) : Prop :=
  ∃ m, firstMatter m ∧ ∀ y, firstMatter y → y = m

structure PersistentFirstMatter (Stage Matter : Type) where
  firstMatter : Matter → Prop
  carrier : Stage → Matter
  baseCapacity : Matter → Prop
  unique : UniqueFirst firstMatter
  atEveryStage : ∀ s, firstMatter (carrier s)
  capacityOfFirst : ∀ m, firstMatter m → baseCapacity m

theorem same_first_matter_retains_base_capacity
    {Stage Matter : Type} (p : PersistentFirstMatter Stage Matter) :
    ∃ m, p.firstMatter m ∧ p.baseCapacity m ∧
      ∀ s, p.carrier s = m ∧ p.baseCapacity (p.carrier s) := by
  obtain ⟨m, hm, hunique⟩ := p.unique
  refine ⟨m, hm, p.capacityOfFirst m hm, ?_⟩
  intro s
  have hs : p.carrier s = m := hunique (p.carrier s) (p.atEveryStage s)
  exact ⟨hs, p.capacityOfFirst (p.carrier s) (p.atEveryStage s)⟩

theorem achieved_act_can_remove_its_specific_readiness_while_base_capacity_remains
    {Stage Matter Act : Type}
    (p : PersistentFirstMatter Stage Matter)
    (specificReadiness : Matter → Act → Prop)
    (achieved : Act)
    (readinessRemoved : ∀ s, ¬ specificReadiness (p.carrier s) achieved) :
    ∃ m, p.firstMatter m ∧ p.baseCapacity m ∧
      ∀ s, p.carrier s = m ∧
        p.baseCapacity (p.carrier s) ∧
        ¬ specificReadiness (p.carrier s) achieved := by
  obtain ⟨m, hm, hcap, hall⟩ := same_first_matter_retains_base_capacity p
  refine ⟨m, hm, hcap, ?_⟩
  intro s
  obtain ⟨hs, hc⟩ := hall s
  exact ⟨hs, hc, readinessRemoved s⟩

#print axioms same_first_matter_retains_base_capacity
#print axioms achieved_act_can_remove_its_specific_readiness_while_base_capacity_remains

end W21

end WaslFasl.ConnectionsEightAndTwentyOneClosure
