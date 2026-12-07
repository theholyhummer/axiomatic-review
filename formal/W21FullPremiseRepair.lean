import BookProofs
import ConnectionsEightAndTwentyOneClosure
import ConnectionsEightFiveToTwelveClosure

namespace WaslFasl.W21FullPremiseRepair

abbrev FirstMatterRole (Form : Type) :=
  WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form
abbrev InfiniteInPossibility {Form : Type} (m : FirstMatterRole Form) : Prop :=
  WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.InfiniteInPossibility m
abbrev UniqueFirst {Matter : Type} (firstMatter : Matter → Prop) : Prop :=
  WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter

theorem first_role_has_unbounded_possibility
    {Form : Type} (m : FirstMatterRole Form) :
    InfiniteInPossibility m := by
  intro blocked
  obtain ⟨form, admissible, rejected⟩ := blocked
  exact rejected (m.acceptsEveryAdmissible form admissible)

/-- W21 from the repaired W8.5/W9 material.  The bearer is the numerically
unique first matter present at every stage; its basal capacity follows from
the definition of first matter itself.  No terminal-bearer theorem from Q7 is
used. -/
theorem persistent_first_matter_from_w85_w9
    {Stage Matter Form : Type}
    (firstMatter : Matter → Prop)
    (carrier : Stage → Matter)
    (role : Matter → FirstMatterRole Form)
    (unique : UniqueFirst firstMatter)
    (atEveryStage : ∀ s, firstMatter (carrier s)) :
    ∃ m, firstMatter m ∧ InfiniteInPossibility (role m) ∧
      ∀ s, carrier s = m ∧ InfiniteInPossibility (role (carrier s)) := by
  obtain ⟨m, hm, hunique⟩ := unique
  refine ⟨m, hm,
    first_role_has_unbounded_possibility (role m), ?_⟩
  intro s
  have hs : carrier s = m := hunique (carrier s) (atEveryStage s)
  exact ⟨hs,
    first_role_has_unbounded_possibility (role (carrier s))⟩

/-- The same result factored through W9's persistence theorem explicitly. -/
theorem w9_persistence_supplies_w21_bearer
    {Stage Matter Form : Type}
    (firstMatter : Matter → Prop)
    (carrier : Stage → Matter)
    (role : Matter → FirstMatterRole Form)
    (unique : UniqueFirst firstMatter)
    (atEveryStage : ∀ s, firstMatter (carrier s)) :
    ∃ m, firstMatter m ∧
      (∀ s, carrier s = m) ∧
      InfiniteInPossibility (role m) := by
  obtain ⟨m, hm, hunique⟩ := unique
  have hall : ∀ s, carrier s = m := by
    intro s
    exact hunique (carrier s) (atEveryStage s)
  exact ⟨m, hm, hall,
    first_role_has_unbounded_possibility (role m)⟩

/-- Actualization of one determinate act can remove that act's specific
readiness while the basal first-matter capacity remains. -/
theorem achieved_act_removes_specific_readiness_not_base_capacity
    {Stage Matter Form Act : Type}
    (firstMatter : Matter → Prop)
    (carrier : Stage → Matter)
    (role : Matter → FirstMatterRole Form)
    (unique : UniqueFirst firstMatter)
    (atEveryStage : ∀ s, firstMatter (carrier s))
    (specificReadiness : Matter → Act → Prop)
    (achieved : Act)
    (readinessRemoved : ∀ s, ¬ specificReadiness (carrier s) achieved) :
    ∃ m, firstMatter m ∧ InfiniteInPossibility (role m) ∧
      ∀ s, carrier s = m ∧
        InfiniteInPossibility (role (carrier s)) ∧
        ¬ specificReadiness (carrier s) achieved := by
  obtain ⟨m, hm, hcap, hall⟩ :=
    persistent_first_matter_from_w85_w9
      firstMatter carrier role unique atEveryStage
  refine ⟨m, hm, hcap, ?_⟩
  intro s
  obtain ⟨hs, hscap⟩ := hall s
  exact ⟨hs, hscap, readinessRemoved s⟩

/-- A finite or completed local act is therefore not the premise from which
persistence is inferred.  Persistence comes from numerical first-matter
identity across stages. -/
theorem local_actualization_countermodel_misses_w9_persistence
    (carrier : Bool → Bool)
    (different : carrier false ≠ carrier true) :
    ¬ ∃ m, ∀ s, carrier s = m := by
  intro h
  obtain ⟨m, hall⟩ := h
  exact different ((hall false).trans (hall true).symm)

#print axioms persistent_first_matter_from_w85_w9
#print axioms w9_persistence_supplies_w21_bearer
#print axioms achieved_act_removes_specific_readiness_not_base_capacity
#print axioms local_actualization_countermodel_misses_w9_persistence

end WaslFasl.W21FullPremiseRepair
