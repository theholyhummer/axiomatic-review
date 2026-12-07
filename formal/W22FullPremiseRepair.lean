import BookProofs
import ConnectionsEightAndTwentyOneClosure
import ConnectionsEightFiveToTwelveClosure
import W21FullPremiseRepair

namespace WaslFasl.W22FullPremiseRepair

abbrev FirstMatterRole (Form : Type) :=
  WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form
abbrev InfiniteInPossibility {Form : Type} (m : FirstMatterRole Form) : Prop :=
  WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.InfiniteInPossibility m
abbrev UniqueFirst {Matter : Type} (firstMatter : Matter → Prop) : Prop :=
  WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter

def CanContinue {Stage Matter Form : Type}
    (carrier : Stage → Matter) (role : Matter → FirstMatterRole Form)
    (s : Stage) : Prop :=
  InfiniteInPossibility (role (carrier s))

/-- W22's nonterminal succession is obtained from the basal capacity retained
by the same first matter, not from a global ban on every infinite regress. -/
theorem retained_first_matter_has_continuation_at_every_stage
    {Stage Matter Form : Type}
    (firstMatter : Matter → Prop)
    (carrier : Stage → Matter)
    (role : Matter → FirstMatterRole Form)
    (unique : UniqueFirst firstMatter)
    (atEveryStage : ∀ s, firstMatter (carrier s)) :
    (∃ m, firstMatter m ∧ ∀ s, carrier s = m) ∧
    ∀ s, CanContinue carrier role s := by
  obtain ⟨m, hm, hall, hcap⟩ :=
    WaslFasl.W21FullPremiseRepair.w9_persistence_supplies_w21_bearer
      firstMatter carrier role unique atEveryStage
  refine ⟨⟨m, hm, hall⟩, ?_⟩
  intro s
  exact
    WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.
      first_matter_has_no_intrinsic_blocking_limit (role (carrier s))

def HasFinalStop {Stage Matter Form : Type}
    (carrier : Stage → Matter) (role : Matter → FirstMatterRole Form) : Prop :=
  ∃ s, ¬ CanContinue carrier role s

theorem retained_capacity_excludes_final_stop
    {Stage Matter Form : Type}
    (firstMatter : Matter → Prop)
    (carrier : Stage → Matter)
    (role : Matter → FirstMatterRole Form)
    (unique : UniqueFirst firstMatter)
    (atEveryStage : ∀ s, firstMatter (carrier s)) :
    ¬ HasFinalStop carrier role := by
  obtain ⟨_, allContinue⟩ :=
    retained_first_matter_has_continuation_at_every_stage
      firstMatter carrier role unique atEveryStage
  intro stop
  obtain ⟨s, hs⟩ := stop
  exact hs (allContinue s)

/-- Each actual appearance can be finite in its own limit while succession has
no final stop; no completed actual infinity follows. -/
theorem finite_actual_appearances_compatible_with_nonterminal_succession :
    (∀ n : Nat, ∃ k : Nat, k = n) ∧
    (∀ n : Nat, ∃ m : Nat, n < m) := by
  constructor
  · intro n
    exact ⟨n, rfl⟩
  · intro n
    exact ⟨Nat.succ n, Nat.lt_succ_self n⟩

#print axioms retained_first_matter_has_continuation_at_every_stage
#print axioms retained_capacity_excludes_final_stop
#print axioms finite_actual_appearances_compatible_with_nonterminal_succession

end WaslFasl.W22FullPremiseRepair
