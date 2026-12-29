/-- Exact selected foundation: instrumental alternatives, equal or strictly superior with no offset. Actual law determines a performance; natural right allows both alternatives where no law independently requires one. -/
inductive PresOption | a | b deriving DecidableEq
open PresOption
inductive Profile | equal | strict deriving DecidableEq
open Profile

def amount : Profile → PresOption → Nat
| equal, _ => 1
| strict, a => 1
| strict, b => 2

def best (p : Profile) (x : PresOption) : Prop := ∀ y, amount p y ≤ amount p x

def exclusive (x y : PresOption) : Prop := x ≠ y

theorem C1_equal_alternatives : best equal a ∧ best equal b := by
  constructor <;> intro y <;> cases y <;> exact Nat.le_refl 1

theorem C1_strict_no_offset : best strict b ∧ ¬ best strict a := by
  constructor
  · intro y; cases y <;> decide
  · intro h; exact (by decide : ¬ 2 ≤ 1) (h b)

/-- Equal alternatives satisfy the very same required preservation. An exclusive inferior one is forbidden when doing it omits uniquely best preservation. No judgment V(A) assigned as arbitrary data. -/
theorem C1_equal_no_each_and_strict
  (O F Right : Profile → PresOption → Prop) (DutyChooseOne : Prop)
  (mustChooseAnEligible : DutyChooseOne)
  (equalChoiceLiberty : ∀ x, best equal x → Right equal x)
  (rightExcludesSpecificDuty : ∀ p x, Right p x → ¬ O p x)
  (strictBestDetermines : O strict b)
  (omitBestForbidden : ∀ p x y, best p y → exclusive x y → ¬ best p x → F p x)
  (sameMatter : ∀ p x, F p x → ¬ O p x) :
  DutyChooseOne ∧ ¬ O equal a ∧ ¬ O equal b ∧ O strict b ∧ ¬ O strict a := by
  have ab : exclusive a b := by intro h; cases h
  have f := omitBestForbidden strict a b C1_strict_no_offset.1 ab C1_strict_no_offset.2
  have na := rightExcludesSpecificDuty equal a (equalChoiceLiberty a C1_equal_alternatives.1)
  have nb := rightExcludesSpecificDuty equal b (equalChoiceLiberty b C1_equal_alternatives.2)
  exact ⟨mustChooseAnEligible,na,nb,strictBestDetermines,sameMatter strict a f⟩

/-- Natural right in same matter excludes law binding to one option, though physical capacity can remain. -/
theorem C1_right_law_same_matter (Right Duty : Prop) (distinct : Right → ¬Duty) : ¬ (Right ∧ Duty) := fun h => distinct h.1 h.2

/-- C2: no unilateral relinquishment of the only protecting right where others refuse reciprocity, exposure remains and no hope of peace. This is not every case of nonconsent. -/
theorem C2_no_unilateral_loss
  (giveDuty giveForbidden exposed soleMeans noPeace othersRefuse : Prop)
  (h : exposed ∧ soleMeans ∧ noPeace ∧ othersRefuse)
  (preservationLaw : exposed → soleMeans → noPeace → othersRefuse → giveForbidden)
  (noContrary : giveForbidden → ¬giveDuty) : ¬giveDuty :=
  noContrary (preservationLaw h.1 h.2.1 h.2.2.1 h.2.2.2)

/-- C3 direct juridical transfer of the hindering liberty, not loss of physical capacity. If actual benefit requires performance and covenant is not discharged, withholding is the prohibited obstruction. -/
theorem C3_transfer_duty
  (validRightTransfer stillOutstanding workRequired feasible lawfulDuty permissionToHinder physicalCapacity : Prop)
  (v : validRightTransfer) (o : stillOutstanding) (w : workRequired) (f : feasible)
  (effectOfTransfer : validRightTransfer → stillOutstanding → ¬ permissionToHinder)
  (positivePerformance : validRightTransfer → stillOutstanding → workRequired → feasible → lawfulDuty) :
  lawfulDuty ∧ ¬permissionToHinder ∧ (physicalCapacity → physicalCapacity ∧ lawfulDuty ∧ ¬permissionToHinder) := by
  have d := positivePerformance v o w f
  have h := effectOfTransfer v o
  exact ⟨d,h,fun capacity => ⟨capacity,d,h⟩⟩

/-- Actual temporal statuses: a presently completed transaction is not the class of mutual deferred trust. One performed-side ransom also differs from both outstanding. -/
inductive Timing | instant | oneDone | bothDeferred deriving DecidableEq
open Timing

def outstandingCount : Timing → Nat
| instant => 0
| oneDone => 1
| bothDeferred => 2

def bothUnperformed (x : Timing) : Prop := outstandingCount x = 2

theorem C3_instant_oneDone_not_mutualDeferred : ¬ bothUnperformed instant ∧ ¬ bothUnperformed oneDone := by
  refine ⟨?_,?_⟩
  · intro h; change 0 = 2 at h; exact (by decide : ¬(0 = 2)) h
  · intro h; change 1 = 2 at h; exact (by decide : ¬(1 = 2)) h

/-- A new reasonable fear is an exposure to RISK, not certainty of actual loss. If a still-valid bilateral deferred covenant in nature obliged first performance, but the new risk makes such performance prohibited by natural preservation law, its validity cannot be retained. -/
theorem C3_new_reasonable_risk_voids
  (V O F N Both NoPower NewReasonableFear ActualLoss : Prop)
  (h : N ∧ Both ∧ NoPower ∧ NewReasonableFear)
  (validBindsFirst : V → O)
  (rationalExposureProhibition : N → Both → NoPower → NewReasonableFear → F)
  (sameLawMatter : F → ¬O) : (¬V) ∧ (ActualLoss → ¬V) ∧ (¬ActualLoss → ¬V) := by
  have nv : ¬V := fun v => (sameLawMatter (rationalExposureProhibition h.1 h.2.1 h.2.2.1 h.2.2.2)) (validBindsFirst v)
  exact ⟨nv,fun _ => nv,fun _ => nv⟩

/-- C3/5: lawful common jurisdiction plus sufficient force removes that particular reasonable fear for eligible object; no such power transfers the inalienable right merely by capacity. -/
theorem C3_commonPowerScoped
  (rightPower Force Eligible Fear : Prop)
  (r : rightPower) (f : Force) (e : Eligible)
  (removesSpecificFear : rightPower → Force → Eligible → ¬Fear) : ¬Fear := removesSpecificFear r f e

theorem C3_power_cannot_alienate
  (rightPower Force Inalienable Transfer : Prop)
  (r : rightPower) (f : Force) (h : Inalienable)
  (transferRequiresAlienable : Inalienable → ¬Transfer) : rightPower ∧ Force ∧ ¬Transfer :=
  ⟨r,f,transferRequiresAlienable h⟩

/-- Ransom prior actual benefit and lawful transferable remaining obligation, no release; original fear itself not a nullity condition. -/
theorem C3_ransom_prior_performance
  (priorBenefit CanDeliver TransferRight Lawful NoRelease FearAtContract V O : Prop)
  (h : priorBenefit ∧ CanDeliver ∧ TransferRight ∧ Lawful ∧ NoRelease)
  (actualEligibleValid : priorBenefit → CanDeliver → TransferRight → Lawful → V)
  (validBinds : V → NoRelease → O) : V ∧ O ∧ (FearAtContract → FearAtContract ∧ V ∧ O) := by
  have v := actualEligibleValid h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have o := validBinds v h.2.2.2.2
  exact ⟨v,o,fun fear => ⟨fear,v,o⟩⟩

/-- C3/8: if that performance is requisite for the specified settlement, its omission defeats fulfillment of that specified aim, not universal renewed public war. Contractual violation is independent of discovery. -/
theorem C3_settlement_and_violation
  (Settled Performed Bound Violation Discovered : Prop)
  (necessaryToSettlement : Settled → Performed)
  (notPerformed : ¬Performed)
  (standingRight : Bound)
  (breachOfStandingRight : Bound → ¬Performed → Violation) : ¬Settled ∧ Violation ∧ (Discovered → Violation) ∧ (¬Discovered → Violation) := by
  have v := breachOfStandingRight standingRight notPerformed
  exact ⟨fun s => notPerformed (necessaryToSettlement s),v,fun _ => v,fun _ => v⟩

#print axioms C1_equal_alternatives
#print axioms C1_strict_no_offset
#print axioms C1_equal_no_each_and_strict
#print axioms C1_right_law_same_matter
#print axioms C2_no_unilateral_loss
#print axioms C3_transfer_duty
#print axioms C3_instant_oneDone_not_mutualDeferred
#print axioms C3_new_reasonable_risk_voids
#print axioms C3_commonPowerScoped
#print axioms C3_power_cannot_alienate
#print axioms C3_ransom_prior_performance
#print axioms C3_settlement_and_violation
