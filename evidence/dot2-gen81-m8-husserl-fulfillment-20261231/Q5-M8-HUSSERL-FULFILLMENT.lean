namespace HusserlFulfillment

universe u v
def A {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  H t ∧ ∀ s, ¬ N s t

inductive Path {α : Type u} (N : α → α → Prop) : α → α → Prop
| refl (t : α) : Path N t t
| append {s t u} : Path N s t → N t u → Path N s u

def B {α : Type u} (H : α → Prop) (N : α → α → Prop) (t : α) : Prop :=
  ∃ s, A H N s ∧ Path N s t

-- A complete *specified* receipt may contain arbitrarily many nominal/material
-- slots; its working right slots are tracked independently.
theorem full_content_from_material {ι : Type v} {Material : ι → Prop}
    {p : Prop} (w : ∀ i, Material i) (f : (∀ i, Material i) → p) : p := f w

theorem full_content_excludes_contrary {ι : Type v} {Material : ι → Prop}
    {p : Prop} (w : ∀ i, Material i) (f : (∀ i, Material i) → p)
    (contrary : ¬ p) : False := contrary (f w)

-- The comparative criterion, actual supply and exhaustive right-role record
-- are verified for the given original work, not inferred from mere full content.
theorem direct_complex_receipt {α : Type u} {ι : Type v}
    {H : α → Prop} {N : α → α → Prop} {t : α}
    {Material : ι → Prop} {performed : Prop} {rightSlot : α → Prop}
    (w : ∀ i, Material i) (actual : performed)
    (crit : (∀ i, Material i) → performed → H t)
    (roles : ∀ s, N s t → rightSlot s)
    (onlyMaterial : ∀ s, ¬ rightSlot s) : A H N t :=
  ⟨crit w actual, fun s n => onlyMaterial s (roles s n)⟩

theorem original_direct_connection {α : Type u} {H : α → Prop}
    {N : α → α → Prop} {t : α} (a : A H N t) : B H N t :=
  ⟨t, a, .refl t⟩

theorem original_foundation_connection {α : Type u} {H : α → Prop}
    {N : α → α → Prop} {s t : α} (a : A H N s) (n : Path N s t) : B H N t :=
  ⟨s, a, n⟩

theorem exact_fulfillment_route_supplies_origin {α : Type u} {ι : Type v}
    {H : α → Prop} {N : α → α → Prop} {s t : α}
    {Material : ι → Prop} {performed : Prop} {rightSlot : α → Prop}
    (w : ∀ i, Material i) (actual : performed)
    (crit : (∀ i, Material i) → performed → H s)
    (roles : ∀ z, N z s → rightSlot z)
    (onlyMaterial : ∀ z, ¬ rightSlot z)
    (actualPath : Path N s t) : B H N t :=
  original_foundation_connection (direct_complex_receipt w actual crit roles onlyMaterial) actualPath

theorem actual_mixed_cannot_itself_be_A {α : Type u} {H : α → Prop}
    {N : α → α → Prop} {s t : α} (n : N s t) : ¬ A H N t :=
  fun h => h.2 s n

-- Concrete complete mathematical target with two actual nominal/material items.
def P := 2 + 2 = 4
def Q := 3 + 3 = 6
def Claim := P ∧ Q
theorem pTrue : P := rfl
theorem qTrue : Q := rfl
theorem claimTrue : Claim := ⟨pTrue,qTrue⟩

inductive Node
| prior | direct | mixed
deriving DecidableEq, Repr

def Content : Node → Prop
| .prior => Q
| .direct => Claim
| .mixed => Claim

structure Stage where
  pPresented : Bool
  qPresented : Bool
  wholeSynthesized : Bool
  priorPerformed : Bool
  directPerformed : Bool
  mixedPerformed : Bool
deriving DecidableEq, Repr

def NominalP (σ : Stage) : Prop := σ.pPresented = true ∧ P
def NominalQ (σ : Stage) : Prop := σ.qPresented = true ∧ Q
def Fulfilled (σ : Stage) : Prop := (NominalP σ ∧ NominalQ σ) ∧ σ.wholeSynthesized = true

def Pos (σ : Stage) : Node → Prop
| .prior => σ.priorPerformed = true ∧ NominalQ σ
| .direct => σ.directPerformed = true ∧ Fulfilled σ
| .mixed => σ.mixedPerformed = true ∧ Fulfilled σ ∧ (σ.priorPerformed = true ∧ NominalQ σ)

-- This example has objectively verified acceptance and contrary-exclusion
-- criteria. H is a strict actual comparison, not merely true content.
-- An authorized rejection requires a contrary proof in the same direction.
def Neg (_σ : Stage) (t : Node) : Prop := ¬ Content t
def H (σ : Stage) (t : Node) : Prop := Pos σ t ∧ ¬ Neg σ t

def N (σ : Stage) (s t : Node) : Prop :=
  s = .prior ∧ t = .mixed ∧ H σ .mixed

theorem fulfilledGivesClaim {σ : Stage} (e : Fulfilled σ) : Claim :=
  ⟨e.1.1.2,e.1.2.2⟩

theorem positiveSound {σ : Stage} {t : Node} (p : Pos σ t) : Content t := by
  cases t with
  | prior => exact p.2.2
  | direct => exact fulfilledGivesClaim p.2
  | mixed => exact fulfilledGivesClaim p.2.1

theorem actualStrictFromPositive {σ : Stage} {t : Node} (p : Pos σ t) : H σ t :=
  ⟨p, fun n => n (positiveSound p)⟩

theorem priorGrantActual {σ : Stage} (run : σ.priorPerformed = true)
    (q : NominalQ σ) : H σ .prior := actualStrictFromPositive ⟨run,q⟩

theorem directGrantActual {σ : Stage} (run : σ.directPerformed = true)
    (f : Fulfilled σ) : H σ .direct := actualStrictFromPositive ⟨run,f⟩

theorem mixedGrantActual {σ : Stage} (run : σ.mixedPerformed = true)
    (f : Fulfilled σ) (h : H σ .prior) : H σ .mixed :=
  actualStrictFromPositive ⟨run,f,h.1⟩

theorem mixedGrantNeedsEarlierRight {σ : Stage} (h : H σ .mixed) :
    H σ .prior := actualStrictFromPositive h.1.2.2

theorem originalPriorN {σ : Stage} (h : H σ .mixed) : N σ .prior .mixed :=
  ⟨rfl,rfl,h⟩

theorem originalEdgesSound {σ : Stage} {s t : Node} (n : N σ s t) :
    H σ s ∧ H σ t := by
  rcases n with ⟨rfl,rfl,h⟩
  exact ⟨mixedGrantNeedsEarlierRight h,h⟩

theorem noPriorDirectN {σ : Stage} {s : Node} : ¬ N σ s .direct :=
  fun h => Node.noConfusion h.2.1

theorem noPriorFoundationN {σ : Stage} {s : Node} : ¬ N σ s .prior :=
  fun h => Node.noConfusion h.2.1

theorem directActualIsA {σ : Stage} (h : H σ .direct) :
    A (H σ) (N σ) .direct := ⟨h, fun _ => noPriorDirectN⟩

theorem priorActualIsA {σ : Stage} (h : H σ .prior) :
    A (H σ) (N σ) .prior := ⟨h,fun _ => noPriorFoundationN⟩

theorem mixedActualNotA {σ : Stage} (h : H σ .mixed) :
    ¬ A (H σ) (N σ) .mixed := actual_mixed_cannot_itself_be_A (originalPriorN h)

theorem everyActualRightRooted {σ : Stage} {t : Node} (h : H σ t) :
    B (H σ) (N σ) t := by
  cases t with
  | prior => exact original_direct_connection (priorActualIsA h)
  | direct => exact original_direct_connection (directActualIsA h)
  | mixed => exact ⟨.prior, priorActualIsA (mixedGrantNeedsEarlierRight h),
      .append (.refl _) (originalPriorN h)⟩

def directStage : Stage := ⟨true,true,true,false,true,false⟩
def mixedStage : Stage := ⟨true,true,true,true,true,true⟩
def withdrawal : Stage := ⟨true,true,true,false,true,true⟩
def merelyPresented : Stage := ⟨true,true,true,false,false,false⟩
def partiallyPresented : Stage := ⟨true,false,false,false,true,false⟩

theorem directStageWholeWitness : Fulfilled directStage := ⟨⟨⟨rfl,pTrue⟩,⟨rfl,qTrue⟩⟩,rfl⟩
theorem directStageA : A (H directStage) (N directStage) .direct :=
  directActualIsA (directGrantActual rfl directStageWholeWitness)

theorem directStageNoSubjudgmentRight : ¬ H directStage .prior :=
  fun h => Bool.noConfusion h.1.1

theorem bothNominalActsWithoutEarlierH :
   (NominalP directStage ∧ NominalQ directStage) ∧ A (H directStage) (N directStage) .direct ∧
    ¬ H directStage .prior :=
  ⟨directStageWholeWitness.1, directStageA,directStageNoSubjudgmentRight⟩

theorem mixedStageWholeWitness : Fulfilled mixedStage := ⟨⟨⟨rfl,pTrue⟩,⟨rfl,qTrue⟩⟩,rfl⟩

theorem mixedStageHasBothActualGrants :
    A (H mixedStage) (N mixedStage) .direct ∧ H mixedStage .mixed :=
  ⟨directActualIsA (directGrantActual rfl mixedStageWholeWitness),
    mixedGrantActual rfl mixedStageWholeWitness (priorGrantActual rfl mixedStageWholeWitness.1.2)⟩

theorem sameFullContentDistinctOriginalRoles :
    Content .direct = Content .mixed ∧ Fulfilled mixedStage ∧
    A (H mixedStage) (N mixedStage) .direct ∧ ¬ A (H mixedStage) (N mixedStage) .mixed :=
  ⟨rfl,mixedStageWholeWitness,mixedStageHasBothActualGrants.1,mixedActualNotA mixedStageHasBothActualGrants.2⟩

theorem sameMaterialAfterWithdrawingActualPrior : Fulfilled withdrawal :=
  ⟨⟨⟨rfl,pTrue⟩,⟨rfl,qTrue⟩⟩,rfl⟩
theorem withdrawalLeavesDirectActual : H withdrawal .direct :=
  directGrantActual rfl sameMaterialAfterWithdrawingActualPrior
theorem withdrawalDefeatsOriginalMixedDespiteSameFulfillment :
    mixedStage.pPresented = withdrawal.pPresented ∧ mixedStage.qPresented = withdrawal.qPresented ∧
    mixedStage.mixedPerformed = withdrawal.mixedPerformed ∧ Fulfilled withdrawal ∧
      H withdrawal .direct ∧ ¬ H withdrawal .mixed :=
  ⟨rfl,rfl,rfl,sameMaterialAfterWithdrawingActualPrior,withdrawalLeavesDirectActual,
     fun h => Bool.noConfusion h.1.2.2.1⟩

theorem fulfilledPotentialButNotActuallyGranted :
    Fulfilled merelyPresented ∧ ¬ H merelyPresented .direct ∧ ¬ H merelyPresented .mixed :=
  ⟨⟨⟨⟨rfl,pTrue⟩,⟨rfl,qTrue⟩⟩,rfl⟩,fun h => Bool.noConfusion h.1.1,fun h => Bool.noConfusion h.1.1⟩

theorem partialPresentationDoesNotGrantWhole :
    NominalP partiallyPresented ∧ Claim ∧ ¬ Fulfilled partiallyPresented ∧ ¬ H partiallyPresented .direct :=
  ⟨⟨rfl,pTrue⟩,claimTrue,
   fun f => Bool.noConfusion f.1.2.1,
   fun h => Bool.noConfusion h.1.2.1.2.1⟩

theorem directPathOnlySelf {σ : Stage} {t : Node} (path : Path (N σ) .direct t) : t = .direct := by
  induction path with
  | refl => rfl
  | append p n ih =>
    rw [ih] at n
    exact Node.noConfusion n.1

theorem noMixedConnectionFromAlternateDirect : ¬ Path (N mixedStage) .direct .mixed :=
  fun path => Node.noConfusion (directPathOnlySelf path)

theorem originalTargetRequiresWorkingRoleEvenWithFullMaterial :
    Fulfilled mixedStage ∧ H mixedStage .mixed ∧ N mixedStage .prior .mixed ∧
    ¬ A (H mixedStage) (N mixedStage) .mixed ∧ B (H mixedStage) (N mixedStage) .mixed :=
  ⟨mixedStageWholeWitness,mixedStageHasBothActualGrants.2, originalPriorN mixedStageHasBothActualGrants.2,
    mixedActualNotA mixedStageHasBothActualGrants.2,everyActualRightRooted mixedStageHasBothActualGrants.2⟩

end HusserlFulfillment

#print axioms HusserlFulfillment.full_content_from_material
#print axioms HusserlFulfillment.full_content_excludes_contrary
#print axioms HusserlFulfillment.direct_complex_receipt
#print axioms HusserlFulfillment.original_direct_connection
#print axioms HusserlFulfillment.original_foundation_connection
#print axioms HusserlFulfillment.exact_fulfillment_route_supplies_origin
#print axioms HusserlFulfillment.actual_mixed_cannot_itself_be_A
#print axioms HusserlFulfillment.pTrue
#print axioms HusserlFulfillment.qTrue
#print axioms HusserlFulfillment.claimTrue
#print axioms HusserlFulfillment.fulfilledGivesClaim
#print axioms HusserlFulfillment.positiveSound
#print axioms HusserlFulfillment.actualStrictFromPositive
#print axioms HusserlFulfillment.priorGrantActual
#print axioms HusserlFulfillment.directGrantActual
#print axioms HusserlFulfillment.mixedGrantActual
#print axioms HusserlFulfillment.mixedGrantNeedsEarlierRight
#print axioms HusserlFulfillment.originalPriorN
#print axioms HusserlFulfillment.originalEdgesSound
#print axioms HusserlFulfillment.noPriorDirectN
#print axioms HusserlFulfillment.noPriorFoundationN
#print axioms HusserlFulfillment.directActualIsA
#print axioms HusserlFulfillment.priorActualIsA
#print axioms HusserlFulfillment.mixedActualNotA
#print axioms HusserlFulfillment.everyActualRightRooted
#print axioms HusserlFulfillment.directStageWholeWitness
#print axioms HusserlFulfillment.directStageA
#print axioms HusserlFulfillment.directStageNoSubjudgmentRight
#print axioms HusserlFulfillment.bothNominalActsWithoutEarlierH
#print axioms HusserlFulfillment.mixedStageWholeWitness
#print axioms HusserlFulfillment.mixedStageHasBothActualGrants
#print axioms HusserlFulfillment.sameFullContentDistinctOriginalRoles
#print axioms HusserlFulfillment.sameMaterialAfterWithdrawingActualPrior
#print axioms HusserlFulfillment.withdrawalLeavesDirectActual
#print axioms HusserlFulfillment.withdrawalDefeatsOriginalMixedDespiteSameFulfillment
#print axioms HusserlFulfillment.fulfilledPotentialButNotActuallyGranted
#print axioms HusserlFulfillment.partialPresentationDoesNotGrantWhole
#print axioms HusserlFulfillment.directPathOnlySelf
#print axioms HusserlFulfillment.noMixedConnectionFromAlternateDirect
#print axioms HusserlFulfillment.originalTargetRequiresWorkingRoleEvenWithFullMaterial
