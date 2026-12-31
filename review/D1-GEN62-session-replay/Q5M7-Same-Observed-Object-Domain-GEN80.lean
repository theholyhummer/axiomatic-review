import Lean

namespace Q5M7SameObject

-- The observed event can be the very same event as the suspension.
-- Its evidential role is not its numerical identity.
structure PositionProfile where
  eventIdentity : Nat
  occurred : Bool
  qRight : Bool
  occurrenceWitness : Bool
  rRight : Bool

def BareStop (p : PositionProfile) : Prop :=
  p.occurred = true ∧ p.qRight = false

def Hresult (p : PositionProfile) : Prop := p.rRight = true
def FactualR (p : PositionProfile) : Prop := p.occurred = true
def WitnessUse (p : PositionProfile) : Prop := p.occurrenceWitness = true

def withoutWitness : PositionProfile := ⟨17,true,false,false,false⟩
def withWitness : PositionProfile := ⟨17,true,false,true,true⟩

theorem fixedSameObservedObject :
    withoutWitness.eventIdentity = withWitness.eventIdentity ∧
    BareStop withoutWitness ∧ BareStop withWitness ∧
    FactualR withoutWitness ∧ FactualR withWitness ∧
    ¬ WitnessUse withoutWitness ∧ WitnessUse withWitness ∧
    ¬ Hresult withoutWitness ∧ Hresult withWitness := by
  exact ⟨rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl,
    (fun h => Bool.noConfusion h),rfl,(fun h => Bool.noConfusion h),rfl⟩

theorem mereStopDoesNotDetermineActualGrant :
    ¬ (∀ p : PositionProfile, BareStop p → Hresult p) :=
  fun h => Bool.noConfusion (h withoutWitness ⟨rfl,rfl⟩)

-- A fixed domain may require an actual witness of the factual event.
-- Such a domain need not admit the bare-stop-only counterprofile.
-- No implication from arbitrary internal state to actual comparative
-- H is supplied here; this is a stipulated valid witness application.
def Domain (p : PositionProfile) : Prop := WitnessUse p
def ValidWitnessLaw (p : PositionProfile) : Prop :=
  WitnessUse p → Hresult p

theorem domainCorrectlyGrantsFromWitness
    (p : PositionProfile) (domain : Domain p)
    (law : ValidWitnessLaw p) : Hresult p :=
  law domain

theorem counterprofileLawPreservedDomainNot :
    BareStop withoutWitness ∧ ValidWitnessLaw withoutWitness ∧
    ¬ Domain withoutWitness ∧ ¬ Hresult withoutWitness := by
  exact ⟨⟨rfl,rfl⟩,(fun hw => False.elim (Bool.noConfusion hw)),
    (fun hw => Bool.noConfusion hw),(fun h => Bool.noConfusion h)⟩

theorem actualWitnessGrantAtSameStop :
    BareStop withWitness ∧ Domain withWitness ∧
    ValidWitnessLaw withWitness ∧ Hresult withWitness :=
  ⟨⟨rfl,rfl⟩,rfl,(fun _ => rfl),rfl⟩

-- The whole actual domain plus its law is a different material than
-- just the q-stop. The fixed domain's entitlement is not defeated
-- by a counterprofile outside that domain.
theorem domainNotGivenByBareStop :
    ¬ (∀ p : PositionProfile, BareStop p → Domain p) :=
  fun h => Bool.noConfusion (h withoutWitness ⟨rfl,rfl⟩)

#print axioms fixedSameObservedObject
#print axioms mereStopDoesNotDetermineActualGrant
#print axioms domainCorrectlyGrantsFromWitness
#print axioms counterprofileLawPreservedDomainNot
#print axioms actualWitnessGrantAtSameStop
#print axioms domainNotGivenByBareStop
end Q5M7SameObject