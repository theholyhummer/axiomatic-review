import Lean
namespace Q5M7LaterGrant
-- q and r are distinct positions in the inspected grant, even where the
-- content chosen for r happens to be a proposition about the act of stopping.
-- Do not switch target to a grant of q in the direct branch.
structure Profile where
 stop : Bool
 qRight : Bool
 rRight : Bool
 separateWitness : Bool
def BareStop (p : Profile) : Prop := p.stop = true ∧ p.qRight = false
def R (p : Profile) : Prop := p.rRight = true
def Extra (p : Profile) : Prop := p.separateWitness = true
def bareCounter : Profile := ⟨true,false,false,false⟩
def positiveDirect : Profile := ⟨true,false,true,true⟩
theorem bareStopInsufficient : ¬ (∀ p, BareStop p → R p) := by
 intro h
 exact Bool.noConfusion (h bareCounter ⟨rfl,rfl⟩)
-- A separate normatively adequate direct witness may support the later
-- conclusion in a profile where q remains suspended. The grant is genuine
-- but its sufficiency is not supplied by the bare stopping description.
theorem laterDirectCompatibleWithQStop :
 BareStop positiveDirect ∧ Extra positiveDirect ∧ R positiveDirect :=
 ⟨⟨rfl,rfl⟩,rfl,rfl⟩
theorem extraNotGivenByBareStop : ¬ (∀ p, BareStop p → Extra p) :=
 fun h => Bool.noConfusion (h bareCounter ⟨rfl,rfl⟩)
-- If a direct rule, restricted by actual additional conditions, is valid,
-- showing those conditions all follow from the bare stop would make the
-- bare stop supply H(r), contrary to the source model.
theorem directRuleNeedsMoreThanBareStop
 (G : Profile → Prop)
 (law : ∀ p, BareStop p → G p → R p) :
 ¬ (∀ p, BareStop p → G p) := by
 intro all
 exact bareStopInsufficient (fun p h => law p h (all p h))
-- Transfer with H(q) active cannot occur in the same direction in which
-- H(q) lacks. A different material may be an actual source, but is not q.
theorem missingQRendersActiveTransferImpossible
 {P : Type} (H : P → Prop) (used : P → Prop) (q : P)
 (actualInputs : ∀ x, used x → H x)
 (noQ : ¬ H q) : ¬ used q :=
 fun h => noQ (actualInputs q h)
#print axioms bareStopInsufficient
#print axioms laterDirectCompatibleWithQStop
#print axioms extraNotGivenByBareStop
#print axioms directRuleNeedsMoreThanBareStop
#print axioms missingQRendersActiveTransferImpossible
end Q5M7LaterGrant
