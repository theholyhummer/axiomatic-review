namespace EthicsModelWitnesses

structure Bargain where
  initial : Nat
  claim : Nat
  obtained : Nat
  expectedCoop : Nat
  expectedNoCoop : Nat
  acceptedInitial : Bool
  owed : Bool

def bargainingData (x : Bargain) : Nat × Nat × Nat × Nat × Nat :=
  (x.initial,x.claim,x.obtained,x.expectedCoop,x.expectedNoCoop)
def ba : Bargain := ⟨2,10,7,8,2,true,true⟩
def bb : Bargain := ⟨2,10,7,8,2,false,false⟩
def relativeConcession (x : Bargain) : Nat × Nat :=
  (x.claim-x.obtained,x.claim-x.initial)

theorem same_bargaining_data : bargainingData ba = bargainingData bb := rfl
theorem same_concession : relativeConcession ba = relativeConcession bb := rfl
theorem no_acceptance_function :
    ¬ ∃ f : Nat × Nat × Nat × Nat × Nat → Bool,
      ∀ x : Bargain, f (bargainingData x) = x.acceptedInitial := by
  intro h
  obtain ⟨f, hf⟩ := h
  have e : ba.acceptedInitial = bb.acceptedInitial :=
    (hf ba).symm.trans (congrArg f same_bargaining_data |>.trans (hf bb))
  cases e

theorem no_owed_function :
    ¬ ∃ f : Nat × Nat × Nat × Nat × Nat → Bool,
      ∀ x : Bargain, f (bargainingData x) = x.owed := by
  intro h
  obtain ⟨f, hf⟩ := h
  have e : ba.owed = bb.owed :=
    (hf ba).symm.trans (congrArg f same_bargaining_data |>.trans (hf bb))
  cases e

structure Justification where
  actualAccept : Bool
  actualReject : Bool
  motive : Bool
  burden : Nat
  standpointCount : Nat
  weight : Bool
  authoritative : Bool

def justificatoryData (x : Justification) : Bool × Bool × Bool × Nat × Nat :=
  (x.actualAccept,x.actualReject,x.motive,x.burden,x.standpointCount)
def ja : Justification := ⟨true,false,true,4,3,true,true⟩
def jb : Justification := ⟨true,false,true,4,3,false,false⟩
theorem same_justification_data : justificatoryData ja = justificatoryData jb := rfl
theorem no_weight_function :
    ¬ ∃ f : Bool × Bool × Bool × Nat × Nat → Bool,
      ∀ x : Justification, f (justificatoryData x) = x.weight := by
  intro h
  obtain ⟨f, hf⟩ := h
  have e : ja.weight = jb.weight :=
    (hf ja).symm.trans (congrArg f same_justification_data |>.trans (hf jb))
  cases e
theorem no_authoritative_function :
    ¬ ∃ f : Bool × Bool × Bool × Nat × Nat → Bool,
      ∀ x : Justification, f (justificatoryData x) = x.authoritative := by
  intro h
  obtain ⟨f, hf⟩ := h
  have e : ja.authoritative = jb.authoritative :=
    (hf ja).symm.trans (congrArg f same_justification_data |>.trans (hf jb))
  cases e

structure Caring where
  attention : Bool
  displacement : Bool
  needMet : Bool
  recipientResponse : Bool
  lifeDependence : Bool
  particularRelation : Bool
  actionAcceptable : Bool
  priority : Bool

def completeRelation (x : Caring) : Bool :=
  x.attention && x.displacement && x.recipientResponse
def careData (x : Caring) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (x.attention,x.displacement,x.needMet,x.recipientResponse,x.lifeDependence,x.particularRelation)
def ca : Caring := ⟨true,true,true,false,true,true,true,true⟩
def cb : Caring := ⟨true,true,true,false,true,true,false,false⟩
def cc : Caring := ⟨true,true,true,true,true,true,true,true⟩
theorem care_same_data : careData ca = careData cb := rfl
theorem action_without_completion : ca.actionAcceptable = true ∧ completeRelation ca = false :=
  ⟨rfl,rfl⟩
theorem response_changes_completion_not_action :
  ca.actionAcceptable = cc.actionAcceptable ∧ completeRelation ca = false ∧ completeRelation cc = true :=
    ⟨rfl,rfl,rfl⟩
theorem no_priority_function :
    ¬ ∃ f : Bool × Bool × Bool × Bool × Bool × Bool → Bool,
      ∀ x : Caring, f (careData x) = x.priority := by
  intro h
  obtain ⟨f, hf⟩ := h
  have e : ca.priority = cb.priority :=
    (hf ca).symm.trans (congrArg f care_same_data |>.trans (hf cb))
  cases e

#print axioms same_bargaining_data
#print axioms same_concession
#print axioms no_acceptance_function
#print axioms no_owed_function
#print axioms same_justification_data
#print axioms no_weight_function
#print axioms no_authoritative_function
#print axioms care_same_data
#print axioms action_without_completion
#print axioms response_changes_completion_not_action
#print axioms no_priority_function
end EthicsModelWitnesses
