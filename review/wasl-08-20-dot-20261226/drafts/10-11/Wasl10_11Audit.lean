import Init

namespace Wasl10_11Audit

/-- Truth of the unrestricted assertion of actuality and truth of the
    actuality of a specified target are different predicate positions.
    This witness tests the transfer used at W10 I.9–10 and II.5. -/
theorem bearer_actual_yet_specified_act_not_actual :
    ∃ (bareActual targetActual : Bool → Prop) (b : Bool),
      bareActual b ∧ ¬ targetActual b := by
  exact ⟨fun _ => True, fun _ => False, false, True.intro, id⟩

/-- When carrying a particular event really does require that event to
    have occurred, retention of the same event as not occurred is impossible.
    The implication is explicit rather than inferred from bare actuality. -/
theorem pending_target_cannot_be_actual_in_same_respect
    {Bearer Form : Type} (capacity actual : Bearer → Form → Prop)
    (pending : ∀ b f, capacity b f → ¬ actual b f)
    (b : Bearer) (f : Form) (hc : capacity b f) (ha : actual b f) :
    False := pending b f hc ha

/-- Actuality qua actuality is here a projection; equality of its values
    is compatible with different target capacities. This rejects the naked
    sufficiency inference, without identifying conceptual and real grounding. -/
theorem capacity_not_entailed_by_bare_actuality :
    ∃ (actual : Bool → Prop) (capacity : Bool → Bool → Prop),
      (∀ b, actual b) ∧ capacity false false ∧ ¬ capacity false true := by
  exact ⟨fun _ => True, fun _ f => f = false, fun _ => True.intro, rfl, by decide⟩

/-- An exact constitutive division, conditional on a justified definition
    of purely actual constitution excluding a particular target's nonactuality.
    This is not a proof of the definition's adequacy to an external ground. -/
theorem capacity_excludes_purely_actual_constitution
    {Bearer Form : Type}
    (capacity dependsOnUnactualized : Bearer → Form → Prop)
    (purelyActualConstitution : Bearer → Form → Prop)
    (capMaterial : ∀ b f, capacity b f → dependsOnUnactualized b f)
    (pureMaterial : ∀ b f, purelyActualConstitution b f → ¬ dependsOnUnactualized b f)
    (b : Bearer) (f : Form) (hc : capacity b f) :
    ¬ purelyActualConstitution b f := by
  intro hp
  exact pureMaterial b f hp (capMaterial b f hc)

/-- A division on whether a capacity is constituted by bare actuality
    need not collapse to whether the capacity is instantiated. W10 III.5
    classifies a fact by existence rather than the ground of its essence. -/
theorem actual_capacity_need_not_be_purely_actual_constitution :
    ∃ (instantiated purelyActualConstitution capacity : Bool → Prop),
      capacity false ∧ instantiated false ∧ ¬ purelyActualConstitution false := by
  exact ⟨fun _ => True, fun _ => False, fun _ => True, True.intro, True.intro, id⟩

/-- A finite model with one first bearer, no actual specific form at that
    bearer, an actual change's persistent subject and an intrinsically
    blocked but otherwise admissible target. There are no strict grounding
    cycles or infinite descending carrier chains in this one-bearer model.
    This tests W10's original first-matter definition and W11's appeal to it.
    No universal-acceptance assumption is inserted into the witness. -/
def FirstBearer (_ : Unit) : Prop := True
def HasActualSpecificForm (_ : Unit) : Prop := False
def Admissible (_ : Bool) : Prop := True
def Accepts (_ : Unit) (f : Bool) : Prop := f = false
def IntrinsicBlock (_ : Unit) (f : Bool) : Prop := f = true
def EarlierCarrier (_ _ : Unit) : Prop := False
def SubjectAt (_ : Bool) : Unit := ()
def ActualAt (stage : Bool) (f : Bool) : Prop := stage = true ∧ f = false

theorem bounded_first_bearer_model :
    (∃ b, FirstBearer b ∧ ∀ c, FirstBearer c → c = b) ∧
    (∀ b, FirstBearer b → ¬ HasActualSpecificForm b) ∧
    (∀ b c, ¬ EarlierCarrier b c) ∧
    SubjectAt false = SubjectAt true ∧
    Accepts (SubjectAt false) false ∧
    (¬ ActualAt false false ∧ ActualAt true false) ∧
    (∃ f, Admissible f ∧ IntrinsicBlock () f ∧ ¬ Accepts () f) := by
  refine ⟨⟨(), True.intro, ?_⟩, ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro c _
    cases c
    rfl
  · intro b _ h
    exact h
  · intro b c h
    exact h
  · exact ⟨fun h => Bool.noConfusion h.1, ⟨rfl, rfl⟩⟩
  · exact ⟨true, True.intro, rfl, fun h => Bool.noConfusion h⟩

/-- Intrinsic blocker excludes an admitted form; universal receptivity
    forbids such a blocker. This is the genuine conditional lemma and not
    an independent derivation of universal receptivity. -/
theorem universal_acceptance_excludes_intrinsic_block
    {Form : Type} (admissible accepts block : Form → Prop)
    (blockExcludes : ∀ f, block f → ¬ accepts f)
    (allAccepted : ∀ f, admissible f → accepts f) :
    ¬ ∃ f, admissible f ∧ block f := by
  intro h
  rcases h with ⟨f, ha, hb⟩
  exact blockExcludes f hb (allAccepted f ha)

/-- An exact conditional reconstruction based on absence of intrinsic
    differentiating restriction and a justified criterion for each limit.
    Establishing these two substantive conditions requires the Arabic proof. -/
theorem no_intrinsic_difference_excludes_intrinsic_block
    {Form : Type} (admissible block : Form → Prop) (difference : Prop)
    (discrimination : ∀ f, admissible f → block f → difference)
    (noDifference : ¬ difference) :
    ¬ ∃ f, admissible f ∧ block f := by
  intro h
  rcases h with ⟨f, ha, hb⟩
  exact noDifference (discrimination f ha hb)

#print axioms bearer_actual_yet_specified_act_not_actual
#print axioms pending_target_cannot_be_actual_in_same_respect
#print axioms capacity_not_entailed_by_bare_actuality
#print axioms capacity_excludes_purely_actual_constitution
#print axioms actual_capacity_need_not_be_purely_actual_constitution
#print axioms bounded_first_bearer_model
#print axioms universal_acceptance_excludes_intrinsic_block
#print axioms no_intrinsic_difference_excludes_intrinsic_block
end Wasl10_11Audit
