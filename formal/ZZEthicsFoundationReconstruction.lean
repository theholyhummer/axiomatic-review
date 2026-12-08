import BookProofs
import Q6ClaimScope
import W32FullPremiseRepair
import W35FullPremiseRepair
import EthicsNormativeBridgeAudit

set_option warningAsError true
namespace WaslFasl.EthicsFoundationReconstruction

/-- Uniform material cannot determine different verdicts. -/
theorem transport_requires_distinguishing_material
    {W M V : Type} (material : W → M) (verdict : W → V)
    (determines : ∀ x y, material x = material y → verdict x = verdict y)
    {x y : W} (different : verdict x ≠ verdict y) :
    material x ≠ material y :=
  fun same => different (determines x y same)

theorem no_reverse_criterion {A : Type} (r : A → A → Prop)
    (irrefl : ∀ a, ¬ r a a)
    (trans : ∀ a b c, r a b → r b c → r a c)
    {criterion judgment : A} (h : r criterion judgment) :
    ¬ r judgment criterion :=
  fun back => irrefl criterion (trans criterion judgment criterion h back)

theorem sensory_roles_separated :
    (¬ WaslFasl.W32FullPremiseRepair.SenseConstitutesIntellectualAppearance) ∧
    (¬ WaslFasl.W32FullPremiseRepair.SenseAlertsIntellect) :=
  WaslFasl.W32FullPremiseRepair.w32_full_title

theorem observation_cannot_determine {W O R : Type}
    (observe : W → O) (reference : W → R)
    {x y : W} (same : observe x = observe y)
    (different : reference x ≠ reference y) :
    ¬ (∀ a b, observe a = observe b → reference a = reference b) :=
  fun h => different (h x y same)

theorem operational_use_without_assent :
    ∃ (policy : Bool → Bool) (input output : Bool) (assent : Prop),
      policy input = output ∧ ¬ assent :=
  ⟨id, true, true, False, rfl, fun h => h⟩

theorem practical_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  WaslFasl.W35FullPremiseRepair.w35_full_title

theorem distinct_requires_distinct_complete_ground {C G : Type}
    (ground : C → G)
    (unique : ∀ x y, ground x = ground y → x = y)
    {x y : C} (distinct : x ≠ y) : ground x ≠ ground y :=
  fun same => distinct (unique x y same)

theorem uniqueness_from_complete_ground {C G : Type}
    (ground : C → G)
    (unique : ∀ x y, ground x = ground y → x = y)
    (same : ∀ x y, ground x = ground y) :
    ∀ x y, x = y :=
  fun x y => unique x y (same x y)

/-- Shared form alone does not establish the uniqueness condition. -/
theorem shared_form_does_not_force_numerical_identity :
    ∃ (form : Bool → Unit) (x y : Bool),
      form x = form y ∧ x ≠ y := by
  exact ⟨fun _ => (), false, true, rfl, Bool.noConfusion⟩

theorem external_reality_compatible :
    ∃ (center external : Bool → Prop),
      center false ∧ ¬ center true ∧ external true ∧
      (∀ x y, center x → center y → x = y) := by
  refine ⟨fun x => x = false, fun x => x = true, rfl, ?_, rfl, ?_⟩
  · intro h
    cases h
  · intro x y hx hy
    exact hx.trans hy.symm

inductive Route
  | direct | rational | sensory | mixed

theorem no_knowledge_from_exhausted_routes
    (known : Prop) (valid : Route → Prop)
    (exhaustive : known → ∃ route, valid route)
    (direct : ¬ valid .direct) (rational : ¬ valid .rational)
    (sensory : ¬ valid .sensory) (mixed : ¬ valid .mixed) :
    ¬ known := by
  intro h
  obtain ⟨route, hv⟩ := exhaustive h
  cases route with
  | direct => exact direct hv
  | rational => exact rational hv
  | sensory => exact sensory hv
  | mixed => exact mixed hv

theorem psychology_two_distinct_dependencies
    (sensorySource otherMind warrant subject : Prop)
    (warrantDepends : warrant → sensorySource)
    (subjectDepends : subject → otherMind)
    (noSource : ¬ sensorySource) (noMind : ¬ otherMind) :
    ¬ warrant ∧ ¬ subject :=
  ⟨fun h => noSource (warrantDepends h), fun h => noMind (subjectDepends h)⟩

theorem non_normative_material_does_not_fix_norm :
    ∃ (material : Bool → Unit) (norm : Bool → Prop),
      material false = material true ∧ norm true ∧ ¬ norm false :=
  ⟨fun _ => (), fun x => x = true, rfl, rfl, fun h => Bool.noConfusion h⟩

theorem objective_requires_independent_bridge
    (g : WaslFasl.EthicsNormativeBridgeAudit.Grounds) :
    g.objective → g.independentBridge :=
  WaslFasl.EthicsNormativeBridgeAudit.objective_requires_independent_bridge g

def InstrumentalLE {A : Type} (score : A → Nat) (x y : A) : Prop :=
  score x ≤ score y

theorem instrumental_preference_transitive {A : Type} (score : A → Nat)
    {x y z : A} (xy : InstrumentalLE score x y)
    (yz : InstrumentalLE score y z) : InstrumentalLE score x z :=
  Nat.le_trans xy yz

theorem assemble_doctrine (reality uniqueness noObligation preference : Prop)
    (hr : reality) (hu : uniqueness) (hn : noObligation) (hp : preference) :
    reality ∧ uniqueness ∧ noObligation ∧ preference :=
  ⟨hr, hu, hn, hp⟩

#print axioms transport_requires_distinguishing_material
#print axioms no_reverse_criterion
#print axioms sensory_roles_separated
#print axioms observation_cannot_determine
#print axioms operational_use_without_assent
#print axioms practical_boundary
#print axioms distinct_requires_distinct_complete_ground
#print axioms uniqueness_from_complete_ground
#print axioms shared_form_does_not_force_numerical_identity
#print axioms external_reality_compatible
#print axioms no_knowledge_from_exhausted_routes
#print axioms psychology_two_distinct_dependencies
#print axioms non_normative_material_does_not_fix_norm
#print axioms objective_requires_independent_bridge
#print axioms instrumental_preference_transitive
#print axioms assemble_doctrine
end WaslFasl.EthicsFoundationReconstruction
