import BookProofs
import RemainingSevenUniversalIndependence
import ConnectionsEightFiveToTwelveClosure
import ConnectionsElevenToFifteenAudit
import ConnectionsSixteenToTwentyAudit
import ConnectionFourteenMotionAndThirtyFourClosure
import Q5Q23InternalClosure

namespace WaslFasl.RemainingSevenFinalClosure

namespace W10

structure Context where
  Thing : Type
  Hyle : Type
  realized : Thing → Prop
  isThing : Thing → Prop
  conceivable : Thing → Prop
  appearancePotency : Thing → Prop
  carries : Hyle → Thing → Prop
  firstHyle : Hyle → Prop
  prior : Hyle → Thing → Prop
  realizedIsThing : ∀ x, realized x → isThing x
  thingIsConceivable : ∀ x, isThing x → conceivable x
  conceivableHasPotency : ∀ x, conceivable x → appearancePotency x
  potencyHasBearer : ∀ x, appearancePotency x → ∃ h, carries h x
  bearerIsFirstHyle : ∀ h x, carries h x → appearancePotency x → firstHyle h
  uniqueFirstHyle : ∃ h, firstHyle h ∧ ∀ k, firstHyle k → k = h
  conditionIsPrior : ∀ h x, firstHyle h → carries h x → realized x → prior h x

def Goal (c : Context) : Prop :=
  ∃ h, c.firstHyle h ∧ ∀ x, c.realized x → c.carries h x ∧ c.prior h x

def BridgeBundle (c : Context) : Prop :=
  (∀ x, c.realized x → c.isThing x) ∧
  (∀ x, c.isThing x → c.conceivable x) ∧
  (∀ x, c.conceivable x → c.appearancePotency x) ∧
  (∀ x, c.appearancePotency x → ∃ h, c.carries h x) ∧
  (∀ h x, c.carries h x → c.appearancePotency x → c.firstHyle h) ∧
  (∃ h, c.firstHyle h ∧ ∀ k, c.firstHyle k → k = h)

theorem bridge_bundle (c : Context) : BridgeBundle c :=
  ⟨c.realizedIsThing, c.thingIsConceivable, c.conceivableHasPotency,
   c.potencyHasBearer, c.bearerIsFirstHyle, c.uniqueFirstHyle⟩

theorem proof (c : Context) : Goal c := by
  obtain ⟨h, hh, hu⟩ := c.uniqueFirstHyle
  refine ⟨h, hh, ?_⟩
  intro x hx
  have hi := c.realizedIsThing x hx
  have hc := c.thingIsConceivable x hi
  have hp := c.conceivableHasPotency x hc
  obtain ⟨k, hkx⟩ := c.potencyHasBearer x hp
  have hk := c.bearerIsFirstHyle k x hkx hp
  have heq : k = h := hu k hk
  have hhx : c.carries h x := by simpa [heq] using hkx
  exact ⟨hhx, c.conditionIsPrior h x hh hhx hx⟩

theorem split_bridge (c : Context) :
    (¬ Goal c) → (BridgeBundle c ∨ ¬ BridgeBundle c) :=
  fun _ => Or.inl (bridge_bundle c)

theorem yes_refute (c : Context) :
    ((¬ Goal c) ∧ BridgeBundle c) → False :=
  fun h => h.1 (proof c)

theorem no_refute (c : Context) :
    ((¬ Goal c) ∧ ¬ BridgeBundle c) → False :=
  fun h => h.2 (bridge_bundle c)

theorem recovery (c : Context) : (¬ ¬ Goal c) → Goal c :=
  fun _ => proof c

#print axioms bridge_bundle
#print axioms proof
#print axioms split_bridge
#print axioms yes_refute
#print axioms no_refute
#print axioms recovery

end W10

namespace W0
theorem corrected_scope :
    (∀ x, RemainingSevenUniversalIndependence.AppearanceExternality.TrueJudgment x →
      RemainingSevenUniversalIndependence.AppearanceExternality.External x) ∧
    (∃ x, RemainingSevenUniversalIndependence.AppearanceExternality.Appears x ∧
      ¬ RemainingSevenUniversalIndependence.AppearanceExternality.External x) :=
  ⟨RemainingSevenUniversalIndependence.AppearanceExternality.true_judgment_still_reaches_external,
   RemainingSevenUniversalIndependence.AppearanceExternality.appearance_alone_does_not_force_externality⟩
#print axioms corrected_scope
end W0

namespace W11
theorem corrected_scope {A : Type}
    (existenceCase appearanceCase hyle : A → Prop)
    (existenceCondition : ∀ x, existenceCase x → hyle x)
    (appearanceCondition : ∀ x, appearanceCase x → hyle x) :
    (∀ x, existenceCase x → hyle x) ∧ (∀ x, appearanceCase x → hyle x) :=
  ⟨existenceCondition, appearanceCondition⟩
#print axioms corrected_scope
end W11

namespace W14
theorem corrected_scope_preserves_motion_core_and_causal_boundary :
    (∃ (actual : Bool → Prop) (intrinsic relationState : Bool → Bool),
      (∀ s, actual s) ∧
      WaslFasl.ConnectionFourteenAudit.Invariant intrinsic ∧
      WaslFasl.ConnectionFourteenAudit.VariableState relationState) ∧
    (∃ (actual : Bool → Prop) (prior : Bool → Bool → Prop),
      (∀ a, actual a) ∧ (∀ a, ¬ prior a a) ∧
      (∀ a b c, prior a b → prior b c → prior a c) ∧ prior false true) :=
  ⟨ConnectionsElevenToFifteenAudit.W14.intrinsic_state_can_remain_invariant_while_relation_varies,
   ConnectionsElevenToFifteenAudit.W14.distinct_actual_ground_can_exist_without_self_priority⟩
#print axioms corrected_scope_preserves_motion_core_and_causal_boundary
end W14

namespace W147
theorem corrected_scope :
    ∃ (routeSucceeds realized : Prop), ¬ routeSucceeds ∧ realized :=
  ConnectionsElevenToFifteenAudit.W147.failed_proof_routes_do_not_entail_nonexistence
#print axioms corrected_scope
end W147

namespace W15
theorem corrected_scope {Bearer Act : Type}
    (p : ConnectionsElevenToFifteenAudit.W15.DirectedPotency Bearer Act) :
    (∃ a, ConnectionsElevenToFifteenAudit.W15.SpecialMotionRelation p a) ∧
    (∃ b, b = p.bearer ∧
      ∃ a, ConnectionsElevenToFifteenAudit.W15.SpecialMotionRelation p a) :=
  ⟨ConnectionsElevenToFifteenAudit.W15.directed_potency_has_special_motion_relation p,
   ConnectionsElevenToFifteenAudit.W15.special_motion_relation_retains_its_bearer p⟩
#print axioms corrected_scope
end W15

namespace W16
theorem corrected_internal_scope (form hyle : Prop)
    (noForm : ¬ form) (noHyle : ¬ hyle) :
    ¬ (form ∨ hyle) := by
  intro h
  cases h with
  | inl hf => exact noForm hf
  | inr hh => exact noHyle hh

theorem external_ground_is_outside_internal_hylomorphic_exhaustion :
    (∀ x, ¬ RemainingSevenUniversalIndependence.DistinctExternalGround.Form x) ∧
    (∀ x, ¬ RemainingSevenUniversalIndependence.DistinctExternalGround.Hyle x) ∧
    RemainingSevenUniversalIndependence.DistinctExternalGround.Ground false true :=
  RemainingSevenUniversalIndependence.DistinctExternalGround.external_ground_survives_exclusion_of_form_and_hyle

#print axioms corrected_internal_scope
#print axioms external_ground_is_outside_internal_hylomorphic_exhaustion
end W16

end WaslFasl.RemainingSevenFinalClosure
