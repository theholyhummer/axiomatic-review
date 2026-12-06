import BookProofs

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

theorem conditional_goal_from_assumed_bridge_fields (c : Context) : Goal c := by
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
  fun h => h.1 (conditional_goal_from_assumed_bridge_fields c)

theorem no_refute (c : Context) :
    ((¬ Goal c) ∧ ¬ BridgeBundle c) → False :=
  fun h => h.2 (bridge_bundle c)

theorem recovery (c : Context) : (¬ ¬ Goal c) → Goal c :=
  fun _ => conditional_goal_from_assumed_bridge_fields c

#print axioms bridge_bundle
#print axioms conditional_goal_from_assumed_bridge_fields
#print axioms split_bridge
#print axioms yes_refute
#print axioms no_refute
#print axioms recovery

end W10

namespace W0

def Appears (_ : Bool) : Prop := True
def External (x : Bool) : Prop := x = true
def TrueJudgment (x : Bool) : Prop := x = true

theorem true_judgment_reaches_external (x : Bool) :
    TrueJudgment x → External x := fun h => h

theorem appearance_alone_does_not_force_externality :
    ∃ x, Appears x ∧ ¬ External x := by
  refine ⟨false, True.intro, ?_⟩
  intro h
  nomatch h

theorem corrected_scope :
    (∀ x, TrueJudgment x → External x) ∧
    (∃ x, Appears x ∧ ¬ External x) :=
  ⟨true_judgment_reaches_external, appearance_alone_does_not_force_externality⟩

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

def Actual (_ : Bool) : Prop := True
def Prior (a b : Bool) : Prop := a = false ∧ b = true

theorem prior_irreflexive : ∀ a, ¬ Prior a a := by
  intro a h
  cases a with
  | false => nomatch h.2
  | true => nomatch h.1

theorem prior_transitive :
    ∀ a b c, Prior a b → Prior b c → Prior a c := by
  intro a b c hab hbc
  cases b with
  | false => nomatch hab.2
  | true => nomatch hbc.1

theorem distinct_actual_ground_model :
    (∀ a, Actual a) ∧ (∀ a, ¬ Prior a a) ∧
    (∀ a b c, Prior a b → Prior b c → Prior a c) ∧ Prior false true := by
  refine ⟨fun _ => True.intro, prior_irreflexive, prior_transitive, ?_⟩
  exact ⟨rfl, rfl⟩

theorem corrected_scope_preserves_motion_core_and_causal_boundary :
    ∃ (actual : Bool → Prop) (prior : Bool → Bool → Prop),
      (∀ a, actual a) ∧ (∀ a, ¬ prior a a) ∧
      (∀ a b c, prior a b → prior b c → prior a c) ∧ prior false true :=
  ⟨Actual, Prior, distinct_actual_ground_model⟩

#print axioms corrected_scope_preserves_motion_core_and_causal_boundary
end W14

namespace W147

theorem corrected_scope :
    ∃ (routeSucceeds realized : Prop), ¬ routeSucceeds ∧ realized :=
  ⟨False, True, fun h => h, True.intro⟩

#print axioms corrected_scope
end W147

namespace W15

structure DirectedPotency (Bearer Act : Type) where
  bearer : Bearer
  target : Act
  positive : True

def SpecialMotionRelation {Bearer Act : Type}
    (p : DirectedPotency Bearer Act) (a : Act) : Prop :=
  a = p.target

theorem directed_potency_has_special_motion_relation {Bearer Act : Type}
    (p : DirectedPotency Bearer Act) :
    ∃ a, SpecialMotionRelation p a :=
  ⟨p.target, rfl⟩

theorem corrected_scope {Bearer Act : Type}
    (p : DirectedPotency Bearer Act) :
    (∃ a, SpecialMotionRelation p a) ∧
    (∃ b, b = p.bearer ∧ ∃ a, SpecialMotionRelation p a) := by
  refine ⟨directed_potency_has_special_motion_relation p, p.bearer, rfl, ?_⟩
  exact directed_potency_has_special_motion_relation p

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

def Form (_ : Bool) : Prop := False
def Hyle (_ : Bool) : Prop := False
def Ground (a b : Bool) : Prop := a = false ∧ b = true

theorem external_ground_is_outside_internal_hylomorphic_exhaustion :
    (∀ x, ¬ Form x) ∧ (∀ x, ¬ Hyle x) ∧ Ground false true := by
  refine ⟨fun _ h => h, fun _ h => h, ?_⟩
  exact ⟨rfl, rfl⟩

#print axioms corrected_internal_scope
#print axioms external_ground_is_outside_internal_hylomorphic_exhaustion
end W16

end WaslFasl.RemainingSevenFinalClosure
