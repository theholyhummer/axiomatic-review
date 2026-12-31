import Lean
namespace D2M8NormativeCondition

abbrev W := Bool × Bool × Bool
def A (w : W) : Prop := w.1 = true
def X (w : W) : Prop := w.2.1 = true
def B (w : W) : Prop := w.2.2 = true
def Permission (w : W) : Prop := A w ∨ X w
def Joint (w : W) : Prop := B w ∧ Permission w

inductive Mode where
  | operationOnly
  | mixed

inductive Occ where
  | a
  | b
  | condition
  | target

def Adm : Mode → W → Prop
  | .operationOnly => B
  | .mixed => fun w => A w ∧ B w

def actual : W := (true,true,true)

def SimpleGuard (w : W) : Prop := A w

def Content : Mode → Occ → W → Prop
  | _, .a => A
  | _, .b => B
  | .operationOnly, .condition => fun _ => SimpleGuard actual
  | .mixed, .condition => Permission
  | .operationOnly, .target => fun w => B w ∧ SimpleGuard actual
  | .mixed, .target => Joint

def Present : Mode → Occ → Prop
  | .operationOnly, .a => False
  | .operationOnly, .condition => False
  | _, _ => True

def Fit (m : Mode) (p : W → Prop) : Prop :=
  ∀ w, Adm m w → p w

def Strict (m : Mode) (p : W → Prop) : Prop :=
  Fit m p ∧ ¬ Fit m (fun w => ¬ p w)

def H (m : Mode) (o : Occ) : Prop :=
  Present m o ∧ Strict m (Content m o)

theorem domain_witness (m : Mode) : Adm m actual := by
  cases m with
  | operationOnly => exact rfl
  | mixed => exact ⟨rfl,rfl⟩

theorem strict_from_positive {m : Mode} {p : W → Prop} (h : Fit m p) :
    Strict m p := by
  refine ⟨h,?_⟩
  intro hr
  exact hr actual (domain_witness m) (h actual (domain_witness m))

theorem strict_transfer {m : Mode} {p q : W → Prop}
    (hp : Strict m p) (law : ∀ w, p w → q w) : Strict m q :=
  strict_from_positive (fun w hw => law w (hp.1 w hw))

theorem strict_joint {m : Mode} {p q : W → Prop}
    (hp : Strict m p) (hq : Strict m q) : Strict m (fun w => p w ∧ q w) :=
  strict_from_positive (fun w hw => ⟨hp.1 w hw,hq.1 w hw⟩)

-- Generated direct material A/B has each positive comparison from the
-- verified concrete admitted field, without a prior right in this grant.
theorem direct_a_mixed : H .mixed .a := by
  refine ⟨True.intro,strict_from_positive ?_⟩
  intro w hw
  exact hw.1

theorem direct_b (m : Mode) : H m .b := by
  cases m with
  | operationOnly =>
    exact ⟨True.intro,strict_from_positive (fun _ hw => hw)⟩
  | mixed =>
    exact ⟨True.intro,strict_from_positive (fun _ hw => hw.2)⟩

theorem condition_permission_law (w : W) : A w → Permission w := Or.inl

theorem condition_content_not_identical :
    ∃ w, Permission w ∧ ¬ A w := by
  refine ⟨(false,true,true),Or.inr rfl,?_⟩
  intro h
  cases h

-- The exact generated law preserving right from prior A to actual
-- judgement about joint-use permission.
theorem grant_condition_mixed (h : H .mixed .a) : H .mixed .condition :=
  ⟨True.intro,strict_transfer h.2 condition_permission_law⟩

-- Actual permission arises from rule plus its satisfied condition, not from
-- making an additional object-level binding claim about permission.
def RulePermission : Mode → Prop
  | .operationOnly => SimpleGuard actual
  | .mixed => Permission actual

theorem actual_permission (m : Mode) : RulePermission m := by
  cases m with
  | operationOnly => exact rfl
  | mixed => exact Or.inl rfl

-- A nontrivial factual rule condition is witnessed in the fixed operative
-- context, together with the prior right B. It is not a separately binding
-- assertion about that condition. The condition witness is consumed in
-- proving the output, but no H(condition) is used.
theorem guard_nontrivial : ∃ w, ¬ SimpleGuard w := by
  refine ⟨(false,true,true),?_⟩
  intro h
  cases h

theorem grant_target_operation (guard : RulePermission .operationOnly)
    (h : H .operationOnly .b) : H .operationOnly .target :=
  ⟨True.intro,strict_transfer h.2 (fun _ hB => ⟨hB,guard⟩)⟩

-- Mixed application CONSUMES the positive comparative claim about
-- permission and prior positive comparative B, not bare permission fact.
theorem grant_target_mixed (hb : H .mixed .b) (hc : H .mixed .condition) :
    H .mixed .target :=
  ⟨True.intro,strict_joint hb.2 hc.2⟩

theorem simple_actual : H .operationOnly .target :=
  grant_target_operation (actual_permission .operationOnly) (direct_b .operationOnly)

theorem mixed_actual_condition : H .mixed .condition :=
  grant_condition_mixed direct_a_mixed

theorem mixed_actual_target : H .mixed .target :=
  grant_target_mixed (direct_b .mixed) mixed_actual_condition

def E : Mode → Occ → Occ → Prop
  | .operationOnly, .b, .target => True
  | .mixed, .a, .condition => True
  | .mixed, .b, .target => True
  | .mixed, .condition, .target => True
  | _, _, _ => False

def Root (m : Mode) (o : Occ) : Prop :=
  H m o ∧ ¬ ∃ s, E m s o ∧ H m s

theorem actual_simple_permission_not_extra_claim :
    RulePermission .operationOnly ∧ ¬ H .operationOnly .condition :=
  ⟨actual_permission .operationOnly,fun h => h.1⟩

theorem simple_guard_fit_but_no_actual_H :
    Strict .operationOnly (Content .operationOnly .condition) ∧
    ¬ H .operationOnly .condition :=
  ⟨strict_from_positive (fun _ _ => actual_permission .operationOnly),fun h => h.1⟩

theorem root_b (m : Mode) : Root m .b := by
  refine ⟨direct_b m,?_⟩
  intro h
  obtain ⟨s,hs,_⟩ := h
  cases m <;> cases s <;> exact hs

theorem root_a_mixed : Root .mixed .a := by
  refine ⟨direct_a_mixed,?_⟩
  intro h
  obtain ⟨s,hs,_⟩ := h
  cases s <;> exact hs

theorem condition_is_actual_normative_source :
    H .mixed .condition ∧ E .mixed .condition .target :=
  ⟨mixed_actual_condition,True.intro⟩

theorem mixed_condition_not_independent : ¬ Root .mixed .condition := by
  intro h
  exact h.2 ⟨.a,True.intro,direct_a_mixed⟩

-- Exact receipt depends on all rights working in that application. This
-- tests source-attribution only, while the M1 preservation proof below
-- quantifies over ALL valuations preserving the actual material and laws.
def Receipt : Mode → (Occ → Prop) → Prop
  | .operationOnly, V => RulePermission .operationOnly ∧ V .b
  | .mixed, V => V .b ∧ V .condition

theorem actual_receipt (m : Mode) : Receipt m (H m) := by
  cases m with
  | operationOnly => exact ⟨actual_permission .operationOnly,direct_b .operationOnly⟩
  | mixed => exact ⟨direct_b .mixed,mixed_actual_condition⟩

theorem mixed_actual_condition_needed (V : Occ → Prop)
    (h : ¬ V .condition) : ¬ Receipt .mixed V := fun hr => h hr.2

-- Strong exact M1: finite generated proof, actual direct material locks,
-- all local rights-preserving clauses, every valuation satisfying them.
def Preserving : Mode → (Occ → Prop) → Prop
  | .operationOnly, V => V .b ∧ RulePermission .operationOnly ∧
      (RulePermission .operationOnly → V .b → V .target)
  | .mixed, V => V .a ∧ V .b ∧
      (V .a → V .condition) ∧
      (V .b → V .condition → V .target)

theorem preservation_actual (m : Mode) : Preserving m (H m) := by
  cases m with
  | operationOnly => exact ⟨direct_b .operationOnly,
      actual_permission .operationOnly,grant_target_operation⟩
  | mixed => exact ⟨direct_a_mixed,direct_b .mixed,
      grant_condition_mixed,grant_target_mixed⟩

theorem M1_all_preserving (m : Mode) (V : Occ → Prop)
    (h : Preserving m V) : ∀ o, Present m o → V o := by
  cases m with
  | operationOnly =>
    intro o ho
    cases o with
    | a => exact False.elim ho
    | b => exact h.1
    | condition => exact False.elim ho
    | target => exact h.2.2 h.2.1 h.1
  | mixed =>
    intro o _
    cases o with
    | a => exact h.1
    | b => exact h.2.1
    | condition => exact h.2.2.1 h.1
    | target => exact h.2.2.2 h.2.1 (h.2.2.1 h.1)

theorem M1_target (m : Mode) (V : Occ → Prop) (h : Preserving m V) :
    V .target := M1_all_preserving m V h .target
      (by cases m <;> exact True.intro)

inductive Path {I : Type} (e : I → I → Prop) : I → I → Prop where
  | self (x) : Path e x x
  | step {a b c} : Path e a b → e b c → Path e a c

-- The original foundation conclusion HOLDS here. This is a deliberately
-- ordinary finite, source-grounded proof system, not a countermodel to M8.
theorem M8_here_all_present (m : Mode) (o : Occ) (hp : Present m o) :
    ∃ s, Root m s ∧ Path (E m) s o := by
  cases m with
  | operationOnly =>
    cases o with
    | a => exact False.elim hp
    | condition => exact False.elim hp
    | b => exact ⟨.b,root_b .operationOnly,Path.self (e := E .operationOnly) Occ.b⟩
    | target => exact ⟨.b,root_b .operationOnly,
        Path.step (Path.self (e := E .operationOnly) Occ.b) True.intro⟩
  | mixed =>
    cases o with
    | a => exact ⟨.a,root_a_mixed,Path.self (e := E .mixed) Occ.a⟩
    | b => exact ⟨.b,root_b .mixed,Path.self (e := E .mixed) Occ.b⟩
    | condition => exact ⟨.a,root_a_mixed,Path.step (Path.self (e := E .mixed) Occ.a) True.intro⟩
    | target => exact ⟨.b,root_b .mixed,Path.step (Path.self (e := E .mixed) Occ.b) True.intro⟩

theorem admissible_simple_bridge_failure :
    H .operationOnly .target ∧ RulePermission .operationOnly ∧
    (∀ V, Preserving .operationOnly V → V .target) ∧
    ¬ H .operationOnly .condition :=
  ⟨simple_actual,actual_permission .operationOnly,
    M1_target .operationOnly,fun h => h.1⟩

theorem admissible_mixed_independence_failure :
    H .mixed .target ∧ RulePermission .mixed ∧
    (∀ V, Preserving .mixed V → V .target) ∧
    H .mixed .condition ∧ E .mixed .condition .target ∧
    ¬ Root .mixed .condition :=
  ⟨mixed_actual_target,actual_permission .mixed,M1_target .mixed,
    mixed_actual_condition,True.intro,mixed_condition_not_independent⟩

-- Best positive bridge, derived from M1 actual bindingness and Q4/M6
-- actual normative-condition edge, without classifying mere permission as
-- bindingness or assuming a source-free right of a descriptive fact.
def GeneralRoot {I : Type} (H : I → Prop) (N : I → I → Prop) (c : I) : Prop :=
  H c ∧ ¬ ∃ s, N s c ∧ H s

theorem from_M1_actual_condition {I : Type} (H Bind : I → Prop)
    (N WorksNormativelyInCondition : I → I → Prop) (c t : I)
    (m1 : ∀ i, Bind i → H i)
    (actualBindingOfC : Bind c)
    (noPriorGrantIntoC : ¬ ∃ s, N s c ∧ H s)
    (cRightActuallyWorks : WorksNormativelyInCondition c t)
    (conditionEdge : ∀ s i, WorksNormativelyInCondition s i → H s → N s i) :
    ∃ a, GeneralRoot H N a ∧ Path N a t := by
  have hc := m1 c actualBindingOfC
  exact ⟨c,⟨hc,noPriorGrantIntoC⟩,
    Path.step (Path.self c) (conditionEdge c t cRightActuallyWorks hc)⟩

theorem whole_from_local_actual_condition_classification {I : Type}
    (H Bind Used : I → Prop) (N Work : I → I → Prop)
    (m1 : ∀ i, Bind i → H i)
    (edge : ∀ s i, Work s i → H s → N s i)
    (receipts : ∀ t, Used t → GeneralRoot H N t ∨
      ∃ c, Bind c ∧ (¬ ∃ s, N s c ∧ H s) ∧ Work c t) :
    ∀ t, Used t → ∃ c, GeneralRoot H N c ∧ Path N c t := by
  intro t ht
  cases receipts t ht with
  | inl h => exact ⟨t,h,Path.self t⟩
  | inr h =>
    obtain ⟨c,hc,hi,hw⟩ := h
    exact from_M1_actual_condition H Bind N Work c t m1 hc hi hw edge

-- If actual permission judgement is derived through the very original
-- target right, calling that same occurrence an independently prior
-- source contradicts absence of prior transfer, not proposition identity.
theorem retrospective_not_independent {I : Type} (H : I → Prop)
    (N : I → I → Prop) (c t : I)
    (_actualHc : H c) (actualHt : H t) (derivedFromTarget : N t c) :
    ¬ GeneralRoot H N c :=
  fun hr => hr.2 ⟨t,derivedFromTarget,actualHt⟩

#print axioms domain_witness
#print axioms strict_from_positive
#print axioms strict_transfer
#print axioms strict_joint
#print axioms direct_a_mixed
#print axioms direct_b
#print axioms condition_permission_law
#print axioms condition_content_not_identical
#print axioms grant_condition_mixed
#print axioms actual_permission
#print axioms guard_nontrivial
#print axioms grant_target_operation
#print axioms grant_target_mixed
#print axioms simple_actual
#print axioms mixed_actual_condition
#print axioms mixed_actual_target
#print axioms actual_simple_permission_not_extra_claim
#print axioms simple_guard_fit_but_no_actual_H
#print axioms root_b
#print axioms root_a_mixed
#print axioms condition_is_actual_normative_source
#print axioms mixed_condition_not_independent
#print axioms actual_receipt
#print axioms mixed_actual_condition_needed
#print axioms preservation_actual
#print axioms M1_all_preserving
#print axioms M1_target
#print axioms M8_here_all_present
#print axioms admissible_simple_bridge_failure
#print axioms admissible_mixed_independence_failure
#print axioms from_M1_actual_condition
#print axioms whole_from_local_actual_condition_classification
#print axioms retrospective_not_independent
end D2M8NormativeCondition
