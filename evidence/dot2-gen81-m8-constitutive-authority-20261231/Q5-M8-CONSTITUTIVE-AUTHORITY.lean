import Init
namespace ConstitutiveAuthority

-- Abstract positive route: an actual judgement may directly exhibit a
-- necessary constitutive condition. The positive normative criterion of
-- the PROPOSITION reporting that condition is a separate receipt.
theorem direct_condition_witness (Act C : Prop)
    (performed : Act) (constitutive : Act → C) : C :=
  constitutive performed

theorem same_act_excludes_condition_denial (Act C : Prop)
    (performed : Act) (constitutive : Act → C) : ¬ ¬ C :=
  fun denial => denial (constitutive performed)

-- A constructive actual material witness of C plus a separately proven
-- direct warrant law establishes H(C); no law is inferred from the
-- occurrence of the act alone, and no double-negation elimination.
theorem positive_direct_warrant_from_constitutive_witness
    (Act C Hc : Prop) (performed : Act) (constitutive : Act → C)
    (directWarrant : C → Hc) : Hc :=
  directWarrant (direct_condition_witness Act C performed constitutive)

universe u
variable {J : Type u}
def Origin (H : J → Prop) (N : J → J → Prop) (a : J) : Prop :=
  H a ∧ ∀ s, ¬ N s a
inductive Path (N : J → J → Prop) : J → J → Prop
| edge {s t} : N s t → Path N s t
| join {s t z} : Path N s t → Path N t z → Path N s z
def B (H : J → Prop) (N : J → J → Prop) (t : J) : Prop :=
  ∃ a, Origin H N a ∧ (a=t ∨ Path N a t)

theorem prior_free_constitutive_right_connects
    (H : J → Prop) (N : J → J → Prop) {c t : J}
    (positive : H c) (priorFree : ∀ s, ¬ N s c)
    (workedQuaRight : N c t) :
    B H N t :=
  ⟨c,⟨positive,priorFree⟩,Or.inr (Path.edge workedQuaRight)⟩

-- A REAL logical proof operation with an objectively verified
-- constitutive condition of validity, not a contingent diagnostic flag
-- for the truth of the subject matter. The propositions are mathematical
-- identities with actual proof material supplied where explicitly used.
def P : Prop := 2+2=4
def Q : Prop := 3+3=6
theorem p_material : P := rfl
theorem q_material : Q := rfl
theorem pq_material : P ∧ Q := ⟨p_material,q_material⟩

-- The objective permission and normative law are witnessed by the
-- uniform projection operation on all conjunction receipts.
def LogicalCondition : Prop := (P ∧ Q) → P
theorem logical_condition_has_direct_witness : LogicalCondition :=
  fun input => input.1

-- Actual proof acts carry a positive evidence receipt and exclude its
-- contradictory proof. Availability of mathematical truth is distinct
-- from actual supply/performance of this warrant.
structure Stage where
  premiseSupplied : Bool
  projectionPerformed : Bool
  reflectionSupplied : Bool

def InputGrant (s : Stage) : Prop := s.premiseSupplied = true ∧ P ∧ Q
def InputCounter : Prop := ¬ (P ∧ Q)
def InputH (s : Stage) : Prop := InputGrant s ∧ ¬ InputCounter

def TargetGrant (s : Stage) : Prop :=
  s.projectionPerformed = true ∧ InputH s ∧ P
def TargetCounter : Prop := ¬ P
def TargetH (s : Stage) : Prop := TargetGrant s ∧ ¬ TargetCounter

theorem given_direct_input_gives_strict_H {s : Stage}
    (receipt : s.premiseSupplied = true) : InputH s :=
  ⟨⟨receipt,pq_material⟩,fun contra=>contra pq_material⟩

-- This actually granted proof uses the input's positive right and a
-- verified operation. No inference from raw fact of its performance.
theorem preserve_actual_right_by_projection (s : Stage) :
    InputH s → s.projectionPerformed = true → TargetH s := by
  intro h performed
  have p := logical_condition_has_direct_witness h.1.2
  exact ⟨⟨performed,h,p⟩,fun contra => contra p⟩

-- The strong normative constitutive condition C is not merely that an
-- action happens or that a subject is psychologically compelled. It is
-- valid preservation of strict rights in EVERY admitted same-direction
-- valuation of its ORIGINALLY required material and performed operation.
def NormativeCondition : Prop :=
  ∀ s : Stage, InputH s → s.projectionPerformed = true → TargetH s

theorem normative_condition_objectively_verified : NormativeCondition :=
  preserve_actual_right_by_projection

-- Evidence/actual H of the proposition that the law is valid is another
-- judgement occurrence. It has a positive independently constructed
-- witness here (the arbitrary-input proof), but only when actually
-- supplied to judge that proposition.
def ConditionGrant (s : Stage) : Prop :=
  s.reflectionSupplied = true ∧ NormativeCondition
def ConditionCounter : Prop := ¬ NormativeCondition
def ConditionH (s : Stage) : Prop := ConditionGrant s ∧ ¬ ConditionCounter

theorem separately_supplied_direct_condition_H {s : Stage}
    (reflected : s.reflectionSupplied = true) : ConditionH s :=
  ⟨⟨reflected,normative_condition_objectively_verified⟩,
    fun contra=>contra normative_condition_objectively_verified⟩

-- Exact structural and normative condition NECESSARY for an actual
-- target grant: complete objective law and actual verified typed work.
-- It does not require that the law's validity assertion be a prior
-- ACTUAL normative premise.
def ConstitutiveActive (s : Stage) : Prop :=
  NormativeCondition ∧ LogicalCondition ∧ s.projectionPerformed = true

theorem every_target_H_has_working_constitutive_validity (s : Stage)
    (h : TargetH s) : ConstitutiveActive s :=
  ⟨normative_condition_objectively_verified,logical_condition_has_direct_witness,h.1.1⟩

-- Same actual source/effect, explicit reflection may be absent or
-- separately performed. The actual projection rule is the same verified
-- operation and remains objective across both stages.
def operationOnly : Stage := ⟨true,true,false⟩
def separatelyReflect : Stage := ⟨true,true,true⟩

theorem operation_only_actual_target : TargetH operationOnly :=
  preserve_actual_right_by_projection _ (given_direct_input_gives_strict_H rfl) rfl

theorem separate_reflection_actual_target : TargetH separatelyReflect :=
  preserve_actual_right_by_projection _ (given_direct_input_gives_strict_H rfl) rfl

theorem operation_only_condition_exists_no_propositional_H :
    ConstitutiveActive operationOnly ∧ ¬ ConditionH operationOnly := by
  refine ⟨every_target_H_has_working_constitutive_validity _ operation_only_actual_target,?_⟩
  intro h
  exact Bool.noConfusion h.1.1

theorem separate_reflection_condition_H : ConditionH separatelyReflect :=
  separately_supplied_direct_condition_H rfl

-- Exact original source-role network. Law validity is actual operative
-- work as a law; its propositional H is NOT an earlier granting material
-- for the typed projection. This distinction is the native M13 one.
inductive Occ where
| input
| target
| condition
deriving DecidableEq

def H (s : Stage) : Occ → Prop
| .input => InputH s
| .target => TargetH s
| .condition => ConditionH s

def N (s : Stage) : Occ → Occ → Prop
| .input, .target => TargetH s
| _, _ => False

theorem every_actual_N_has_rights_and_valid_operation (s : Stage)
    {a b : Occ} (n : N s a b) :
    H s a ∧ H s b ∧ ConstitutiveActive s := by
  cases a <;> cases b <;> try contradiction
  exact ⟨n.1.2.1,n,every_target_H_has_working_constitutive_validity s n⟩

theorem original_input_is_direct (s : Stage) (h : InputH s) :
    Origin (H s) (N s) .input := by
  refine ⟨h,?_⟩
  intro a
  cases a <;> exact fun n=>n

theorem separate_condition_is_direct (s : Stage) (h : ConditionH s) :
    Origin (H s) (N s) .condition := by
  refine ⟨h,?_⟩
  intro a
  cases a <;> exact fun n=>n

theorem condition_has_no_actual_source_edge (s : Stage) (a : Occ) :
    ¬ N s .condition a := by
  cases a <;> exact fun e=>e

theorem no_source_path_from_condition (s : Stage) (a : Occ) :
    ¬ Path (N s) .condition a := by
  intro p
  have aux : ∀ {x y : Occ}, Path (N s) x y →
      x = Occ.condition → False := by
    intro x y po
    induction po with
    | edge n =>
      intro e
      exact condition_has_no_actual_source_edge s _ (e ▸ n)
    | join p q ih _ =>
      exact ih
  exact aux p rfl

theorem working_constitutive_norm_without_its_propositional_H :
    H operationOnly .target ∧
      ConstitutiveActive operationOnly ∧
      ¬ H operationOnly .condition ∧
      ¬ N operationOnly .condition .target :=
  ⟨operation_only_actual_target,operation_only_condition_exists_no_propositional_H.1,
    operation_only_condition_exists_no_propositional_H.2,
    condition_has_no_actual_source_edge _ _⟩

-- Stronger concession: independently granted strict H of the ENTIRE
-- objectively valid normative condition exists, and the same actual
-- target works. Neither direct edge nor any original source path from
-- that reflective judgement to target follows.
theorem even_direct_positive_condition_H_not_original_source :
    H separatelyReflect .target ∧
      ConstitutiveActive separatelyReflect ∧
      Origin (H separatelyReflect) (N separatelyReflect) .condition ∧
      ¬ Path (N separatelyReflect) .condition .target :=
  ⟨separate_reflection_actual_target,
    every_target_H_has_working_constitutive_validity _ separate_reflection_actual_target,
    separate_condition_is_direct _ separate_reflection_condition_H,
    no_source_path_from_condition _ _⟩

-- Actual target strictly warranted by the original actual input and
-- remains rooted: we are testing a constitutive-H bridge, NOT denying
-- the original M8 in this ordinary demonstrative proof.
theorem every_actual_right_has_origin (s : Stage) (a : Occ) (h : H s a) :
    B (H s) (N s) a := by
  cases a with
  | input => exact ⟨_,original_input_is_direct s h,Or.inl rfl⟩
  | target =>
    exact ⟨_,original_input_is_direct s h.1.2.1,Or.inr (Path.edge h)⟩
  | condition => exact ⟨_,separate_condition_is_direct s h,Or.inl rfl⟩

theorem both_actual_target_receipts_rooted_not_by_condition :
    B (H operationOnly) (N operationOnly) .target ∧
      B (H separatelyReflect) (N separatelyReflect) .target ∧
      ¬ Path (N separatelyReflect) .condition .target :=
  ⟨every_actual_right_has_origin _ _ operation_only_actual_target,
    every_actual_right_has_origin _ _ separate_reflection_actual_target,
    no_source_path_from_condition _ _⟩

-- Objective law validity + direct right of its assertion each has
-- independently verified evidence. The original N connection is the
-- additional premise, not a theorem of its constitutive designation.
theorem conditional_full_connection_from_witness
    (Act C Hc : Prop) (performed : Act) (constitutive : Act → C)
    (directWarrant : C → Hc)
    (H0 : J → Prop) (N0 : J → J → Prop) {c t : J}
    (sameRight : Hc → H0 c) (priorFree : ∀ s, ¬ N0 s c)
    (usedAsRight : N0 c t) :
    B H0 N0 t :=
  prior_free_constitutive_right_connects H0 N0
    (sameRight (positive_direct_warrant_from_constitutive_witness Act C Hc
      performed constitutive directWarrant)) priorFree usedAsRight

#print axioms direct_condition_witness
#print axioms same_act_excludes_condition_denial
#print axioms positive_direct_warrant_from_constitutive_witness
#print axioms prior_free_constitutive_right_connects
#print axioms p_material
#print axioms q_material
#print axioms pq_material
#print axioms logical_condition_has_direct_witness
#print axioms given_direct_input_gives_strict_H
#print axioms preserve_actual_right_by_projection
#print axioms normative_condition_objectively_verified
#print axioms separately_supplied_direct_condition_H
#print axioms every_target_H_has_working_constitutive_validity
#print axioms operation_only_actual_target
#print axioms separate_reflection_actual_target
#print axioms operation_only_condition_exists_no_propositional_H
#print axioms separate_reflection_condition_H
#print axioms every_actual_N_has_rights_and_valid_operation
#print axioms original_input_is_direct
#print axioms separate_condition_is_direct
#print axioms condition_has_no_actual_source_edge
#print axioms no_source_path_from_condition
#print axioms working_constitutive_norm_without_its_propositional_H
#print axioms even_direct_positive_condition_H_not_original_source
#print axioms every_actual_right_has_origin
#print axioms both_actual_target_receipts_rooted_not_by_condition
#print axioms conditional_full_connection_from_witness
end ConstitutiveAuthority
