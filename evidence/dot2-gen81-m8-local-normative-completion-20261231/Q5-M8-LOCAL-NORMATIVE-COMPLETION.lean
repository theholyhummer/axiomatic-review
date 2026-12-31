import Init
namespace LocalNormativeCompletion
universe u v w
variable {J : Type u} {F : Type v}
def Box (R : J → J → Prop) (P : J → Prop) (x : J) : Prop :=
  ∀ s, R s x → P s
def Trans (R : J → J → Prop) : Prop :=
  ∀ a b c, R a b → R b c → R a c

-- The criterion identifies a strict positive right for this proposition
-- in this occurrence, not a right for a proposition describing it.
structure ActualCriterion (J : Type u) (F : Type v) where
  H : J → F → Prop
  Strict : J → F → Prop
  Criterion : J → F → Type w
  rightExact : ∀ y q, H y q ↔ Strict y q
  sourceReceipt : ∀ y q, Strict y q → Nonempty (Criterion y q)

theorem actual_H_gives_its_own_criterion
    (C : ActualCriterion J F) {y : J} {q : F} (h : C.H y q) :
    Nonempty (C.Criterion y q) :=
  C.sourceReceipt y q ((C.rightExact y q).1 h)

-- If it is actually the new proposition's comparison that has been
-- established, positivity follows from H* without a truth-to-right rule.
theorem strict_Z_gives_positive_H
    (C : ActualCriterion J F) (z : F) {y : J} (s : C.Strict y z) :
    C.H y z ∧ Nonempty (C.Criterion y z) :=
  ⟨(C.rightExact y z).2 s, C.sourceReceipt y z s⟩

-- Exact local check records the context, actual material identities,
-- permission to use them TOGETHER, and a validated code for this formula.
structure LocalCheck (J : Type u) (F : Type v) where
  Valid : J → F → Nat → Prop
  ActualSlots : J → J → Prop
  UsedSlot : Nat → J → Prop
  Faithful : J → Nat → Prop
  faithfulSlots : ∀ y p, Faithful y p → ∀ s, UsedSlot p s → ActualSlots s y

def ProvAt (D : LocalCheck J F) (y : J) (z : F) : Prop :=
  ∃ p, D.Valid y z p ∧ D.Faithful y p

-- Positive bridge for THIS exact criterion. Merely having the criterion
-- does not supply the required local, checked translation.
theorem criterion_to_local_code
    (C : ActualCriterion J F) (D : LocalCheck J F) {y : J} {z : F}
    (h : C.H y z)
    (translate : C.Criterion y z →
      ∃ p, D.Valid y z p ∧ D.Faithful y p) :
    ProvAt D y z := by
  rcases actual_H_gives_its_own_criterion C h with ⟨c⟩
  exact translate c

-- Local semantic adequacy, with the relevant actual slots and authorized
-- context, is sufficient for coding. It is not assumed for every H.
structure SemanticReceipt (J : Type u) (F : Type v) where
  Entails : J → F → Type w
  authorized : J → F → Prop
  operative : J → F → Prop

theorem exact_Q4_context_to_local_code
    (S : SemanticReceipt J F) (D : LocalCheck J F) {y : J} {z : F}
    (witness : Nonempty (S.Entails y z))
    (auth : S.authorized y z) (op : S.operative y z)
    (encode : S.authorized y z → S.operative y z →
      S.Entails y z → ∃ p, D.Valid y z p ∧ D.Faithful y p) :
    ProvAt D y z := by
  rcases witness with ⟨w⟩
  exact encode auth op w

-- A proposed proof by taking Z as an actual premise in this occurrence
-- cannot succeed when that slot does not belong to the original context.
-- This excludes that particular shortcut, not every possible real proof.
theorem unadmitted_assumption_not_faithful
    (D : LocalCheck J F) {y s : J} {p : Nat}
    (uses : D.UsedSlot p s) (absent : ¬ D.ActualSlots s y) :
    ¬ D.Faithful y p :=
  fun f => absent (D.faithfulSlots y p f s uses)

theorem self_assumption_not_prior_faithful
    (D : LocalCheck J F) (R : J → J → Prop) {y : J} {p : Nat}
    (strictPrior : ∀ s t, D.ActualSlots s t → R s t)
    (noReturn : ¬ R y y) (usesSelf : D.UsedSlot p y) :
    ¬ D.Faithful y p :=
  unadmitted_assumption_not_faithful D usesSelf
    (fun h => noReturn (strictPrior y y h))

-- New restricted, constructive diagonal proof. We can prove Z by an
-- explicit operation using soundness and exact progress. No truth->H rule,
-- positive introspection, complete access to all actual H, or B assumed.
theorem local_Z_from_syntactic_equation_and_soundness
    (R : J → J → Prop) (tr : Trans R) (t : J)
    (B Z Pr : J → Prop)
    (equation : ∀ y, R y t → (Z y ↔ (Box R Pr y → B y)))
    (sound : ∀ y, R y t → Pr y → Z y)
    (progress : ∀ y, R y t → Box R B y → B y) :
    Box R Z t := by
  intro y yt
  apply (equation y yt).2
  intro hp
  apply progress y yt
  intro s sy
  have st := tr s y t sy yt
  have zs := sound s st (hp s sy)
  exact (equation s st).1 zs (fun r rs => hp r (tr r s y rs sy))

-- Thus the one-template completeness direction is sufficient and does
-- not need arbitrary truth-to-proof. Exact normative/context authorization
-- of that constructed proof is the remaining issue.
theorem local_B_from_one_template_completeness
    (R : J → J → Prop) (tr : Trans R) (t : J)
    (B Z Pr : J → Prop)
    (equation : ∀ y, R y t → (Z y ↔ (Box R Pr y → B y)))
    (sound : ∀ y, R y t → Pr y → Z y)
    (progress : ∀ y, R y t → Box R B y → B y)
    (completeZ : ∀ y, R y t → Z y → Pr y) :
    Box R B t := by
  have bz := local_Z_from_syntactic_equation_and_soundness R tr t B Z Pr equation sound progress
  intro y yt
  exact (equation y yt).1 (bz y yt)
    (fun s sy => completeZ s (tr s y t sy yt) (bz s (tr s y t sy yt)))

theorem target_B_from_one_template_completeness
    (R : J → J → Prop) (tr : Trans R) (t : J)
    (B Z Pr : J → Prop)
    (equation : ∀ y, R y t → (Z y ↔ (Box R Pr y → B y)))
    (sound : ∀ y, R y t → Pr y → Z y)
    (progress : ∀ y, R y t → Box R B y → B y)
    (atTarget : Box R B t → B t)
    (completeZ : ∀ y, R y t → Z y → Pr y) : B t :=
  atTarget (local_B_from_one_template_completeness R tr t B Z Pr equation sound progress completeZ)

-- Exact obstruction on a putative residual target: the local equation,
-- soundness and actual progress construct Z at ALL strict source states,
-- yet their ALL having the named local proof would eliminate residuality.
-- No new graph model, no classical extraction of an individual missing code.
theorem residual_forces_template_truth_without_boxed_proof
    (R : J → J → Prop) (tr : Trans R) (t : J)
    (B Z Pr : J → Prop)
    (equation : ∀ y, R y t → (Z y ↔ (Box R Pr y → B y)))
    (sound : ∀ y, R y t → Pr y → Z y)
    (progress : ∀ y, R y t → Box R B y → B y)
    (atTarget : Box R B t → B t)
    (residual : ¬ B t) :
    Box R Z t ∧ ¬ Box R Pr t := by
  refine ⟨local_Z_from_syntactic_equation_and_soundness R tr t B Z Pr equation sound progress, ?_⟩
  intro hp
  apply residual
  apply atTarget
  intro y yt
  exact (equation y yt).1 (sound y yt (hp y yt))
    (fun s sy => hp s (tr s y t sy yt))

theorem residual_excludes_one_template_completeness
    (R : J → J → Prop) (tr : Trans R) (t : J)
    (B Z Pr : J → Prop)
    (equation : ∀ y, R y t → (Z y ↔ (Box R Pr y → B y)))
    (sound : ∀ y, R y t → Pr y → Z y)
    (progress : ∀ y, R y t → Box R B y → B y)
    (atTarget : Box R B t → B t)
    (residual : ¬ B t) :
    ¬ (∀ y, R y t → Z y → Pr y) := by
  have gap := residual_forces_template_truth_without_boxed_proof
    R tr t B Z Pr equation sound progress atTarget residual
  intro completeZ
  exact gap.2 (fun y e => completeZ y e (gap.1 y e))

-- Even the one-template completion hypothesis can be replaced with a
-- concrete strict criterion for Z (stated in the exact local comparison)
-- and an authorized code translation of that criterion.
theorem local_B_from_positive_criterion_translation
    (C : ActualCriterion J F) (D : LocalCheck J F)
    (R : J → J → Prop) (tr : Trans R) (t : J) (z : F)
    (B Z : J → Prop)
    (equation : ∀ y, R y t → (Z y ↔ (Box R (fun s => ProvAt D s z) y → B y)))
    (sound : ∀ y, R y t → ProvAt D y z → Z y)
    (progress : ∀ y, R y t → Box R B y → B y)
    (strictZ : ∀ y, R y t → Z y → C.Strict y z)
    (encode : ∀ y, R y t → C.Criterion y z →
      ∃ p, D.Valid y z p ∧ D.Faithful y p) :
    Box R B t :=
  local_B_from_one_template_completeness R tr t B Z
    (fun s => ProvAt D s z) equation sound progress
    (fun y e zy => criterion_to_local_code C D
      (strict_Z_gives_positive_H C z (strictZ y e zy)).1 (encode y e))

-- Stronger constructive version: the exact diagonal proof is a semantic
-- witness IN its authorized original context, no generalized truth->H.
-- It can obtain H of its conclusion only with actual rights on working
-- inputs and validated preservation (M1, Q4 M6).
structure M1Work (J : Type u) (F : Type v) where
  H : J → F → Prop
  Input : J → F → Type w
  inputRights : ∀ y z, Input y z → Prop
  lawful : ∀ y z, Input y z → Prop
  performed : ∀ y z, Input y z → Prop
  preservation : ∀ y z (i : Input y z),
    inputRights y z i → lawful y z i → performed y z i → H y z

theorem actually_performed_Z_gives_H
    (W : M1Work J F) {y : J} {z : F} {i : W.Input y z}
    (hr : W.inputRights y z i) (law : W.lawful y z i)
    (performed : W.performed y z i) : W.H y z :=
  W.preservation y z i hr law performed

-- Two-level reflection: proof of Z in a stronger permitted checker
-- is not yet proof at the exact checker named by the diagonal code.
-- A checked faithful promotion is the additional premise.
theorem stronger_checker_requires_promotion
    (Pr0 Pr1 : J → Prop) {y : J}
    (proofAt1 : Pr1 y) (promotion : Pr1 y → Pr0 y) : Pr0 y :=
  promotion proofAt1

#print axioms actual_H_gives_its_own_criterion
#print axioms strict_Z_gives_positive_H
#print axioms criterion_to_local_code
#print axioms exact_Q4_context_to_local_code
#print axioms unadmitted_assumption_not_faithful
#print axioms self_assumption_not_prior_faithful
#print axioms local_Z_from_syntactic_equation_and_soundness
#print axioms local_B_from_one_template_completeness
#print axioms target_B_from_one_template_completeness
#print axioms residual_forces_template_truth_without_boxed_proof
#print axioms residual_excludes_one_template_completeness
#print axioms local_B_from_positive_criterion_translation
#print axioms actually_performed_Z_gives_H
#print axioms stronger_checker_requires_promotion
end LocalNormativeCompletion
