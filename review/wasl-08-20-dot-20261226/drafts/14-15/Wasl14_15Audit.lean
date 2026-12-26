import Init

namespace Wasl14_15Audit

-- First bridge (actual Word 14, step 3): conceptual admissibility and
-- a positive intrinsic acceptance power belong to different relations.
inductive Thing
  | still
  | changing
  deriving DecidableEq

structure AcceptanceFrame where
  realized : Thing → Prop
  conceivable : Thing → Prop
  intrinsicAppearancePower : Thing → Prop
  positiveAcceptance : Thing → Prop
  firstCarrier : Thing → Prop
  needsCarrierForExistence : Thing → Prop

def EarlierMaterials (f : AcceptanceFrame) : Prop :=
  (∀ x, f.realized x → f.conceivable x) ∧
  (∀ x, f.intrinsicAppearancePower x → f.positiveAcceptance x) ∧
  (∀ x, f.positiveAcceptance x → f.firstCarrier x) ∧
  (∀ x, f.positiveAcceptance x → f.needsCarrierForExistence x)

def UniversalExistenceCondition (f : AcceptanceFrame) : Prop :=
  ∀ x, f.realized x → f.needsCarrierForExistence x

def intrinsicPowerModel : AcceptanceFrame where
  realized := fun _ => True
  conceivable := fun _ => True
  intrinsicAppearancePower := fun x => x = .changing
  positiveAcceptance := fun x => x = .changing
  firstCarrier := fun x => x = .changing
  needsCarrierForExistence := fun x => x = .changing

theorem intrinsic_power_bridge_independent :
    EarlierMaterials intrinsicPowerModel ∧
    (∃ x, intrinsicPowerModel.realized x ∧ intrinsicPowerModel.conceivable x ∧
      ¬ intrinsicPowerModel.intrinsicAppearancePower x) ∧
    ¬ UniversalExistenceCondition intrinsicPowerModel := by
  constructor
  · exact ⟨fun _ _ => True.intro, fun _ h => h, fun _ h => h, fun _ h => h⟩
  constructor
  · refine ⟨Thing.still, True.intro, True.intro, ?_⟩
    intro h
    cases h
  · intro universal
    have h := universal Thing.still True.intro
    cases h

-- Second bridge (actual Word 14, steps 8/9 -> 10).
-- Predication of the same bearer at the rank of appearance power need not
-- establish its constitutive priority at the rank of existential actuality.
structure RankFrame where
  realized : Thing → Prop
  conceivable : Thing → Prop
  appearancePower : Thing → Prop
  positiveAcceptance : Thing → Prop
  hasFirstAcceptanceSubject : Thing → Prop
  priorInAppearance : Thing → Prop
  priorInRealization : Thing → Prop

def LocalWarrants (f : RankFrame) : Prop :=
  (∀ x, f.realized x → f.conceivable x) ∧
  (∀ x, f.conceivable x → f.appearancePower x) ∧
  (∀ x, f.appearancePower x → f.positiveAcceptance x) ∧
  (∀ x, f.positiveAcceptance x → f.hasFirstAcceptanceSubject x) ∧
  (∀ x, f.hasFirstAcceptanceSubject x → f.priorInAppearance x) ∧
  (f.priorInRealization .changing)

def RankGoal (f : RankFrame) : Prop :=
  ∀ x, f.realized x → f.hasFirstAcceptanceSubject x ∧ f.priorInRealization x

def distinctRankModel : RankFrame where
  realized := fun _ => True
  conceivable := fun _ => True
  appearancePower := fun _ => True
  positiveAcceptance := fun _ => True
  hasFirstAcceptanceSubject := fun _ => True
  priorInAppearance := fun _ => True
  priorInRealization := fun x => x = .changing

theorem appearance_priority_does_not_entail_realization_priority :
    LocalWarrants distinctRankModel ∧ ¬ RankGoal distinctRankModel := by
  constructor
  · exact ⟨fun _ _ => True.intro, fun _ _ => True.intro,
      fun _ _ => True.intro, fun _ _ => True.intro,
      fun _ _ => True.intro, rfl⟩
  · intro goal
    have h := (goal Thing.still True.intro).2
    cases h

-- The exact derivation succeeds if a rank bridge is given separately;
-- this conditional result is not evidence that the bridge itself holds.
theorem local_warrants_with_realization_bridge
    (f : RankFrame) (p : LocalWarrants f)
    (bridge : ∀ x, f.realized x → f.priorInAppearance x → f.priorInRealization x) :
    RankGoal f := by
  intro x actual
  have conceivable := p.1 x actual
  have power := p.2.1 x conceivable
  have acceptance := p.2.2.1 x power
  have firstSubject := p.2.2.2.1 x acceptance
  have appearancePrior := p.2.2.2.2.1 x firstSubject
  exact ⟨firstSubject, bridge x actual appearancePrior⟩

-- A more concrete material-domain interpretation: one carrier, two
-- successive states of one changing item, and a separately actual item.
-- The carrier remains identical across the changing item's states and admits
-- all considered forms.  The existence of actual change is retained.
inductive Time | earlier | later deriving DecidableEq
inductive Form | before | after deriving DecidableEq
inductive Matter | first deriving DecidableEq

def actual (_ : Time) (_ : Thing) : Prop := True

def formAt (t : Time) (x : Thing) : Form :=
  match t, x with
  | .later, .changing => .after
  | _, _ => .before

def isFirst (_ : Matter) : Prop := True
def bears (_ : Matter) (x : Thing) : Prop := x = .changing
def admits (_ : Matter) (_ : Form) : Prop := True
def accepts (m : Matter) (f : Form) : Prop := admits m f
def actualChange (x : Thing) : Prop :=
  actual .earlier x ∧ actual .later x ∧
    formAt .earlier x ≠ formAt .later x
def materialActuality (t : Time) (x : Thing) : Prop :=
  actual t x ∧ ∃ m, isFirst m ∧ bears m x ∧ accepts m (formAt t x)

theorem preceding_material_claims_and_actual_nonmaterial_item :
    (∃ x, actualChange x) ∧
    (∀ x, actualChange x → ∀ t, materialActuality t x) ∧
    (∃ m, isFirst m ∧ ∀ n, isFirst n → n = m) ∧
    (∀ m f, admits m f → accepts m f) ∧
    (∃ x t, actual t x ∧ ¬ materialActuality t x) := by
  refine ⟨⟨Thing.changing, True.intro, True.intro, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro x ch t
    cases x with
    | still => exact False.elim (ch.2.2 rfl)
    | changing => exact ⟨True.intro, Matter.first, True.intro, rfl, True.intro⟩
  · exact ⟨Matter.first, True.intro, fun n _ => by cases n; rfl⟩
  · exact fun _ _ h => h
  · refine ⟨Thing.still, Time.earlier, True.intro, ?_⟩
    intro hm
    obtain ⟨_, m, _, h, _⟩ := hm
    cases h

-- Word 15, section I: exhaustiveness and mutual incompatibility of the
-- four cases are consequences of independent binary judgment of the two
-- precise respective predicates.  No additional purported fifth case.
inductive Case where
  | existenceOnly
  | appearanceOnly
  | both
  | neither
  deriving DecidableEq

def Branch (e a : Prop) : Case → Prop
  | .existenceOnly => e ∧ ¬ a
  | .appearanceOnly => ¬ e ∧ a
  | .both => e ∧ a
  | .neither => ¬ e ∧ ¬ a

theorem four_case_coverage (e a : Prop) (he : e ∨ ¬ e) (ha : a ∨ ¬ a) :
    ∃ c, Branch e a c := by
  cases he with
  | inl E =>
      cases ha with
      | inl A => exact ⟨Case.both, E, A⟩
      | inr nA => exact ⟨Case.existenceOnly, E, nA⟩
  | inr nE =>
      cases ha with
      | inl A => exact ⟨Case.appearanceOnly, nE, A⟩
      | inr nA => exact ⟨Case.neither, nE, nA⟩

theorem four_case_no_outside (e a : Prop) (he : e ∨ ¬ e) (ha : a ∨ ¬ a) :
    ¬ ∀ c, ¬ Branch e a c := by
  intro out
  obtain ⟨c,h⟩ := four_case_coverage e a he ha
  exact out c h

theorem four_case_exclusive (e a : Prop) (c d : Case)
    (hc : Branch e a c) (hd : Branch e a d) : c = d := by
  cases c <;> cases d <;> first
    | rfl
    | exact False.elim (hd.1 hc.1)
    | exact False.elim (hc.1 hd.1)
    | exact False.elim (hd.2 hc.2)
    | exact False.elim (hc.2 hd.2)

#print axioms intrinsic_power_bridge_independent
#print axioms appearance_priority_does_not_entail_realization_priority
#print axioms local_warrants_with_realization_bridge
#print axioms preceding_material_claims_and_actual_nonmaterial_item
#print axioms four_case_coverage
#print axioms four_case_no_outside
#print axioms four_case_exclusive

end Wasl14_15Audit
