import BookProofs

namespace WaslFasl.QabliThreeTwentyOneTwentyTwoReview
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneMaterialWitnesses

-- Hypothesis occurrences retain their actual binder/context. This restricted
-- model tests the boundary of the earlier general four-role Trace theorem.
inductive Local : List Prop → Prop → Type where
  | here : Local (p :: Γ) p
  | there : Local Γ p → Local (q :: Γ) p

inductive ScopedTrace (old : Prop → Prop) (target : Prop) : List Prop → Prop → Type where
  | earlier {Γ p} : old p → ScopedTrace old target Γ p
  | unwarranted {Γ} : ScopedTrace old target Γ target
  | bound {Γ p} : Local Γ p → ScopedTrace old target Γ p
  | imply {Γ p q} : ScopedTrace old target (p :: Γ) q → ScopedTrace old target Γ (p → q)
  | apply {Γ p q} : ScopedTrace old target Γ (p → q) → ScopedTrace old target Γ p →
      ScopedTrace old target Γ q

def clean {old : Prop → Prop} {target p : Prop} {Γ : List Prop} :
    ScopedTrace old target Γ p → Prop
  | .earlier _ | .bound _ => True
  | .unwarranted => False
  | .imply a => clean a
  | .apply a b => clean a ∧ clean b

def openUse {old : Prop → Prop} {target p : Prop} {Γ : List Prop} :
    ScopedTrace old target Γ p → Prop
  | .earlier _ | .bound _ => False
  | .unwarranted => True
  | .imply a => openUse a
  | .apply a b => openUse a ∨ openUse b

theorem legitimate_discharge_not_bare_assumption (p : Prop) :
    let allowed : ScopedTrace (fun _ => False) p [] (p → p) := .imply (.bound .here)
    let forbidden : ScopedTrace (fun _ => False) p [] (p → p) := .imply .unwarranted
    clean allowed ∧ ¬ openUse allowed ∧ openUse forbidden := by
  exact ⟨True.intro, id, True.intro⟩

theorem same_content_prior_proof_is_not_open_use
    {old : Prop → Prop} {p : Prop} (prior : old p) :
    let trace : ScopedTrace old p [] p := .earlier prior
    clean trace ∧ ¬ openUse trace := by
  exact ⟨True.intro, id⟩

def Holds : List Prop → Prop
  | [] => True
  | p :: Γ => p ∧ Holds Γ

theorem lookup_bound {Γ : List Prop} {p : Prop} (located : Local Γ p) : Holds Γ → p := by
  induction located with
  | here => exact fun truth => truth.1
  | there _ ih => exact fun truth => ih truth.2

theorem scoped_clean_iff_no_open {old : Prop → Prop} {target p : Prop} {Γ : List Prop}
    (trace : ScopedTrace old target Γ p) : clean trace ↔ ¬ openUse trace := by
  induction trace with
  | earlier _ => exact ⟨fun _ h => h, fun _ => True.intro⟩
  | unwarranted => exact ⟨fun h _ => h, fun h => h True.intro⟩
  | bound _ => exact ⟨fun _ h => h, fun _ => True.intro⟩
  | imply _ ih => exact ih
  | apply _ _ iha ihb =>
    exact ⟨fun h bad => bad.elim (iha.mp h.1) (ihb.mp h.2),
      fun no => ⟨iha.mpr (fun bad => no (.inl bad)), ihb.mpr (fun bad => no (.inr bad))⟩⟩

theorem scoped_sound_from_actual_sources
    {old : Prop → Prop} {target p : Prop} {Γ : List Prop}
    (oldSound : ∀ q, old q → q) (trace : ScopedTrace old target Γ p) :
    clean trace → Holds Γ → p := by
  induction trace with
  | earlier source => exact fun _ _ => oldSound _ source
  | unwarranted => exact fun h _ => False.elim h
  | bound located => exact fun _ => lookup_bound located
  | imply _ ih => exact fun hc ambient localProof => ih hc ⟨localProof, ambient⟩
  | apply _ _ iha ihb => exact fun hc ambient => iha hc.1 ambient (ihb hc.2 ambient)

theorem four_scoped_roles
    {Index : Type} {old : Prop → Prop} {target : Prop}
    (oldSound : ∀ q, old q → q)
    (role : Index → EvidenceRole) (Γ : Index → List Prop) (claim : Index → Prop)
    (forest : ∀ i, ScopedTrace old target (Γ i) (claim i))
    (independent :
      (∀ i, role i = .material → clean (forest i)) ∧
      (∀ i, role i = .coverage → clean (forest i)) ∧
      (∀ i, role i = .failure → clean (forest i)) ∧
      (∀ i, role i = .refutation → clean (forest i))) :
    (¬ ∃ i, openUse (forest i)) ∧ (∀ i, Holds (Γ i) → claim i) := by
  have all := (all_roles_iff_each_actual_source Index role (fun i => clean (forest i))).mpr independent
  refine ⟨?_, fun i => scoped_sound_from_actual_sources oldSound (forest i) (all i)⟩
  rintro ⟨i, leaked⟩
  exact (scoped_clean_iff_no_open (forest i)).mp (all i) leaked

-- A nonempty path of actual grounds runs from each supporting node to its user.
inductive Path {Node : Type} (Edge : Node → Node → Prop) : Node → Node → Prop where
  | direct : Edge p q → Path Edge p q
  | extend : Path Edge p q → Edge q r → Path Edge p r

theorem strict_path {Node : Type} {Edge : Node → Node → Prop} {p q : Node}
    (rank : Node → Nat) (before : ∀ {x y}, Edge x y → rank x < rank y)
    (h : Path Edge p q) : rank p < rank q := by
  induction h with
  | direct h => exact before h
  | extend _ h ih => exact Nat.lt_trans ih (before h)

theorem same_foundation_cannot_feed_itself {Node : Type} {Edge : Node → Node → Prop} {p : Node}
    (rank : Node → Nat) (before : ∀ {x y}, Edge x y → rank x < rank y) :
    ¬ Path Edge p p := fun h => Nat.lt_irrefl _ (strict_path rank before h)

-- Seed and conditional are in the earlier record; the conclusion is not.
inductive Formula where | seed | conditional | result
def beforeRecord (f : Formula) : Prop := f = .seed ∨ f = .conditional
def oldInputs (_ : Unit) (f : Formula) : Prop := f = .seed ∨ f = .conditional
def oldOutput (_ : Unit) : Formula := .result
def namedOutput (_ : Unit) : Formula := .result

theorem proof_before_the_name :
    PriorProof beforeRecord oldInputs oldOutput .result :=
  .inferred () (fun _ h => .given h)

theorem old_result_is_new_to_record :
    ¬ beforeRecord .result ∧ PriorProof beforeRecord oldInputs oldOutput .result := by
  refine ⟨?_, proof_before_the_name⟩
  intro same
  cases same with
  | inl h => cases h
  | inr h => cases h

theorem later_name_preserves_all_old_contexts (Γ : Formula → Prop) (f : Formula) :
    NamedProof (fun x => beforeRecord x ∨ Γ x) oldInputs oldOutput namedOutput f ↔
    PriorProof (fun x => beforeRecord x ∨ Γ x) oldInputs oldOutput f :=
  established_names_are_conservative
    (base := fun x => beforeRecord x ∨ Γ x) (premise := oldInputs)
    (result := oldOutput) (material := namedOutput)
    (fun _ => .inferred () (fun _ h => .given (Or.inl h))) f

#print axioms legitimate_discharge_not_bare_assumption
#print axioms same_content_prior_proof_is_not_open_use
#print axioms scoped_clean_iff_no_open
#print axioms scoped_sound_from_actual_sources
#print axioms four_scoped_roles
#print axioms same_foundation_cannot_feed_itself
#print axioms old_result_is_new_to_record
#print axioms later_name_preserves_all_old_contexts
end WaslFasl.QabliThreeTwentyOneTwentyTwoReview
