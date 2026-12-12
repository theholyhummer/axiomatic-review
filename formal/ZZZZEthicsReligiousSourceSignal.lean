import Init

set_option warningAsError true

namespace WaslFasl.EthicsReligiousSourceSignal

universe u v

structure ProofState (R : Type u) (N : Type v) where
  religious : R → Prop
  normative : List N

def Bare {R : Type u} {N : Type v} (s : ProofState R N) : Prop :=
  s.normative = []

def NonBare {R : Type u} {N : Type v} (s : ProofState R N) : Prop :=
  ∃ n ns, s.normative = n :: ns

def PureReligiousStart {R : Type u} {N : Type v}
    (bundle : R → Prop) : ProofState R N :=
  { religious := bundle, normative := [] }

inductive Trace {R : Type u} {N : Type v}
    (Step : ProofState R N → ProofState R N → Prop) :
    ProofState R N → ProofState R N → Prop where
  | refl (s) : Trace Step s s
  | tail {a b c} : Trace Step a b → Step b c → Trace Step a c

def Successful {R : Type u} {N : Type v}
    (Step : ProofState R N → ProofState R N → Prop)
    (start final : ProofState R N) : Prop :=
  Trace Step start final ∧ NonBare final

def PremiseImport {R : Type u} {N : Type v}
    (start : ProofState R N) : Prop :=
  NonBare start

def BridgeOccurs {R : Type u} {N : Type v}
    (Step : ProofState R N → ProofState R N → Prop)
    (start final : ProofState R N) : Prop :=
  ∃ a b,
    Trace Step start a ∧
    Bare a ∧
    Step a b ∧
    NonBare b ∧
    Trace Step b final

def BridgeImport {R : Type u} {N : Type v}
    (Step : ProofState R N → ProofState R N → Prop)
    (start final : ProofState R N) : Prop :=
  Bare start ∧ BridgeOccurs Step start final

def PreservesBare {R : Type u} {N : Type v}
    (Step : ProofState R N → ProofState R N → Prop) : Prop :=
  ∀ {a b}, Step a b → Bare a → Bare b

def IndependentReligiousSourcehood {R : Type u} {N : Type v}
    (bundle : R → Prop)
    (Step : ProofState R N → ProofState R N → Prop) : Prop :=
  ∃ final,
    Successful Step (PureReligiousStart bundle) final ∧
    PreservesBare Step

theorem normative_shape_exhaustive
    {R : Type u} {N : Type v} (s : ProofState R N) :
    Bare s ∨ NonBare s := by
  cases hShape : s.normative with
  | nil =>
      apply Or.inl
      change s.normative = []
      exact hShape
  | cons n ns =>
      apply Or.inr
      change ∃ n' ns', s.normative = n' :: ns'
      exact ⟨n, ns, hShape⟩

theorem normative_shape_disjoint
    {R : Type u} {N : Type v} (s : ProofState R N) :
    ¬ (Bare s ∧ NonBare s) := by
  intro h
  obtain ⟨hBare, n, ns, hCons⟩ := h
  rw [hBare] at hCons
  cases hCons

theorem bare_to_nonbare_trace_has_bridge
    {R : Type u} {N : Type v}
    {Step : ProofState R N → ProofState R N → Prop}
    {start final : ProofState R N}
    (hTrace : Trace Step start final)
    (hStart : Bare start)
    (hFinal : NonBare final) :
    BridgeOccurs Step start final := by
  revert hFinal
  induction hTrace with
  | refl =>
      intro hFinal
      exact False.elim (normative_shape_disjoint start ⟨hStart, hFinal⟩)
  | @tail b c hPrefix hStep ih =>
      intro hFinal
      cases hShape : b.normative with
      | nil =>
          have hBareB : Bare b := hShape
          exact ⟨b, c, hPrefix, hBareB, hStep, hFinal, Trace.refl c⟩
      | cons n ns =>
          have hNonBareB : NonBare b := ⟨n, ns, hShape⟩
          obtain ⟨x, y, hStartX, hBareX, hXY, hNonBareY, hYB⟩ :=
            ih hNonBareB
          exact
            ⟨x, y, hStartX, hBareX, hXY, hNonBareY,
              Trace.tail hYB hStep⟩

theorem successful_argument_exhaustive
    {R : Type u} {N : Type v}
    {Step : ProofState R N → ProofState R N → Prop}
    {start final : ProofState R N}
    (hSuccess : Successful Step start final) :
    PremiseImport start ∨ BridgeImport Step start final := by
  obtain ⟨hTrace, hFinal⟩ := hSuccess
  cases hShape : start.normative with
  | nil =>
      apply Or.inr
      have hBareStart : Bare start := hShape
      exact
        ⟨hBareStart,
          bare_to_nonbare_trace_has_bridge
            hTrace hBareStart hFinal⟩
  | cons n ns =>
      apply Or.inl
      exact ⟨n, ns, hShape⟩

theorem successful_cases_disjoint
    {R : Type u} {N : Type v}
    {Step : ProofState R N → ProofState R N → Prop}
    {start final : ProofState R N} :
    ¬ (PremiseImport start ∧ BridgeImport Step start final) := by
  intro h
  exact normative_shape_disjoint start ⟨h.2.1, h.1⟩

theorem successful_argument_exactly_one
    {R : Type u} {N : Type v}
    {Step : ProofState R N → ProofState R N → Prop}
    {start final : ProofState R N}
    (hSuccess : Successful Step start final) :
    (PremiseImport start ∧ ¬ BridgeImport Step start final) ∨
    (BridgeImport Step start final ∧ ¬ PremiseImport start) := by
  cases successful_argument_exhaustive hSuccess with
  | inl hPremise =>
      exact Or.inl
        ⟨hPremise, fun hBridge =>
          successful_cases_disjoint ⟨hPremise, hBridge⟩⟩
  | inr hBridge =>
      exact Or.inr
        ⟨hBridge, fun hPremise =>
          successful_cases_disjoint ⟨hPremise, hBridge⟩⟩

theorem no_third_successful_case
    {R : Type u} {N : Type v}
    {Step : ProofState R N → ProofState R N → Prop}
    {start final : ProofState R N}
    (hSuccess : Successful Step start final)
    (noPremise : ¬ PremiseImport start)
    (noBridge : ¬ BridgeImport Step start final) :
    False := by
  cases successful_argument_exhaustive hSuccess with
  | inl hPremise =>
      exact noPremise hPremise
  | inr hBridge =>
      exact noBridge hBridge

theorem premise_import_contains_normative
    {R : Type u} {N : Type v}
    {start : ProofState R N}
    (hPremise : PremiseImport start) :
    NonBare start := by
  exact hPremise

theorem bridge_import_refutes_preservation
    {R : Type u} {N : Type v}
    {Step : ProofState R N → ProofState R N → Prop}
    {start final : ProofState R N}
    (hBridge : BridgeImport Step start final) :
    ¬ PreservesBare Step := by
  intro hPreserves
  obtain ⟨_, a, b, _, hBareA, hStep, hNonBareB, _⟩ := hBridge
  exact normative_shape_disjoint b
    ⟨hPreserves hStep hBareA, hNonBareB⟩

theorem pure_religious_start_is_bare
    {R : Type u} {N : Type v}
    (bundle : R → Prop) :
    Bare (PureReligiousStart (N := N) bundle) := by
  rfl

theorem trace_preserves_bare
    {R : Type u} {N : Type v}
    {Step : ProofState R N → ProofState R N → Prop}
    (hPreserves : PreservesBare Step)
    {start final : ProofState R N}
    (hTrace : Trace Step start final)
    (hStart : Bare start) :
    Bare final := by
  induction hTrace with
  | refl =>
      exact hStart
  | tail hPrefix hStep ih =>
      exact hPreserves hStep ih

theorem successful_pure_argument_requires_bridge
    {R : Type u} {N : Type v}
    {bundle : R → Prop}
    {Step : ProofState R N → ProofState R N → Prop}
    {final : ProofState R N}
    (hSuccess :
      Successful Step (PureReligiousStart bundle) final) :
    BridgeImport Step (PureReligiousStart bundle) final := by
  cases successful_argument_exhaustive hSuccess with
  | inl hPremise =>
      exact False.elim
        (normative_shape_disjoint (PureReligiousStart bundle)
          ⟨pure_religious_start_is_bare bundle, hPremise⟩)
  | inr hBridge =>
      exact hBridge

theorem no_success_under_bare_preservation
    {R : Type u} {N : Type v}
    (bundle : R → Prop)
    (Step : ProofState R N → ProofState R N → Prop)
    (hPreserves : PreservesBare Step) :
    ¬ ∃ final, Successful Step (PureReligiousStart bundle) final := by
  intro h
  obtain ⟨final, hTrace, hNonBareFinal⟩ := h
  have hBareFinal :
      Bare final :=
    trace_preserves_bare hPreserves hTrace
      (pure_religious_start_is_bare bundle)
  exact normative_shape_disjoint final
    ⟨hBareFinal, hNonBareFinal⟩

theorem no_independent_religious_sourcehood
    {R : Type u} {N : Type v}
    (bundle : R → Prop)
    (Step : ProofState R N → ProofState R N → Prop) :
    ¬ IndependentReligiousSourcehood bundle Step := by
  intro h
  obtain ⟨final, hSuccess, hPreserves⟩ := h
  exact no_success_under_bare_preservation
    bundle Step hPreserves ⟨final, hSuccess⟩

#print axioms normative_shape_exhaustive
#print axioms normative_shape_disjoint
#print axioms bare_to_nonbare_trace_has_bridge
#print axioms successful_argument_exhaustive
#print axioms successful_cases_disjoint
#print axioms successful_argument_exactly_one
#print axioms no_third_successful_case
#print axioms premise_import_contains_normative
#print axioms bridge_import_refutes_preservation
#print axioms trace_preserves_bare
#print axioms successful_pure_argument_requires_bridge
#print axioms no_success_under_bare_preservation
#print axioms no_independent_religious_sourcehood

end WaslFasl.EthicsReligiousSourceSignal
