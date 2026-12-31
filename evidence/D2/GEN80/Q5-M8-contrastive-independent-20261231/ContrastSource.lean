import Init
namespace ContrastSource
universe u v w

-- H* and ض*: the contrast of two choices within one evidence-respect.
-- It is not the contrast of two different proof-material profiles.
inductive Side
| accept | reject
def Strict (ge : Side → Side → Prop) (a b : Side) : Prop := ge a b ∧ ¬ge b a
def Plus (ge : Side → Side → Prop) : Prop := Strict ge Side.accept Side.reject
def Minus (ge : Side → Side → Prop) : Prop := Strict ge Side.reject Side.accept
theorem strict_choice_excludes_reverse {ge : Side → Side → Prop} (h : Plus ge) :
    ¬Minus ge := fun r=>h.2 r.1
theorem null_positive_permits_no_reverse : ∃ ge : Side → Side → Prop, ¬Plus ge ∧ ¬Minus ge :=
  ⟨fun _ _=>True,fun p=>p.2 True.intro,fun p=>p.2 True.intro⟩

-- Difference of profiles, given a COMPLETE determinant in the chosen
-- respect; parameterize the actual same-field comparison law.
-- The difference found is a difference of determinant data, not an H at
-- some original source occurrence.
theorem determinant_difference_of_strict_outcome {S : Type u} {D : Type v}
    (criterion : S → D) (rank : D → Side → Side → Prop)
    (actual alternate : S) (hp : Plus (rank (criterion actual)))
    (hn : ¬Plus (rank (criterion alternate))) :
    criterion actual ≠ criterion alternate := by
  intro equal
  exact hn (equal ▸ hp)

theorem preserved_whole_determinant_preserves_positive {S : Type u} {D : Type v}
    (criterion : S → D) (rank : D → Side → Side → Prop)
    (a b : S) (eq : criterion a = criterion b)
    (h : Plus (rank (criterion a))) : Plus (rank (criterion b)) := eq ▸ h

-- A negative/material condition can be a contrastively distinguishing
-- truth without constituting an epistemic right. Pure logic of values.
theorem absence_can_distinguish_truth {S : Type u} (material : S → Prop)
    (a b : S) (absence : ¬material a) (presence : material b) :
    ¬material a ∧ ¬(¬material b) := ⟨absence,fun n=>n presence⟩

-- Correlated domain test: no claim this is the actual normative H.
-- Even all admissible contrasts cannot distinguish two different
-- criteria/functions if the surgical variation is excluded.
abbrev Profile := Bool × Bool
def Admitted (p : Profile) : Prop := p.1 = p.2
def Test1 (p : Profile) : Bool := p.1
def Test2 (p : Profile) : Bool := p.2
theorem observational_equivalence_on_joint_field : ∀ p : Profile,Admitted p → Test1 p = Test2 p :=
  fun _ c=>c
theorem different_criteria_on_unadmitted_surgical_variation :
    ¬Admitted (false,true) ∧ Test1 (false,true) ≠ Test2 (false,true) := by
  constructor <;> intro h <;> cases h
theorem correlated_field_shared_actual_and_contrast : Admitted (true,true) ∧ Admitted (false,false) ∧
    Test1 (true,true) = true ∧ Test1 (false,false) = false ∧
    Test2 (true,true) = true ∧ Test2 (false,false) = false := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem admissible_covariation_not_identifying_off_field_criterion :
    (∀ p : Profile,Admitted p → Test1 p = Test2 p) ∧
    ∃ p : Profile,¬Admitted p ∧ Test1 p ≠ Test2 p :=
  ⟨observational_equivalence_on_joint_field,⟨(false,true),different_criteria_on_unadmitted_surgical_variation⟩⟩

-- Endpoint content may be available by another receipt. Never infer
-- survival of the original grant receipt from endpoint preservation.
theorem alternative_receipt_preserves_endpoint {Original Other : Prop}
    (originalLost : ¬Original) (alternative : Other) :
    (Original ∨ Other) ∧ ¬Original := ⟨Or.inr alternative,originalLost⟩

-- Actual normative grant occurrences, not abstract values on a diagram.
structure Ledger (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  actual : ∀ s t,N s t → H s ∧ H t

variable {J : Type u} (G : Ledger J)
inductive Path : J → J → Prop
| refl (x : J) : Path x x
| cons {a b c : J} : G.N a b → Path b c → Path a c

def A (x : J) : Prop := G.H x ∧ ∀ s,¬G.N s x
def B (t : J) : Prop := ∃ r,A G r ∧ Path G r t

-- Actual grant classification receipt, as opposed to inferred bivalence
-- from not knowing whether a prior right worked.
def Classified (x : J) : Prop := (∀ s,¬G.N s x) ∨ ∃ s,G.N s x

theorem path_compose {x y z : J} (p : Path G x y) (q : Path G y z) : Path G x z := by
  induction p with
  | refl => exact q
  | cons e _ ih => exact Path.cons e (ih q)
theorem transport_root {x y : J} (b : B G x) (p : Path G x y) : B G y := by
  rcases b with ⟨r,ar,path⟩
  exact ⟨r,ar,path_compose G path p⟩

-- SAME original application, including exact working roles, rule,
-- assumptions, joint permissions and original field. The receipt
-- concerns material at this original application (not mere outcome).
-- Native N*/6: removing a worked prior right removes attribution to
-- precisely that original application. Its contrapositive is expressed
-- constructively as incompatibility with a negative source valuation.
structure ContrastFrame (S : Type v) where
  Adm : S → Prop
  Value : S → J → Prop
  SameReceipt : S → J → Prop
  deletion : ∀ p s t,G.N s t → Adm p → SameReceipt p t → ¬(¬Value p s)

variable {S : Type v} (F : ContrastFrame G S)

-- For contrast profiles with positive/negative values explicitly
-- furnished, a working-right receipt must remain on the positive side.
-- Neither deletion nor lack of a known source asserts bivalence.
theorem retained_worked_right {p : S} {s t : J} (e : G.N s t)
    (ad : F.Adm p) (same : F.SameReceipt p t)
    (classified : F.Value p s ∨ ¬F.Value p s) : F.Value p s :=
  classified.resolve_right (F.deletion p s t e ad same)

theorem absence_in_same_receipt_excludes_original_edge {p : S} {s t : J}
    (ad : F.Adm p) (same : F.SameReceipt p t) (missing : ¬F.Value p s) :
    ¬G.N s t :=
  fun edge=>F.deletion p s t edge ad same missing

-- Positive criterion: contrast certificates covering EVERY possible
-- incoming original edge source. Candidate need not include unrelated
-- or target occurrences. Each contrast must be genuinely authorized
-- and replay the SAME actual application, not an alternative proof.
theorem source_exclusion_by_exact_recombination (Candidate : J → Prop) {t : J}
    (ht : G.H t) (covers : ∀ s,G.N s t → Candidate s)
    (tests : ∀ s,Candidate s → ∃ p,F.Adm p ∧ F.SameReceipt p t ∧ ¬F.Value p s) : A G t := by
  refine ⟨ht,?_⟩
  intro s edge
  rcases tests s (covers s edge) with ⟨p,ad,same,missing⟩
  exact absence_in_same_receipt_excludes_original_edge G F ad same missing edge

-- A local filter suffices: the replay can preserve other rights
-- anywhere else; only actual prior worked rights in THIS application
-- must have explicit positive source certificates if retained.
theorem root_from_local_contrast_replay {p : S} {t : J}
    (ht : G.H t) (receipt : Classified G t)
    (ad : F.Adm p) (same : F.SameReceipt p t)
    (classify : ∀ s,G.N s t → F.Value p s ∨ ¬F.Value p s)
    (priorCertificate : ∀ s,G.N s t → F.Value p s → B G s) :
    B G t := by
  rcases receipt with direct | ⟨s,e⟩
  · exact ⟨t,⟨ht,direct⟩,Path.refl t⟩
  · have hs := retained_worked_right G F e ad same (classify s e)
    exact transport_root G (priorCertificate s e hs) (Path.cons e (Path.refl t))

-- Even no classification is needed to extract an actual A from a
-- valid original receipt that omits every potential worked input.
theorem exact_replay_omitting_all_incoming {p : S} {t : J}
    (ht : G.H t) (ad : F.Adm p) (same : F.SameReceipt p t)
    (removed : ∀ s,G.N s t → ¬F.Value p s) : A G t :=
  ⟨ht,fun s e=>F.deletion p s t e ad same (removed s e)⟩

-- Useful actual connected theorem: if one original occurrence u in
-- target's real cone has this local contrast certificate, t closes
-- without making any claims about other branches or global profiles.
theorem ancestor_local_contrast_root {p : S} {u t : J}
    (hu : G.H u) (receipt : Classified G u) (actualPath : Path G u t)
    (ad : F.Adm p) (same : F.SameReceipt p u)
    (classify : ∀ s,G.N s u → F.Value p s ∨ ¬F.Value p s)
    (priorCertificate : ∀ s,G.N s u → F.Value p s → B G s) : B G t :=
  transport_root G (root_from_local_contrast_replay G F hu receipt ad same classify priorCertificate) actualPath

-- Explicit tests of B profile: any actual source in a replay is
-- preserved, not merely endpoint value. This only conditional on the
-- SAME witnessed application being realizable in the actual field.
theorem same_B_profile_replay_suffices {p : S} {t : J}
    (ht : G.H t) (receipt : Classified G t)
    (ad : F.Adm p) (same : F.SameReceipt p t)
    (profile : ∀ s,F.Value p s ↔ B G s)
    (classify : ∀ s,G.N s t → F.Value p s ∨ ¬F.Value p s) :
    B G t :=
  root_from_local_contrast_replay G F ht receipt ad same classify (fun s _ hv=>(profile s).1 hv)

theorem no_B_profile_replay_outside_B {p : S} {t : J}
    (ht : G.H t) (notB : ¬B G t) (ad : F.Adm p)
    (profile : ∀ s,F.Value p s ↔ B G s) :
    ¬F.SameReceipt p t := by
  intro same
  have ar : A G t := exact_replay_omitting_all_incoming G F ht ad same (fun s e hv=>notB (transport_root G ((profile s).1 hv) (Path.cons e (Path.refl t))))
  exact notB ⟨t,ar,Path.refl t⟩

-- Schaffer-style differential grounding space with exact original
-- occurrence owners. A differential path can stand for an actual
-- N path, but the soundness certificate is not automatic. Lifting
-- all incoming N at one selected contrast is a separate condition.
structure DifferenceSpace (K : Type w) where
  owner : K → J
  R : K → K → Prop
  actualPath : ∀ x y,R x y → Path G (owner x) (owner y)
variable {K : Type w} (D : DifferenceSpace G K)

def Fundamental (d : K) : Prop := ∀ c,¬D.R c d

def IncomingLift (d : K) : Prop :=
  ∀ s,G.N s (D.owner d) → ∃ c,D.owner c = s ∧ D.R c d

theorem actual_fundamental_difference_root {d : K}
    (hd : G.H (D.owner d)) (minimal : Fundamental G D d)
    (lift : IncomingLift G D d) : A G (D.owner d) := by
  refine ⟨hd,?_⟩
  intro s e
  rcases lift s e with ⟨c,_,r⟩
  exact minimal c r

theorem differential_source_with_actual_path_connects {d q : K}
    (hd : G.H (D.owner d)) (minimal : Fundamental G D d)
    (lift : IncomingLift G D d)
    (path : Path G (D.owner d) (D.owner q)) : B G (D.owner q) :=
  ⟨D.owner d,actual_fundamental_difference_root G D hd minimal lift,path⟩

theorem fundamental_differential_ground_connects_if_faithful {d q : K}
    (hd : G.H (D.owner d)) (minimal : Fundamental G D d)
    (lift : IncomingLift G D d) (ground : D.R d q) : B G (D.owner q) :=
  differential_source_with_actual_path_connects G D hd minimal lift (D.actualPath d q ground)

end ContrastSource

#print axioms ContrastSource.strict_choice_excludes_reverse
#print axioms ContrastSource.null_positive_permits_no_reverse
#print axioms ContrastSource.determinant_difference_of_strict_outcome
#print axioms ContrastSource.preserved_whole_determinant_preserves_positive
#print axioms ContrastSource.absence_can_distinguish_truth
#print axioms ContrastSource.observational_equivalence_on_joint_field
#print axioms ContrastSource.different_criteria_on_unadmitted_surgical_variation
#print axioms ContrastSource.correlated_field_shared_actual_and_contrast
#print axioms ContrastSource.admissible_covariation_not_identifying_off_field_criterion
#print axioms ContrastSource.alternative_receipt_preserves_endpoint
#print axioms ContrastSource.path_compose
#print axioms ContrastSource.transport_root
#print axioms ContrastSource.retained_worked_right
#print axioms ContrastSource.absence_in_same_receipt_excludes_original_edge
#print axioms ContrastSource.source_exclusion_by_exact_recombination
#print axioms ContrastSource.root_from_local_contrast_replay
#print axioms ContrastSource.exact_replay_omitting_all_incoming
#print axioms ContrastSource.ancestor_local_contrast_root
#print axioms ContrastSource.same_B_profile_replay_suffices
#print axioms ContrastSource.no_B_profile_replay_outside_B
#print axioms ContrastSource.actual_fundamental_difference_root
#print axioms ContrastSource.differential_source_with_actual_path_connects
#print axioms ContrastSource.fundamental_differential_ground_connects_if_faithful
