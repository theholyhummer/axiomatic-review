import Init
namespace CoherentField
universe u
variable {J : Type u}

/-- Actual grant occurrences, not mere content, system membership,
    evidential relations, or alternative derivability.
    The edge receipt is Q5 N*: a previously actual right itself works
    in the particular later grant. Q5 M1 supplies Binding -> H. -/
structure Ledger (J : Type u) where
  H : J → Prop
  Binding : J → Prop
  WorkRight : J → J → Prop
  N : J → J → Prop
  m1 : ∀ x, Binding x → H x
  edgeReceipt : ∀ s t,N s t ↔ H s ∧ H t ∧ WorkRight s t

variable (G : Ledger J)
inductive Path : J → J → Prop
| refl (x : J) : Path x x
| cons {a b c : J} : G.N a b → Path b c → Path a c

def A (x : J) : Prop := G.H x ∧ ∀ s,¬G.N s x
def B (t : J) : Prop := ∃ r,A G r ∧ Path G r t

/-- This is an actual *receipt*, not an inference from the lack of
    known sources. Q2 M10/Q5 M8 step 5. -/
def Classified (x : J) : Prop :=
  (∀ s, ¬G.WorkRight s x) ∨ ∃ s,G.H s ∧ G.WorkRight s x

def IndependentOfMembers (field : J → Prop) (x : J) : Prop :=
  ∀ s,field s → ¬G.WorkRight s x

theorem path_compose {a b c : J} (p : Path G a b) (q : Path G b c) : Path G a c := by
  induction p with
  | refl => exact q
  | cons e _ ih => exact Path.cons e (ih q)

theorem root_transport_path {s t : J} (root : B G s) (path : Path G s t) : B G t := by
  rcases root with ⟨r,ar,p⟩
  exact ⟨r,ar,path_compose G p path⟩

theorem actual_binding_direct_no_prior_right {x : J} (bind : G.Binding x)
    (noWork : ∀ s,¬G.WorkRight s x) : A G x :=
  ⟨G.m1 x bind,fun s e=>noWork s ((G.edgeReceipt s x).1 e).2.2⟩

theorem any_actual_right_direct_no_prior_right {x : J} (h : G.H x)
    (noWork : ∀ s,¬G.WorkRight s x) : A G x :=
  ⟨h,fun s e=>noWork s ((G.edgeReceipt s x).1 e).2.2⟩

theorem direct_joint_grant_is_connected_root {x : J} (bind : G.Binding x)
    (noWork : ∀ s,¬G.WorkRight s x) : B G x :=
  ⟨x,actual_binding_direct_no_prior_right G bind noWork,Path.refl x⟩

/-- An arbitrary, even infinite, family of joint output occurrences.
    The binding/no-prior-work receipts concern each original grant:
    no fresh aggregate proposition is introduced. -/
theorem simultaneous_joint_output_roots (family : J → Prop)
    (binding : ∀ x,family x → G.Binding x)
    (direct : ∀ x,family x → ∀ s,¬G.WorkRight s x) :
    ∀ x,family x → A G x :=
  fun x mem=>actual_binding_direct_no_prior_right G (binding x mem) (direct x mem)

theorem simultaneous_joint_outputs_connected (family : J → Prop)
    (binding : ∀ x,family x → G.Binding x)
    (direct : ∀ x,family x → ∀ s,¬G.WorkRight s x) :
    ∀ x,family x → B G x :=
  fun x mem=>⟨x,simultaneous_joint_output_roots G family binding direct x mem,Path.refl x⟩

/-- The distinction the coherentist can satisfy: empirical/member H
    never works as a prior right in this grant. The second disjunct
    gives an actual operative *outside* right, not an independent root. -/
theorem member_independence_actual_dichotomy (field : J → Prop) {x : J}
    (h : G.H x) (indep : IndependentOfMembers G field x)
    (receipt : Classified G x) :
    A G x ∨ ∃ s,¬field s ∧ G.H s ∧ G.N s x := by
  rcases receipt with direct | ⟨s,hs,work⟩
  · exact Or.inl (any_actual_right_direct_no_prior_right G h direct)
  · exact Or.inr ⟨s,fun m=>indep s m work,hs,(G.edgeReceipt s x).2 ⟨hs,h,work⟩⟩

theorem member_independent_mixed_actual_source (field : J → Prop) {x : J}
    (h : G.H x) (indep : IndependentOfMembers G field x)
    (receipt : Classified G x) (notRoot : ¬A G x) :
    ∃ s,¬field s ∧ G.H s ∧ G.N s x :=
  (member_independence_actual_dichotomy G field h indep receipt).resolve_left notRoot

/-- If the specific occurrence c really gave its right to t, it is
    an edge. An objective property/available argument alone is not
    the WorkRight receipt. -/
theorem actual_criterion_edge {c t : J} (hc : G.H c) (ht : G.H t)
    (work : G.WorkRight c t) : G.N c t :=
  (G.edgeReceipt c t).2 ⟨hc,ht,work⟩

theorem no_criterion_source_from_nonoperative_right {c t : J}
    (noWork : ¬G.WorkRight c t) : ¬G.N c t :=
  fun e=>noWork ((G.edgeReceipt c t).1 e).2.2

theorem no_criterion_source_without_actual_criterion_right {c t : J}
    (noH : ¬G.H c) : ¬G.N c t :=
  fun e=>noH ((G.edgeReceipt c t).1 e).1

/-- An actually distinct positively binding aggregate g, if its right
    was used in original grant t; not a newly constructed conjunction. -/
theorem actual_direct_aggregate_connects {g t : J} (bg : G.Binding g)
    (ht : G.H t) (noWork : ∀ s,¬G.WorkRight s g) (use : G.WorkRight g t) :
    B G t :=
  ⟨g,actual_binding_direct_no_prior_right G bg noWork,
    Path.cons (actual_criterion_edge G (G.m1 g bg) ht use) (Path.refl t)⟩

/-- A member-independent aggregate grant, with all actual original
    inputs preserved, can instead depend on an outside H. -/
theorem whole_grant_dichotomy (field : J → Prop) {g t : J}
    (bg : G.Binding g) (ht : G.H t) (indep : IndependentOfMembers G field g)
    (receipt : Classified G g) (use : G.WorkRight g t) :
    B G t ∨ ∃ c,¬field c ∧ G.H c ∧ Path G c t := by
  have edge := actual_criterion_edge G (G.m1 g bg) ht use
  rcases member_independence_actual_dichotomy G field (G.m1 g bg) indep receipt with ar | ⟨c,out,hc,e⟩
  · exact Or.inl ⟨g,ar,Path.cons edge (Path.refl t)⟩
  · exact Or.inr ⟨c,out,hc,Path.cons e (Path.cons edge (Path.refl t))⟩

/-- A priori insight r: actual priorless H with actual connected
    role in the original meta-criterion c. Its a priori status or
    possible availability does not substitute for the three receipts. -/
theorem direct_insight_through_actual_criterion {r c t : J}
    (br : G.Binding r) (direct : ∀ s,¬G.WorkRight s r)
    (hc : G.H c) (ht : G.H t) (rc : G.WorkRight r c) (ct : G.WorkRight c t) :
    B G t :=
  ⟨r,actual_binding_direct_no_prior_right G br direct,
    Path.cons (actual_criterion_edge G (G.m1 r br) hc rc)
      (Path.cons (actual_criterion_edge G hc ht ct) (Path.refl t))⟩

theorem direct_insight_through_actual_meta_and_whole {r c g t : J}
    (br : G.Binding r) (direct : ∀ s,¬G.WorkRight s r)
    (hc : G.H c) (hg : G.H g) (ht : G.H t)
    (rc : G.WorkRight r c) (cg : G.WorkRight c g) (gt : G.WorkRight g t) :
    B G t :=
  ⟨r,actual_binding_direct_no_prior_right G br direct,
    Path.cons (actual_criterion_edge G (G.m1 r br) hc rc)
    (Path.cons (actual_criterion_edge G hc hg cg)
      (Path.cons (actual_criterion_edge G hg ht gt) (Path.refl t)))⟩

/-- Mixed/opaque arbitrary source family: only one verified worked
    right with a source is needed, but its work remains the ORIGINAL
    joint application. No assumption of separable sufficient inputs. -/
theorem joint_application_one_connected_worked_right (family : J → Prop)
    {t : J} (ht : G.H t)
    (work : ∀ s,family s → G.H s ∧ G.WorkRight s t)
    (one : ∃ s,family s ∧ B G s) : B G t := by
  rcases one with ⟨s,mem,b⟩
  have receipt := work s mem
  exact root_transport_path G b
    (Path.cons (actual_criterion_edge G receipt.1 ht receipt.2) (Path.refl t))

/-- Strongest positive *conditional* exhaustion: original whole-joint
    grant worked with no member rights and either no prior rights
    whatsoever, or every outside worked right has a connected A.
    The second condition is not a consequence of member-independence. -/
theorem member_independence_plus_actual_outside_certificate (field : J → Prop) {t : J}
    (ht : G.H t) (indep : IndependentOfMembers G field t)
    (receipt : Classified G t)
    (outside : ∀ s,¬field s → G.N s t → B G s) :
    B G t := by
  rcases member_independence_actual_dichotomy G field ht indep receipt with ar | ⟨s,out,hs,e⟩
  · exact ⟨t,ar,Path.refl t⟩
  · exact root_transport_path G (outside s out e) (Path.cons e (Path.refl t))

/-- A relative doxastic/background guard is compatible with actual H
    in the specified field. Neither the guard nor the conditional is
    declared an epistemic right: the original binding receipt supplies H. -/
theorem conditional_background_actual_binding {D : Prop} {t : J}
    (actualGuard : D) (relativeBinding : D → G.Binding t) : G.H t :=
  G.m1 t (relativeBinding actualGuard)

end CoherentField

#print axioms CoherentField.path_compose
#print axioms CoherentField.root_transport_path
#print axioms CoherentField.actual_binding_direct_no_prior_right
#print axioms CoherentField.any_actual_right_direct_no_prior_right
#print axioms CoherentField.direct_joint_grant_is_connected_root
#print axioms CoherentField.simultaneous_joint_output_roots
#print axioms CoherentField.simultaneous_joint_outputs_connected
#print axioms CoherentField.member_independence_actual_dichotomy
#print axioms CoherentField.member_independent_mixed_actual_source
#print axioms CoherentField.actual_criterion_edge
#print axioms CoherentField.no_criterion_source_from_nonoperative_right
#print axioms CoherentField.no_criterion_source_without_actual_criterion_right
#print axioms CoherentField.actual_direct_aggregate_connects
#print axioms CoherentField.whole_grant_dichotomy
#print axioms CoherentField.direct_insight_through_actual_criterion
#print axioms CoherentField.direct_insight_through_actual_meta_and_whole
#print axioms CoherentField.joint_application_one_connected_worked_right
#print axioms CoherentField.member_independence_plus_actual_outside_certificate
#print axioms CoherentField.conditional_background_actual_binding
