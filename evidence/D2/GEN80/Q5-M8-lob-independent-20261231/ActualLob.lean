import Init
namespace ActualLob
universe u
variable {J : Type u}
-- Orient relation as source -> target. Box looks strictly backwards.
def Box (R : J → J → Prop) (x : J) (P : J → Prop) : Prop :=
  ∀ y,R y x → P y
def Trans (R : J → J → Prop) : Prop := ∀ a b c,R a b → R b c → R a c
def LobAt (R : J → J → Prop) (x : J) (P : J → Prop) : Prop :=
  Box R x (fun y => Box R y P → P y) → Box R x P

theorem box_distribution (R : J → J → Prop) (x : J) (P Q : J → Prop) :
    Box R x (fun y => P y → Q y) → Box R x P → Box R x Q :=
  fun f h y e => f y e (h y e)

theorem box_positive_introspection (R : J → J → Prop) (trans : Trans R)
    (x : J) (P : J → Prop) : Box R x P → Box R x (fun y => Box R y P) :=
  fun h y yx z zy => h z (trans z y x zy yx)

theorem box_necessitation_of_global_truth (R : J → J → Prop) (P : J → Prop)
    (h : ∀ x,P x) (x : J) : Box R x P := fun y _ => h y

-- New local fixed-point reduction: no global well-foundedness. The required
-- fixed point in the original strict source cone is ANTITONE in Z; it does
-- not follow from the ordinary positive structural fixed point construction.
theorem local_diagonal_fixed_point_implies_lob (R : J → J → Prop) (trans : Trans R)
    (t : J) (P Z : J → Prop)
    (fixed : ∀ y,R y t → (Z y ↔ (Box R y Z → P y))) : LobAt R t P := by
  intro reflect
  have lift : ∀ x,R x t → Box R x Z → Box R x P := by
    intro x xt hz y yx
    exact (fixed y (trans y x t yx xt)).1 (hz y yx)
      (fun z zy => hz z (trans z y x zy yx))
  have bz : Box R t Z := by
    intro x xt
    exact (fixed x xt).2 (fun hz => reflect x xt (lift x xt hz))
  intro x xt
  exact (fixed x xt).1 (bz x xt) (fun y yx => bz y (trans y x t yx xt))

-- Classical truth/provability is NOT identified with actual acceptance-right.
-- This is the local FRAME counterpart of the syntactic diagonal proof.
-- On every serial bad subset, a fully progressive predicate fails the box.
theorem serial_subset_obstructs_lob (R : J → J → Prop) (S : J → Prop) (t : J)
    (ht : S t) (serial : ∀ x,S x → ∃ y,R y x ∧ S y) :
    (∀ x, Box R x (fun y => ¬ S y) → ¬ S x) ∧
    ¬ LobAt R t (fun y => ¬ S y) := by
  have progress : ∀ x,Box R x (fun y => ¬ S y) → ¬S x := by
    intro x b sx
    rcases serial x sx with ⟨y,e,sy⟩
    exact b y e sy
  refine ⟨progress,?_⟩
  intro lob
  have b := lob (fun x _ => progress x)
  rcases serial t ht with ⟨y,e,sy⟩
  exact b y e sy

-- Antitone (not positive) guard: monotone fixed-point existence theorem
-- for a structure on which a certificate works cannot be applied here.
def Phi (R : J → J → Prop) (P Z : J → Prop) (x : J) : Prop := Box R x Z → P x

theorem diagonal_operator_antitone (R : J → J → Prop) (P Z Z' : J → Prop)
    (incl : ∀ x,Z x → Z' x) : ∀ x,Phi R P Z' x → Phi R P Z x :=
  fun _ h b => h (fun y e => incl y (b y e))

theorem diagonal_toggle_on_serial_false_frame (R : J → J → Prop)
    (serial : ∀ x,∃ y,R y x) :
    (∀ x,Phi R (fun _ => False) (fun _ => False) x) ∧
    (∀ x,¬ Phi R (fun _ => False) (fun _ => True) x) := by
  constructor
  · intro x b
    rcases serial x with ⟨y,e⟩
    exact b y e
  · intro x h
    exact h (fun _ _ => trivial)

-- A prior-language admission of syntax with the diagonal as a conservative
-- fixed-point extension cannot be interpreted faithfully on these frames.
-- This is an explicit NONEXISTENCE of a predicate assignment, not absence
-- of a known construction and not a claim that actual H has this model.
theorem serial_bad_subset_no_local_diagonal (R : J → J → Prop) (trans : Trans R)
    (S : J → Prop) (t : J) (ht : S t)
    (serial : ∀ x,S x → ∃ y,R y x ∧ S y) :
    ¬ ∃ Z : J → Prop,∀ y,R y t → (Z y ↔ Phi R (fun x => ¬S x) Z y) := by
  intro h
  rcases h with ⟨Z,fx⟩
  exact (serial_subset_obstructs_lob R S t ht serial).2
    (local_diagonal_fixed_point_implies_lob R trans t (fun x=> ¬S x) Z fx)

-- A full modal schema is much stronger than a single root-existence target.
theorem local_full_lob_excludes_self (R : J → J → Prop) (t : J)
    (full : ∀ P : J → Prop,LobAt R t P) : ¬ R t t := by
  intro loop
  let P : J → Prop := fun y => y ≠ t
  have prog : ∀ y, Box R y P → P y := by
    intro y b eq
    cases eq
    exact b t loop rfl
  exact full P (fun y _ => prog y) t loop rfl

theorem box_at_terminal_is_vacuous (R : J → J → Prop) (t : J)
    (terminal : ∀ y,¬ R y t) (P : J → Prop) : Box R t P :=
  fun y e => False.elim (terminal y e)

-- Original actual grant network; neither semantic frame valuations nor
-- syntactic derivability create H or N.
structure Network (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  actualEdge : ∀ i j,N i j → H i ∧ H j
variable (G : Network J)
inductive Anc : J → J → Prop
| edge {a b : J} : G.N a b → Anc a b
| join {a b c : J} : Anc a b → Anc b c → Anc a c

def Origin (a : J) : Prop := G.H a ∧ ∀ s,¬ G.N s a
def B (t : J) : Prop := ∃ a,Origin G a ∧ (a=t ∨ Anc G a t)
def GrantClass : Prop := ∀ x,G.H x → (∀ s,¬ G.N s x) ∨ (∃ s,G.N s x)

theorem ancestry_transitive : Trans (Anc G) := fun _ _ _ p q => Anc.join p q

theorem ancestor_actual {a t : J} (p : Anc G a t) : G.H a ∧ G.H t := by
  induction p with
  | edge e => exact G.actualEdge _ _ e
  | join _ _ ih1 ih2 => exact ⟨ih1.1,ih2.2⟩

theorem B_carries_along_actual_ancestry {x t : J} (hx : B G x) (p : Anc G x t) : B G t := by
  rcases hx with ⟨a,ori,eq | path⟩
  · subst a
    exact ⟨x,ori,Or.inr p⟩
  · exact ⟨a,ori,Or.inr (Anc.join path p)⟩

-- Actual grant classification is an explicit receipt. We do not use LEM
-- to turn absence of proof of transfer into a witnessed independent grant.
theorem B_progress_of_actual_grant_class (cl : GrantClass G) (x : J) (h : G.H x) :
    Box (Anc G) x (B G) → B G x := by
  intro bx
  rcases cl x h with direct | moved
  · exact ⟨x,⟨h,direct⟩,Or.inl rfl⟩
  · rcases moved with ⟨s,e⟩
    exact B_carries_along_actual_ancestry G (bx s (Anc.edge e)) (Anc.edge e)

theorem actual_root_from_local_lob (cl : GrantClass G) {t : J} (h : G.H t)
    (lob : LobAt (Anc G) t (B G)) : B G t := by
  have progress : Box (Anc G) t (fun y => Box (Anc G) y (B G) → B G y) := by
    intro y p
    exact B_progress_of_actual_grant_class G cl y (ancestor_actual G p).1
  exact B_progress_of_actual_grant_class G cl t h (lob progress)

-- New positive theorem for a local genuinely verified diagonal witness in
-- the SAME original actual ancestor relation. No global WF or finiteness.
theorem actual_root_from_local_diagonal (cl : GrantClass G) {t : J} (h : G.H t)
    (Z : J → Prop)
    (fixed : ∀ y,Anc G y t → (Z y ↔ (Box (Anc G) y Z → B G y))) : B G t :=
  actual_root_from_local_lob G cl h
    (local_diagonal_fixed_point_implies_lob (Anc G) (ancestry_transitive G) t (B G) Z fixed)

-- Sharp size of the missing local modal condition: under actual progress,
-- the B-instance of Lob at t is equivalent to ALL strict ancestors having
-- a connected actual A (stronger than merely target B in a branching cone).
theorem local_lob_B_iff_all_ancestors_rooted (cl : GrantClass G) (t : J) :
    LobAt (Anc G) t (B G) ↔ Box (Anc G) t (B G) := by
  constructor
  · intro lob
    apply lob
    intro y p
    exact B_progress_of_actual_grant_class G cl y (ancestor_actual G p).1
  · exact fun b _ => b

-- The diagonal closure on B is itself equivalent to all ancestors rooted.
-- It is a useful independent route ONLY if fixed-point existence is proved
-- in an occurrence-faithful modal language, not posited as a reformulation.
theorem local_diagonal_B_iff_all_ancestors_rooted (cl : GrantClass G) (t : J) :
    (∃ Z : J → Prop,∀ y,Anc G y t → (Z y ↔ (Box (Anc G) y Z → B G y))) ↔
      Box (Anc G) t (B G) := by
  constructor
  · intro h
    rcases h with ⟨Z,fixed⟩
    exact (local_lob_B_iff_all_ancestors_rooted G cl t).1
      (local_diagonal_fixed_point_implies_lob (Anc G) (ancestry_transitive G) t (B G) Z fixed)
  · intro b
    refine ⟨fun _ => True,?_⟩
    intro y p
    exact ⟨fun _ _ => b y p,fun _ => trivial⟩

-- A genuine restricted certificate: reflection along SOME actual selected
-- source relation W suffices if every non-origin actual cone occurrence has
-- an incoming selected edge and W is locally well-founded by its actual
-- certificate. Does not impose well-foundedness on every N edge.
-- Acc is a proof object supplied by an independent source certificate, not
-- a claim inferred by graph syntax. The result returns the ORIGINAL N path.
theorem actual_root_from_selected_accessible_certificate
    (cl : GrantClass G) (W : J → J → Prop)
    (included : ∀ i j,W i j → G.N i j) {t : J}
    (selection : ∀ x,G.H x → (x=t ∨ Anc G x t) → (∃ s,G.N s x) → ∃ s,W s x)
    (actual : G.H t) (accessible : Acc W t) : B G t := by
  have aux : ∀ x,Acc W x → G.H x → (x=t ∨ Anc G x t) → B G x := by
    intro x ax
    induction ax with
    | intro x _ ih =>
      intro hx cone
      rcases cl x hx with dir | tr
      · exact ⟨x,⟨hx,dir⟩,Or.inl rfl⟩
      · rcases selection x hx cone tr with ⟨s,e⟩
        have n := included s x e
        have sp : s=t ∨ Anc G s t := by
          rcases cone with eq | path
          · subst x
            exact Or.inr (Anc.edge n)
          · exact Or.inr (Anc.join (Anc.edge n) path)
        exact B_carries_along_actual_ancestry G
          (ih s e (G.actualEdge _ _ n).1 sp) (Anc.edge n)
  exact aux t accessible actual (Or.inl rfl)

-- Syntactic abstract derivability conditions; all are separate from H/N.
-- Explicit proof-level fixed-point construction and internalization, not a
-- mere meta-level conditional or a semantic occurrence membership test.
structure Provability (F : Type u) where
  P : F → Prop
  imp : F → F → F
  box : F → F
  mp : ∀ a b,P (imp a b) → P a → P b
  compose : ∀ a b c,P (imp a b) → P (imp b c) → P (imp a c)
  common : ∀ a b c,P (imp a b) → P (imp a (imp b c)) → P (imp a c)
  K : ∀ a b,P (imp (box (imp a b)) (imp (box a) (box b)))
  necessitate : ∀ a,P a → P (box a)
  four : ∀ a,P (imp (box a) (box (box a)))
  diagonal : ∀ a,∃ d,P (imp d (imp (box d) a)) ∧ P (imp (imp (box d) a) d)

theorem syntactic_lob_rule {F : Type u} (D : Provability F) (p : F)
    (reflection : D.P (D.imp (D.box p) p)) : D.P p := by
  rcases D.diagonal p with ⟨d,fw,bk⟩
  have step1 := D.mp _ _ (D.K d (D.imp (D.box d) p)) (D.necessitate _ fw)
  have step2 := D.compose _ _ _ step1 (D.K (D.box d) p)
  have step3 := D.common _ _ _ (D.four d) step2
  have step4 := D.compose _ _ _ step3 reflection
  have provedD := D.mp _ _ bk step4
  exact D.mp _ _ step4 (D.necessitate _ provedD)

-- If this syntactic provability predicate also internalizes unrestricted
-- reflection, every formula becomes provable. Actual H is not this syntax.
theorem syntactic_internal_unrestricted_reflection_collapses {F : Type u}
    (D : Provability F) (reflectAll : ∀ p,D.P (D.imp (D.box p) p)) : ∀ p,D.P p :=
  fun p => syntactic_lob_rule D p (reflectAll p)

-- SEMANTIC-ONLY rootless frame. All nodes have a strict earlier source index;
-- K, necessitation and 4 are sound, progression holds, GL fails. No node is
-- asserted to carry an actual normative H by the example.
def Rootless (i j : Nat) : Prop := j < i

theorem rootless_transitive : Trans Rootless := fun _ _ _ e f => Nat.lt_trans f e

theorem rootless_irreflexive (n : Nat) : ¬ Rootless n n := Nat.lt_irrefl n

theorem rootless_progress_but_lob_fails (t : Nat) :
    (∀ x,Box Rootless x (fun _ => False) → False) ∧
    ¬ LobAt Rootless t (fun _ => False) := by
  have prog : ∀ x,Box Rootless x (fun _ => False) → False :=
    fun x b => b (x+1) (Nat.lt_succ_self x)
  exact ⟨prog,fun lob=> (lob (fun x _=> prog x)) (t+1) (Nat.lt_succ_self t)⟩

-- A branching transitive frame with one root accessible from EVERY node,
-- yet an infinite strict-rootward chain remains; GL fails for another P.
-- This separates theorem's weaker existence conclusion from full GL.
def BranchPrior : Option Nat → Option Nat → Prop
| none, some _ => True
| some i, some j => j < i
| _, _ => False

theorem branch_transitive : Trans BranchPrior := by
  intro a b c e f
  cases a <;> cases b <;> cases c <;> simp [BranchPrior] at e f ⊢
  all_goals first | contradiction | exact Nat.lt_trans f e

theorem branch_irreflexive (x : Option Nat) : ¬ BranchPrior x x := by
  cases x with
  | none => exact fun h => h
  | some n => exact Nat.lt_irrefl n

theorem branch_every_node_connected_to_root (x : Option Nat) :
    (∀ y,¬ BranchPrior y none) ∧ (x=none ∨ BranchPrior none x) := by
  constructor
  · intro y
    cases y <;> exact fun h => h
  · cases x with
    | none => exact Or.inl rfl
    | some n => exact Or.inr trivial

theorem branch_infinite_strict_sources (n : Nat) :
    BranchPrior (some (n+1)) (some n) := Nat.lt_succ_self n

def RootOnly (x : Option Nat) : Prop := x = none

theorem branch_gl_fails_despite_all_rooted (n : Nat) :
    ¬ LobAt BranchPrior (some n) RootOnly := by
  intro lob
  have prog : ∀ y,Box BranchPrior y RootOnly → RootOnly y := by
    intro y b
    cases y with
    | none => rfl
    | some i =>
      have bad := b (some (i+1)) (branch_infinite_strict_sources i)
      contradiction
  have bad := lob (fun y _=>prog y) (some (n+1)) (branch_infinite_strict_sources n)
  contradiction

#print axioms box_distribution
#print axioms box_positive_introspection
#print axioms box_necessitation_of_global_truth
#print axioms local_diagonal_fixed_point_implies_lob
#print axioms serial_subset_obstructs_lob
#print axioms diagonal_operator_antitone
#print axioms diagonal_toggle_on_serial_false_frame
#print axioms serial_bad_subset_no_local_diagonal
#print axioms local_full_lob_excludes_self
#print axioms box_at_terminal_is_vacuous
#print axioms ancestry_transitive
#print axioms ancestor_actual
#print axioms B_carries_along_actual_ancestry
#print axioms B_progress_of_actual_grant_class
#print axioms actual_root_from_local_lob
#print axioms actual_root_from_local_diagonal
#print axioms local_lob_B_iff_all_ancestors_rooted
#print axioms local_diagonal_B_iff_all_ancestors_rooted
#print axioms actual_root_from_selected_accessible_certificate
#print axioms syntactic_lob_rule
#print axioms syntactic_internal_unrestricted_reflection_collapses
#print axioms rootless_transitive
#print axioms rootless_irreflexive
#print axioms rootless_progress_but_lob_fails
#print axioms branch_transitive
#print axioms branch_irreflexive
#print axioms branch_every_node_connected_to_root
#print axioms branch_infinite_strict_sources
#print axioms branch_gl_fails_despite_all_rooted
end ActualLob
