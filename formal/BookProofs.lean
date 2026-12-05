import Std

set_option warningAsError true

-- قبلي −٢: minimal rules, independently of all later book declarations.
namespace WaslFasl.PriorMinusTwo.Core

inductive Derives : List Prop → Prop → Prop where
  | given {ctx : List Prop} {p : Prop} : p ∈ ctx → Derives ctx p
  | andLeft {ctx : List Prop} {p q : Prop} : Derives ctx (p ∧ q) → Derives ctx p
  | andRight {ctx : List Prop} {p q : Prop} : Derives ctx (p ∧ q) → Derives ctx q
  | impElim {ctx : List Prop} {p q : Prop} :
      Derives ctx (p → q) → Derives ctx p → Derives ctx q
  | impIntro {ctx : List Prop} {p q : Prop} :
      Derives (p :: ctx) q → Derives ctx (p → q)

theorem sound {ctx : List Prop} {p : Prop} (d : Derives ctx p) :
    (∀ a, a ∈ ctx → a) → p := by
  induction d with
  | given member => exact fun h => h _ member
  | andLeft _ ih => exact fun h => (ih h).1
  | andRight _ ih => exact fun h => (ih h).2
  | impElim _ _ ihImp ihArg => exact fun h => ihImp h (ihArg h)
  | impIntro _ ih =>
    intro h hp
    apply ih
    intro a member
    cases member with
    | head => exact hp
    | tail _ prior => exact h a prior

/-- This proof uses only the local hypothetical pair, even with an empty context. -/
theorem no_joint_in_context (ctx : List Prop) (p : Prop) :
    Derives ctx (¬ (p ∧ ¬ p)) :=
  .impIntro (.impElim (.andRight (.given List.mem_cons_self))
    (.andLeft (.given List.mem_cons_self)))

theorem no_joint (p : Prop) : ¬ (p ∧ ¬ p) :=
  sound (no_joint_in_context [] p) (fun _ h => nomatch h)

theorem apply_decisive_rejection {p : Prop} (evidence : p)
    (reject : p → False) : False :=
  reject evidence

/-- The two formulations have exactly the same logical content. -/
theorem rejection_equivalence (p : Prop) :
    (¬ (p ∧ ¬ p)) ↔ (∀ _ : p, (p → False) → False) :=
  ⟨fun noPair proof reject => noPair ⟨proof, reject⟩,
    fun rejectPair pair => rejectPair pair.1 pair.2⟩

/-- Prior in this proof-theoretic sense: derivable before any material premises,
    and valid under any additions to those premises. -/
theorem premise_independent (p : Prop) :
    Derives [] (¬ (p ∧ ¬ p)) ∧
      (∀ ctx : List Prop, Derives ctx (¬ (p ∧ ¬ p))) :=
  ⟨no_joint_in_context [] p, fun ctx => no_joint_in_context ctx p⟩

/-- A successful foundation must deliver evidence of its very claim.
    The constraint is uniform in the kind and number of foundations. -/
theorem every_delivered_ground {Foundation : Type u} {Presentation : Type v}
    {Judgment : Type w} (warrant : Judgment → Prop)
    (delivers : Foundation → Presentation → Judgment → Prop)
    (soundDelivery : ∀ origin presentation claim, delivers origin presentation claim → warrant claim) :
    ∀ origin presentation claim,
      ¬ (delivers origin presentation claim ∧ ¬ warrant claim) :=
  fun origin presentation claim pair =>
    apply_decisive_rejection (soundDelivery origin presentation claim pair.1) pair.2

theorem identity_presentation_recovers_no_joint (p : Prop)
    (uniform : ∀ (d : Prop), ¬ (d ∧ ¬ d)) : ¬ (p ∧ ¬ p) :=
  uniform p

/-- Negation introduction does not imply double-negation elimination. -/
theorem discharge_negative_hypothesis {p : Prop}
    (contradiction : (p → False) → False) : ¬ ¬ p :=
  contradiction

/-- Semantic transport preserves the role of evidence and rejection without
    identifying expression tokens or assuming propositional extensionality. -/
theorem language_transport {p q : Prop}
    (forward : p → q) (evidence : p) (rejection : q → False) : False :=
  rejection (forward evidence)

theorem equivalent_contents_preserve_prohibition {p q : Prop}
    (forward : p → q) (backward : q → p) :
    (¬ (p ∧ ¬ p)) ↔ (¬ (q ∧ ¬ q)) :=
  ⟨fun noP pair => noP ⟨backward pair.1, fun hp => pair.2 (forward hp)⟩,
   fun noQ pair => noQ ⟨forward pair.1, fun hq => pair.2 (backward hq)⟩⟩

/-- A claimed universal decisive refutation fails at any given instance.
    This is the denial of the prohibition, not a claim of another negation. -/
theorem no_decisive_denial_of_prohibition (p : Prop) :
    ¬ (¬ (p ∧ ¬ p) → False) :=
  fun reject => reject (no_joint p)

/-- Excluding a third case as rejection of both sides requires no classical
    disjunction. This does not manufacture a positive instance of the split. -/
theorem no_decisive_rejection_of_split (p : Prop) : ¬ (¬ p ∧ ¬ ¬ p) :=
  fun pair => pair.2 pair.1

#print axioms language_transport
#print axioms equivalent_contents_preserve_prohibition
#print axioms no_decisive_denial_of_prohibition
#print axioms no_decisive_rejection_of_split

#print axioms sound
#print axioms no_joint_in_context
#print axioms no_joint
#print axioms apply_decisive_rejection
#print axioms rejection_equivalence
#print axioms premise_independent
#print axioms every_delivered_ground
#print axioms identity_presentation_recovers_no_joint
#print axioms discharge_negative_hypothesis

end WaslFasl.PriorMinusTwo.Core

namespace WaslFasl.PriorLogic

-- A comparison preserves the very claim and the very rejection.
theorem rejection_incompatible {P Q : Prop} (translate : P → Q)
    (p : P) (reject : Q → False) : False :=
  PriorMinusTwo.Core.apply_decisive_rejection (translate p) reject

theorem rule_transport {I J : Type u} (decode : J → I)
    (premises conclusion : I → Prop) (otherPremises otherConclusion : J → Prop)
    (input : ∀ j, otherPremises j → premises (decode j))
    (output : ∀ j, conclusion (decode j) → otherConclusion j)
    (sound : ∀ i, premises i → conclusion i) :
    ∀ j, otherPremises j → otherConclusion j :=
  fun j p => output j (sound (decode j) (input j p))

theorem decisive_sound_rule_no_witness {I : Type u} {premises conclusion : I → Prop}
    (sound : ∀ i, premises i → conclusion i) :
    ¬ ∃ i, premises i ∧ ¬ conclusion i := by
  intro h
  obtain ⟨i, p, n⟩ := h
  exact n (sound i p)

theorem no_witness_yields_double_negation {I : Type u} {premises conclusion : I → Prop}
    (h : ¬ ∃ i, premises i ∧ ¬ conclusion i) :
    ∀ i, premises i → ¬ ¬ conclusion i :=
  fun i p n => h ⟨i, p, n⟩

theorem no_witness_yields_sound_for_stable {I : Type u}
    {premises conclusion : I → Prop}
    (stable : ∀ i, ¬ ¬ conclusion i → conclusion i)
    (h : ¬ ∃ i, premises i ∧ ¬ conclusion i) :
    ∀ i, premises i → conclusion i :=
  fun i p => stable i (no_witness_yields_double_negation h i p)

theorem local_dne_iff_reverse_contrapositive (Q : Prop) :
    (¬ ¬ Q → Q) ↔ (∀ P : Prop, (¬ Q → ¬ P) → P → Q) :=
  ⟨fun s _P h p => s (fun n => h n p),
   fun h => h (¬ ¬ Q) (fun n d => d n)⟩

theorem em_iff_dne :
    (∀ P : Prop, P ∨ ¬ P) ↔ (∀ P : Prop, ¬ ¬ P → P) := by
  constructor
  · intro em p d
    cases em p with
    | inl h => exact h
    | inr n => exact False.elim (d n)
  · intro dne p
    apply dne
    intro r
    exact r (Or.inr (fun h => r (Or.inl h)))

theorem double_negated_split (P : Prop) : ¬ ¬ (P ∨ ¬ P) :=
  fun reject => reject (Or.inr (fun p => reject (Or.inl p)))

-- A two-world persistent semantics: the root has double-negated evidence
-- of the atom without evidence of the atom or its internal negation.
inductive World where
  | root | top
  deriving DecidableEq

def Access : World → World → Prop
  | .root, _ => True
  | .top, .top => True
  | .top, .root => False

theorem access_refl (w : World) : Access w w := by cases w <;> exact True.intro

theorem access_trans {a b c : World} (ab : Access a b) (bc : Access b c) :
    Access a c := by
  cases a <;> cases b <;> cases c <;> first | exact True.intro | exact ab | exact bc

def Atom (w : World) : Prop := w = .top
def KNeg (p : World → Prop) (w : World) : Prop :=
  ∀ v, Access w v → p v → False

theorem atom_persistent {a b : World} (h : Access a b) (p : Atom a) : Atom b := by
  cases a with
  | root => cases p
  | top =>
    cases b with
    | root => exact False.elim h
    | top => rfl

theorem kneg_persistent {p : World → Prop} {a b : World}
    (h : Access a b) (n : KNeg p a) : KNeg p b :=
  fun v hv pv => n v (access_trans h hv) pv

theorem kripke_no_joint (p : World → Prop) (w : World) :
    ¬ (p w ∧ KNeg p w) := fun h => h.2 w (access_refl w) h.1

theorem atom_root_absent : ¬ Atom .root := by intro h; cases h
theorem atom_root_neg_absent : ¬ KNeg Atom .root :=
  fun h => h .top True.intro rfl

theorem root_double_negated : KNeg (KNeg Atom) .root := by
  intro w _ n
  cases w with
  | root => exact n .top True.intro rfl
  | top => exact n .top True.intro rfl

theorem root_split_fails : ¬ (Atom .root ∨ KNeg Atom .root) :=
  fun h => h.elim atom_root_absent atom_root_neg_absent

theorem root_dne_fails :
    ¬ (KNeg (KNeg Atom) .root → Atom .root) :=
  fun h => atom_root_absent (h root_double_negated)

-- Belnap-Dunn truth/falsity supports; the two coordinates need not be complements.
structure Support where
  positive : Bool
  negative : Bool

def neg (s : Support) : Support := ⟨s.negative, s.positive⟩
def disj (a b : Support) : Support :=
  ⟨a.positive || b.positive, a.negative && b.negative⟩
def conj (a b : Support) : Support :=
  ⟨a.positive && b.positive, a.negative || b.negative⟩
def Designated (s : Support) : Prop := s.positive = true
def Both : Support := ⟨true,true⟩
def Neither : Support := ⟨false,false⟩
def FalseOnly : Support := ⟨false,true⟩

theorem both_designated : Designated Both ∧ Designated (neg Both) :=
  ⟨rfl,rfl⟩

theorem falseonly_not_designated : ¬ Designated FalseOnly := by
  intro h; cases h

theorem explosion_fails :
    ¬ (∀ p q : Support, Designated p → Designated (neg p) → Designated q) :=
  fun h => falseonly_not_designated (h Both FalseOnly rfl rfl)

theorem fde_split_fails : ¬ Designated (disj Neither (neg Neither)) := by
  intro h; cases h

theorem object_neg_not_decisive :
    ¬ (∀ p : Support, Designated (neg p) → ¬ Designated p) :=
  fun h => h Both rfl rfl

theorem support_neg_involutive (p : Support) : neg (neg p) = p := by cases p; rfl

theorem classical_complement_exclusive (p : Bool) :
    ¬ (p = true ∧ (!p) = true) := by cases p <;> decide

theorem classical_complement_exhaustive (p : Bool) :
    p = true ∨ (!p) = true := by cases p <;> decide

theorem classical_dne (p : Bool) : (!(!p)) = p := by cases p <;> rfl

-- Categorical syllogisms. The eight cells exhaust membership in three terms.
inductive Term where
  | s | m | p
  deriving DecidableEq
inductive Form where
  | A | E | I | O
  deriving DecidableEq
inductive Figure where
  | first | second | third | fourth
  deriving DecidableEq

abbrev Cell := Bool × Bool × Bool

def cells : List Cell :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem cells_complete (c : Cell) : c ∈ cells := by
  obtain ⟨a,b,d⟩ := c
  cases a <;> cases b <;> cases d
  · exact List.mem_cons_self
  · exact List.Mem.tail _ (List.mem_cons_self)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))

def termValue (t : Term) (c : Cell) : Bool :=
  match t with
  | .s => c.1
  | .m => c.2.1
  | .p => c.2.2

structure Condition where
  universal : Bool
  pattern : Cell → Bool

def categorical (f : Form) (a b : Term) : Condition :=
  match f with
  | .A => ⟨true, fun c => termValue a c && !(termValue b c)⟩
  | .E => ⟨true, fun c => termValue a c && termValue b c⟩
  | .I => ⟨false, fun c => termValue a c && termValue b c⟩
  | .O => ⟨false, fun c => termValue a c && !(termValue b c)⟩

def flip (s : Condition) : Condition := ⟨!s.universal,s.pattern⟩

def Sat (present : Cell → Prop) (s : Condition) : Prop :=
  match s.universal with
  | true => ∀ c, present c → s.pattern c = false
  | false => ∃ c, present c ∧ s.pattern c = true

def AllSat (present : Cell → Prop) (gs : List Condition) : Prop :=
  ∀ s, s ∈ gs → Sat present s

theorem band (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem bor (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

def allTest {X : Type u} (xs : List X) (f : X → Bool) : Bool :=
  match xs with
  | [] => true
  | x :: rest => f x && allTest rest f

def anyTest {X : Type u} (xs : List X) (f : X → Bool) : Bool :=
  match xs with
  | [] => false
  | x :: rest => f x || anyTest rest f

theorem allTest_iff {X : Type u} (xs : List X) (f : X → Bool) :
    allTest xs f = true ↔ ∀ x, x ∈ xs → f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ m
      cases m
    · intro _
      rfl
  | cons x xs ih =>
    constructor
    · intro h y m
      have parts := (band (f x) (allTest xs f)).mp h
      cases m with
      | head => exact parts.1
      | tail _ t => exact ih.mp parts.2 y t
    · intro h
      exact (band _ _).mpr ⟨h x List.mem_cons_self,
        ih.mpr (fun y m => h y (List.Mem.tail _ m))⟩

theorem anyTest_iff {X : Type u} (xs : List X) (f : X → Bool) :
    anyTest xs f = true ↔ ∃ x, x ∈ xs ∧ f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; obtain ⟨_,m,_⟩ := h; cases m
  | cons x xs ih =>
    constructor
    · intro h
      cases (bor (f x) (anyTest xs f)).mp h with
      | inl hx => exact ⟨x,List.mem_cons_self,hx⟩
      | inr ht =>
        obtain ⟨y,m,hy⟩ := ih.mp ht
        exact ⟨y,List.Mem.tail _ m,hy⟩
    · intro h
      obtain ⟨y,m,hy⟩ := h
      apply (bor _ _).mpr
      cases m with
      | head => exact Or.inl hy
      | tail _ t => exact Or.inr (ih.mpr ⟨y,t,hy⟩)

def allowed (gs : List Condition) (c : Cell) : Bool :=
  allTest gs (fun s => !s.universal || !s.pattern c)

def consistent (gs : List Condition) : Bool :=
  allTest gs (fun s => s.universal ||
    anyTest cells (fun c => allowed gs c && s.pattern c))

theorem present_allowed {gs : List Condition} {present : Cell → Prop}
    (h : AllSat present gs) {c : Cell} (pc : present c) :
    allowed gs c = true := by
  apply (allTest_iff _ _).mpr
  intro s ms
  cases hu : s.universal with
  | false => rfl
  | true =>
    have hs := h s ms
    unfold Sat at hs
    rw [hu] at hs
    rw [hs c pc]
    rfl

theorem consistent_of_model {gs : List Condition} {present : Cell → Prop}
    (h : AllSat present gs) : consistent gs = true := by
  apply (allTest_iff _ _).mpr
  intro s ms
  cases hu : s.universal with
  | true => rfl
  | false =>
    have hs := h s ms
    unfold Sat at hs
    rw [hu] at hs
    obtain ⟨c,pc,pat⟩ := hs
    have existsCell : anyTest cells (fun c => allowed gs c && s.pattern c) = true :=
      (anyTest_iff _ _).mpr ⟨c,cells_complete c,(band _ _).mpr ⟨present_allowed h pc,pat⟩⟩
    rw [existsCell]
    rfl

theorem allowed_model {gs : List Condition} (h : consistent gs = true) :
    AllSat (fun c => allowed gs c = true) gs := by
  intro s ms
  unfold Sat
  cases hu : s.universal with
  | true =>
    intro c hc
    have hs := (allTest_iff _ _).mp hc s ms
    rw [hu] at hs
    cases hp : s.pattern c with
    | false => rfl
    | true =>
      rw [hp] at hs
      cases hs
  | false =>
    have hs := (allTest_iff _ _).mp h s ms
    rw [hu] at hs
    have he : anyTest cells (fun c => allowed gs c && s.pattern c) = true := hs
    obtain ⟨c,_,pat⟩ := (anyTest_iff _ _).mp he
    exact ⟨c,(band _ _).mp pat⟩

theorem consistent_iff_model (gs : List Condition) :
    consistent gs = true ↔ ∃ profile : Cell → Bool,
      AllSat (fun c => profile c = true) gs :=
  ⟨fun h => ⟨allowed gs,allowed_model h⟩,
   fun h => by obtain ⟨_,m⟩ := h; exact consistent_of_model m⟩

theorem opposite_sat {present : Cell → Prop} (s : Condition)
    (p : Sat present s) (n : Sat present (flip s)) : False := by
  cases s with
  | mk u pattern =>
    cases u with
    | false =>
      change (∃ c, present c ∧ pattern c = true) at p
      change (∀ c, present c → pattern c = false) at n
      obtain ⟨c,hc,hp⟩ := p
      have hn := n c hc
      rw [hp] at hn
      cases hn
    | true =>
      change (∀ c, present c → pattern c = false) at p
      change (∃ c, present c ∧ pattern c = true) at n
      obtain ⟨c,hc,hn⟩ := n
      have hp := p c hc
      rw [hn] at hp
      cases hp

-- Use the Bool recursor directly; this does not rewrite propositions by extensionality.
theorem bool_elim_eq (b : Bool) (P : Prop)
    (onFalse : b = false → P) (onTrue : b = true → P) : P :=
  Bool.rec (motive := fun v => (v = false → P) → (v = true → P) → P)
    (fun f _ => f rfl) (fun _ t => t rfl) b onFalse onTrue

theorem occupied_pattern_split (profile pattern : Cell → Bool) :
    (∃ c, profile c = true ∧ pattern c = true) ∨
    (∀ c, profile c = true → pattern c = false) :=
  bool_elim_eq (anyTest cells (fun c => profile c && pattern c)) _
    (fun h => Or.inr (fun c pc =>
      bool_elim_eq (pattern c) _ (fun hp => hp) (fun hp =>
        let htrue := (anyTest_iff cells (fun k => profile k && pattern k)).mpr
          ⟨c,cells_complete c,(band _ _).mpr ⟨pc,hp⟩⟩
        False.elim (Bool.noConfusion (h.symm.trans htrue)))))
    (fun h => by
      obtain ⟨c,_,hc⟩ := (anyTest_iff _ _).mp h
      exact Or.inl ⟨c,(band _ _).mp hc⟩)

theorem sat_split (profile : Cell → Bool) (s : Condition) :
    Sat (fun c => profile c = true) s ∨ Sat (fun c => profile c = true) (flip s) :=
  match s with
  | ⟨false, pattern⟩ => occupied_pattern_split profile pattern
  | ⟨true, pattern⟩ => (occupied_pattern_split profile pattern).elim Or.inr Or.inl

def Valid (extra : List Condition) (a b c : Condition) : Prop :=
  ∀ profile : Cell → Bool, AllSat (fun k => profile k = true) extra →
    Sat (fun k => profile k = true) a → Sat (fun k => profile k = true) b →
    Sat (fun k => profile k = true) c

def validTest (extra : List Condition) (a b c : Condition) : Bool :=
  !(consistent (a :: b :: flip c :: extra))

theorem validTest_iff (extra : List Condition) (a b c : Condition) :
    validTest extra a b c = true ↔ Valid extra a b c := by
  constructor
  · intro tested profile he ha hb
    cases sat_split profile c with
    | inl hc => exact hc
    | inr hn =>
      have hall : AllSat (fun k => profile k = true) (a :: b :: flip c :: extra) := by
        intro s hs
        cases hs with
        | head => exact ha
        | tail _ t =>
          cases t with
          | head => exact hb
          | tail _ t =>
            cases t with
            | head => exact hn
            | tail _ t => exact he s t
      have bad := consistent_of_model hall
      unfold validTest at tested
      rw [bad] at tested
      cases tested
  · intro valid
    unfold validTest
    cases bad : consistent (a :: b :: flip c :: extra) with
    | false => rfl
    | true =>
      have hm := allowed_model bad
      have ha := hm a List.mem_cons_self
      have hb := hm b (List.Mem.tail _ List.mem_cons_self)
      have hn := hm (flip c) (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))
      have he : AllSat (fun k => allowed (a :: b :: flip c :: extra) k = true) extra :=
        fun s hs => hm s (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hs)))
      exact False.elim (opposite_sat c (valid _ he ha hb) hn)

def major (fig : Figure) (f : Form) : Condition :=
  match fig with
  | .first | .third => categorical f .m .p
  | .second | .fourth => categorical f .p .m

def minor (fig : Figure) (f : Form) : Condition :=
  match fig with
  | .first | .second => categorical f .s .m
  | .third | .fourth => categorical f .m .s

def inhabitedTerm (t : Term) : Condition := ⟨false,termValue t⟩
def nonemptyTerms : List Condition := [inhabitedTerm .s,inhabitedTerm .m,inhabitedTerm .p]

def moodTest (extra : List Condition) (fig : Figure) (a b c : Form) : Bool :=
  validTest extra (major fig a) (minor fig b) (categorical c .s .p)

theorem moodTest_iff (extra : List Condition) (fig : Figure) (a b c : Form) :
    moodTest extra fig a b c = true ↔
      Valid extra (major fig a) (minor fig b) (categorical c .s .p) :=
  validTest_iff _ _ _ _

def forms : List Form := [.A,.E,.I,.O]
def moods : List (Form × Form × Form) :=
  forms.flatMap fun a => forms.flatMap fun b => forms.map fun c => (a,b,c)

def selectList {X : Type u} (xs : List X) (f : X → Bool) : List X :=
  match xs with
  | [] => []
  | x :: rest => match f x with
    | true => x :: selectList rest f
    | false => selectList rest f

def goodMoods (extra : List Condition) (fig : Figure) : List (Form × Form × Form) :=
  selectList moods (fun m => moodTest extra fig m.1 m.2.1 m.2.2)

-- Eight complete finite computations (64 moods in each figure).
theorem first_plain : goodMoods [] .first =
    [(.A,.A,.A),(.A,.I,.I),(.E,.A,.E),(.E,.I,.O)] := by decide

theorem second_plain : goodMoods [] .second =
    [(.A,.E,.E),(.A,.O,.O),(.E,.A,.E),(.E,.I,.O)] := by decide

theorem third_plain : goodMoods [] .third =
    [(.A,.I,.I),(.E,.I,.O),(.I,.A,.I),(.O,.A,.O)] := by decide

theorem fourth_plain : goodMoods [] .fourth =
    [(.A,.E,.E),(.E,.I,.O),(.I,.A,.I)] := by decide

theorem first_inhabited : goodMoods nonemptyTerms .first =
    [(.A,.A,.A),(.A,.A,.I),(.A,.I,.I),(.E,.A,.E),(.E,.A,.O),(.E,.I,.O)] := by decide

theorem second_inhabited : goodMoods nonemptyTerms .second =
    [(.A,.E,.E),(.A,.E,.O),(.A,.O,.O),(.E,.A,.E),(.E,.A,.O),(.E,.I,.O)] := by decide

theorem third_inhabited : goodMoods nonemptyTerms .third =
    [(.A,.A,.I),(.A,.I,.I),(.E,.A,.O),(.E,.I,.O),(.I,.A,.I),(.O,.A,.O)] := by decide

theorem fourth_inhabited : goodMoods nonemptyTerms .fourth =
    [(.A,.A,.I),(.A,.E,.E),(.A,.E,.O),(.E,.A,.O),(.E,.I,.O),(.I,.A,.I)] := by decide

-- All triples of A/E/I/O occur in the finite enumeration.
theorem moods_complete (a b c : Form) : (a,b,c) ∈ moods := by
  cases a <;> cases b <;> cases c
  · exact List.mem_cons_self
  · exact List.Mem.tail _ (List.mem_cons_self)
  · exact List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.mem_cons_self)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem filtered_member_iff {X : Type u} (xs : List X) (f : X → Bool) (x : X) :
    x ∈ selectList xs f ↔ x ∈ xs ∧ f x = true := by
  induction xs with
  | nil =>
    constructor
    · intro h
      cases h
    · intro h
      exact nomatch h.1
  | cons y ys ih =>
    unfold selectList
    cases h : f y with
    | true =>
      constructor
      · intro m
        cases m with
        | head => exact ⟨List.mem_cons_self,h⟩
        | tail _ t =>
          have hp := ih.mp t
          exact ⟨List.Mem.tail _ hp.1,hp.2⟩
      · intro m
        obtain ⟨hm,hx⟩ := m
        cases hm with
        | head => exact List.mem_cons_self
        | tail _ t => exact List.Mem.tail _ (ih.mpr ⟨t,hx⟩)
    | false =>
      constructor
      · intro m
        have hm := ih.mp m
        exact ⟨List.Mem.tail _ hm.1,hm.2⟩
      · intro m
        obtain ⟨hm,hx⟩ := m
        cases hm with
        | head =>
          rw [h] at hx
          cases hx
        | tail _ t => exact ih.mpr ⟨t,hx⟩

theorem complete_mood_table (extra : List Condition) (fig : Figure) (a b c : Form) :
    (a,b,c) ∈ goodMoods extra fig ↔
      Valid extra (major fig a) (minor fig b) (categorical c .s .p) := by
  constructor
  · intro h
    exact (moodTest_iff _ _ _ _ _).mp
      ((filtered_member_iff moods (fun m => moodTest extra fig m.1 m.2.1 m.2.2) (a,b,c)).mp h).2
  · intro h
    exact (filtered_member_iff moods (fun m => moodTest extra fig m.1 m.2.1 m.2.2) (a,b,c)).mpr
      ⟨moods_complete a b c,(moodTest_iff _ _ _ _ _).mpr h⟩

-- Every interpreted domain with a faithful occupancy profile transfers its
-- actual categorical assertions in both directions.
def SatOn {X : Type u} (interpret : X → Cell) (s : Condition) : Prop :=
  match s.universal with
  | true => ∀ x, s.pattern (interpret x) = false
  | false => ∃ x, s.pattern (interpret x) = true

theorem occupancy_transfer {X : Type u} (interpret : X → Cell) (profile : Cell → Bool)
    (faithful : ∀ c, profile c = true ↔ ∃ x, interpret x = c)
    (s : Condition) : Sat (fun c => profile c = true) s ↔ SatOn interpret s := by
  unfold Sat SatOn
  cases hu : s.universal with
  | true =>
    constructor
    · intro h x
      exact h (interpret x) ((faithful _).mpr ⟨x,rfl⟩)
    · intro h c pc
      obtain ⟨x,eq⟩ := (faithful c).mp pc
      exact eq ▸ h x
  | false =>
    constructor
    · intro h
      obtain ⟨c,pc,hc⟩ := h
      obtain ⟨x,eq⟩ := (faithful c).mp pc
      exact ⟨x,eq.symm ▸ hc⟩
    · intro h
      obtain ⟨x,hx⟩ := h
      exact ⟨interpret x,(faithful _).mpr ⟨x,rfl⟩,hx⟩

theorem valid_on_interpreted_domain {X : Type u} (interpret : X → Cell)
    (profile : Cell → Bool) (faithful : ∀ c, profile c = true ↔ ∃ x, interpret x = c)
    {extra : List Condition} {a b c : Condition}
    (valid : Valid extra a b c)
    (ex : ∀ s, s ∈ extra → SatOn interpret s)
    (ha : SatOn interpret a) (hb : SatOn interpret b) : SatOn interpret c :=
  (occupancy_transfer interpret profile faithful c).mp
    (valid profile (fun s m => (occupancy_transfer interpret profile faithful s).mpr (ex s m))
      ((occupancy_transfer interpret profile faithful a).mpr ha)
      ((occupancy_transfer interpret profile faithful b).mpr hb))

-- The canonical profile is itself realized by its occupied cells.
theorem profile_realized (profile : Cell → Bool) (c : Cell) :
    profile c = true ↔ ∃ x : {k : Cell // profile k = true}, x.val = c := by
  constructor
  · intro h
    exact ⟨⟨c,h⟩,rfl⟩
  · intro h
    obtain ⟨⟨k,hk⟩,eq⟩ := h
    exact eq ▸ hk

theorem invalid_mood_witness (extra : List Condition) (fig : Figure) (a b c : Form)
    (h : moodTest extra fig a b c = false) :
    ∃ profile : Cell → Bool,
      AllSat (fun k => profile k = true) extra ∧
      Sat (fun k => profile k = true) (major fig a) ∧
      Sat (fun k => profile k = true) (minor fig b) ∧
      Sat (fun k => profile k = true) (flip (categorical c .s .p)) := by
  unfold moodTest validTest at h
  let gs := major fig a :: minor fig b :: flip (categorical c .s .p) :: extra
  have consistentTrue : consistent gs = true := by
    change (!(consistent gs)) = false at h
    cases eq : consistent gs with
    | true => rfl
    | false => rw [eq] at h; cases h
  have hm := allowed_model consistentTrue
  exact ⟨allowed gs,
    fun s hs => hm s (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hs))),
    hm _ List.mem_cons_self, hm _ (List.Mem.tail _ List.mem_cons_self),
    hm _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))⟩

#print axioms rejection_incompatible
#print axioms rule_transport
#print axioms decisive_sound_rule_no_witness
#print axioms no_witness_yields_double_negation
#print axioms no_witness_yields_sound_for_stable
#print axioms local_dne_iff_reverse_contrapositive
#print axioms em_iff_dne
#print axioms double_negated_split
#print axioms Access
#print axioms access_refl
#print axioms access_trans
#print axioms Atom
#print axioms KNeg
#print axioms atom_persistent
#print axioms kneg_persistent
#print axioms kripke_no_joint
#print axioms atom_root_absent
#print axioms atom_root_neg_absent
#print axioms root_double_negated
#print axioms root_split_fails
#print axioms root_dne_fails
#print axioms neg
#print axioms disj
#print axioms conj
#print axioms Designated
#print axioms Both
#print axioms Neither
#print axioms FalseOnly
#print axioms both_designated
#print axioms falseonly_not_designated
#print axioms explosion_fails
#print axioms fde_split_fails
#print axioms object_neg_not_decisive
#print axioms support_neg_involutive
#print axioms classical_complement_exclusive
#print axioms classical_complement_exhaustive
#print axioms classical_dne
#print axioms cells
#print axioms cells_complete
#print axioms termValue
#print axioms categorical
#print axioms flip
#print axioms Sat
#print axioms AllSat
#print axioms band
#print axioms bor
#print axioms allTest
#print axioms anyTest
#print axioms allTest_iff
#print axioms anyTest_iff
#print axioms allowed
#print axioms consistent
#print axioms present_allowed
#print axioms consistent_of_model
#print axioms allowed_model
#print axioms consistent_iff_model
#print axioms opposite_sat
#print axioms bool_elim_eq
#print axioms occupied_pattern_split
#print axioms sat_split
#print axioms Valid
#print axioms validTest
#print axioms validTest_iff
#print axioms major
#print axioms minor
#print axioms inhabitedTerm
#print axioms nonemptyTerms
#print axioms moodTest
#print axioms moodTest_iff
#print axioms forms
#print axioms moods
#print axioms selectList
#print axioms goodMoods
#print axioms first_plain
#print axioms second_plain
#print axioms third_plain
#print axioms fourth_plain
#print axioms first_inhabited
#print axioms second_inhabited
#print axioms third_inhabited
#print axioms fourth_inhabited
#print axioms moods_complete
#print axioms filtered_member_iff
#print axioms complete_mood_table
#print axioms SatOn
#print axioms occupancy_transfer
#print axioms valid_on_interpreted_domain
#print axioms profile_realized
#print axioms invalid_mood_witness

end WaslFasl.PriorLogic

namespace WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes

/-- The LK fragment used in the closing note. The right side is a list. -/
inductive Sequent (neg : F → F) (disj : F → F → F) : List F → List F → Prop where
  | identity (p) : Sequent neg disj [p] [p]
  | negRight : Sequent neg disj (p :: g) d → Sequent neg disj g (neg p :: d)
  | exchange : Sequent neg disj g (p :: q :: d) → Sequent neg disj g (q :: p :: d)
  | orRight : Sequent neg disj g (p :: q :: d) → Sequent neg disj g (disj p q :: d)
  | negLeft : Sequent neg disj g (p :: d) → Sequent neg disj (neg p :: g) d
  | cut : Sequent neg disj g (p :: d) → Sequent neg disj (p :: h) e →
      Sequent neg disj (g ++ h) (d ++ e)

theorem lk_split (neg : F → F) (disj : F → F → F) (p : F) :
    Sequent neg disj [] [disj p (neg p)] :=
  .orRight (.exchange (.negRight (.identity p)))

/-- Reconstruct the implication by two ordinary cuts, keeping the surviving
    occurrence of the consequent on the right of the final cut. -/
theorem lk_converse {neg : F → F} {disj : F → F → F} {a b : F}
    (contraposed : Sequent neg disj [neg b] [neg a]) : Sequent neg disj [a] [b] := by
  have clash : Sequent neg disj [neg b, a] [] :=
    Sequent.cut contraposed (.negLeft (.identity a))
  exact Sequent.cut (.negRight (.identity b)) clash

theorem lk_step_eight (neg : F → F) (disj : F → F → F) (p : F) :
    Sequent neg disj [neg (neg p)] [p] := by
  have contraposed : Sequent neg disj [neg p] [neg (neg (neg p))] :=
    .negRight (.negLeft (.identity (neg p)))
  exact lk_converse contraposed

/-- An actual denial of recovery at the resource contradicts step 7. -/
theorem step_seven_refutes_denial_of_recovery {p : Prop} (seventh : ¬ ¬ p)
    (denial : ¬ (¬ ¬ p → p)) : False :=
  seventh (fun positive => denial (fun _ => positive))

private theorem onCons {F : Type} {test : F → Prop} {l : List F} {a : F}
    (head : test a) (tail : ∀ x ∈ l, test x) : ∀ x ∈ a :: l, test x := by
  intro x member
  cases member with
  | head => exact head
  | tail _ rest => exact tail x rest

private theorem onNil {test : Prop → Prop} : ∀ x ∈ ([] : List Prop), test x :=
  fun _ impossible => nomatch impossible

private theorem deniedSingleton {p : Prop} (denied : ¬ p) : ∀ q ∈ [p], ¬ q :=
  onCons denied onNil

private theorem holdsAppend {g h : List Prop}
    (left : ∀ a ∈ g, a) (right : ∀ a ∈ h, a) : ∀ a ∈ g ++ h, a := by
  induction g with
  | nil => exact right
  | cons a rest ih =>
    exact onCons (left a (.head _)) (ih (fun b member => left b (.tail _ member)))

/-- All the propositional moves exclude a simultaneous counterassignment.
    This interpretation itself needs no elimination of double negation. -/
theorem sequent_excludes_counterassignment {g d : List Prop} (tree : Sequent Not Or g d) :
    (∀ p ∈ g, p) → (∀ p ∈ d, ¬ p) → False := by
  induction tree with
  | identity p =>
    intro given denied
    exact denied p (.head _) (given p (.head _))
  | negRight _ ih =>
    intro given denied
    exact denied _ (.head _) (fun hp =>
      ih (onCons hp given) (fun x hx => denied x (.tail _ hx)))
  | exchange _ ih =>
    intro given denied
    exact ih given (onCons (denied _ (.tail _ (.head _)))
      (onCons (denied _ (.head _)) (fun x hx => denied x (.tail _ (.tail _ hx)))))
  | orRight _ ih =>
    intro given denied
    have neither := denied _ (.head _)
    exact ih given (onCons (fun hp => neither (.inl hp))
      (onCons (fun hq => neither (.inr hq)) (fun x hx => denied x (.tail _ hx))))
  | negLeft _ ih =>
    intro given denied
    exact ih (fun x hx => given x (.tail _ hx)) (onCons (given _ (.head _)) denied)
  | cut _ _ left right =>
    intro given denied
    have denyCut := fun positive => right
      (onCons positive (fun x hx => given x (List.mem_append_right _ hx)))
      (fun x hx => denied x (List.mem_append_right _ hx))
    exact left (fun x hx => given x (List.mem_append_left _ hx))
      (onCons denyCut (fun x hx => denied x (List.mem_append_left _ hx)))

universe r

/-- Predicate rules used in Q1–Q3. The antecedents of forallRight are fixed
    outside the binder; existsRight takes an actual resource as witness.
    A derivation is distinct from a proof of its conclusion in Lean's Prop. -/
inductive PredicateSequent : List Prop → List Prop → Prop where
  | propositional : Sequent Not Or g d → PredicateSequent g d
  | assumption : p ∈ g → PredicateSequent g [p]
  | andRight : PredicateSequent g [p] → PredicateSequent g [q] → PredicateSequent g [p ∧ q]
  | existsRight {I : Type r} {body : I → Prop} (witness : I) :
      PredicateSequent g [body witness] → PredicateSequent g [∃ x, body x]
  | negLeft : PredicateSequent g [p] → PredicateSequent (g ++ [¬ p]) []
  | negRight : PredicateSequent (p :: g) [] → PredicateSequent g [¬ p]
  | cut : PredicateSequent g [p] → PredicateSequent [p] [q] → PredicateSequent g [q]
  | impRight : PredicateSequent (p :: g) [q] → PredicateSequent g [p → q]
  | forallRight {I : Type r} {body : I → Prop} :
      (∀ x, PredicateSequent g [body x]) → PredicateSequent g [∀ x, body x]
  | andLeft : PredicateSequent (p :: q :: g) d → PredicateSequent ((p ∧ q) :: g) d
  | existsLeft {I : Type r} {body : I → Prop} :
      (∀ x, PredicateSequent (body x :: g) d) → PredicateSequent ((∃ x, body x) :: g) d
  | forallLeft {I : Type r} {body : I → Prop} (x : I) :
      PredicateSequent (g ++ [body x]) d → PredicateSequent (g ++ [∀ y, body y]) d
  | impLeft : PredicateSequent g [p] → PredicateSequent (h ++ [q]) d →
      PredicateSequent ((g ++ h) ++ [p → q]) d
  | iffRight : PredicateSequent (p :: g) [q] → PredicateSequent (q :: g) [p] →
      PredicateSequent g [p ↔ q]

theorem lk_necessity_from_no_failure {I : Type r} (d p : I → Prop) :
    PredicateSequent.{r} [¬ ∃ x, d x ∧ ¬ p x] [∀ x, d x → p x] := by
  apply PredicateSequent.forallRight
  intro x
  apply PredicateSequent.impRight
  have witness : PredicateSequent.{r} [¬ p x, d x] [∃ y, d y ∧ ¬ p y] :=
    .existsRight x (.andRight (.assumption (.tail _ (.head _))) (.assumption (.head _)))
  have seventh : PredicateSequent.{r} [d x, ¬ ∃ y, d y ∧ ¬ p y] [¬ ¬ p x] :=
    .negRight (.negLeft witness)
  exact .cut seventh (.propositional (lk_step_eight Not Or (p x)))

theorem lk_q2 {I : Type r} (d p : I → Prop) :
    PredicateSequent.{r} [] [(¬ ∃ x, d x ∧ ¬ p x) → ∀ x, d x → p x] :=
  .impRight (lk_necessity_from_no_failure d p)

/-- Q1 instantiates the universal at the counterexample supplied on the left. -/
theorem lk_no_failure_from_necessity {I : Type r} (d p : I → Prop) :
    PredicateSequent.{r} [∀ x, d x → p x] [¬ ∃ x, d x ∧ ¬ p x] := by
  apply PredicateSequent.negRight
  apply PredicateSequent.existsLeft
  intro x
  apply PredicateSequent.andLeft
  apply PredicateSequent.forallLeft (g := [d x, ¬ p x]) x
  apply PredicateSequent.impLeft (g := [d x]) (h := [¬ p x])
  · exact .assumption (.head _)
  · exact .propositional (.negLeft (.identity (p x)))

/-- Both directions are object derivations and the final sequent has no antecedent. -/
theorem lk_q3 {I : Type r} (d p : I → Prop) :
    PredicateSequent.{r} [] [(∀ x, d x → p x) ↔ ¬ ∃ x, d x ∧ ¬ p x] :=
  .iffRight (lk_no_failure_from_necessity d p) (lk_necessity_from_no_failure d p)

theorem lk_q2_refutes_step_two {I : Type r} (d p : I → Prop) :
    PredicateSequent.{r} [¬ ∃ x, d x ∧ ¬ p x, ¬ (∀ x, d x → p x)] [] :=
  .negLeft (lk_necessity_from_no_failure d p)

/-- A separate derivation with only the denial of the universal still open.
    The earlier no-failure assumption is discharged before recovering the
    existential conclusion. Nothing here supplies a choice function. -/
theorem lk_counterexample_from_denied_universal {I : Type r} (d p : I → Prop) :
    PredicateSequent.{r} [] [(¬ (∀ x, d x → p x)) → ∃ x, d x ∧ ¬ p x] := by
  have doubleNegation : PredicateSequent.{r}
      [¬ (∀ x, d x → p x)] [¬ ¬ (∃ x, d x ∧ ¬ p x)] :=
    .negRight (lk_q2_refutes_step_two d p)
  exact .impRight (.cut doubleNegation (.propositional (lk_step_eight Not Or _)))

/-- Semantic audit in a classical reading. The decision principle occurs
    in this interpreter, not among the premises of the Q2 proof tree. -/
theorem predicate_sequent_classical_sound (split : ∀ p : Prop, p ∨ ¬ p)
    {g d : List Prop} (tree : PredicateSequent.{r} g d) :
    (∀ p ∈ g, p) → (∀ p ∈ d, ¬ p) → False := by
  have recover {p : Prop} (h : (∀ q ∈ [p], ¬ q) → False) : p :=
    WaslFasl.PriorLogic.em_iff_dne.mp split p (fun np => h (deniedSingleton np))
  induction tree with
  | propositional tree => exact sequent_excludes_counterassignment tree
  | assumption member =>
    intro given denied
    exact denied _ (.head _) (given _ member)
  | andRight _ _ left right =>
    intro given denied
    exact denied _ (.head _) ⟨recover (left given), recover (right given)⟩
  | existsRight x _ ih =>
    intro given denied
    exact denied _ (.head _) ⟨x, recover (ih given)⟩
  | negLeft _ ih =>
    intro given _
    exact ih (fun x hx => given x (List.mem_append_left _ hx))
      (deniedSingleton (given _ (List.mem_append_right _ (.head _))))
  | negRight _ ih =>
    intro given denied
    exact denied _ (.head _) (fun hp => ih (onCons hp given) onNil)
  | cut _ _ left right =>
    intro given denied
    exact right (onCons (recover (left given)) onNil) denied
  | impRight _ ih =>
    intro given denied
    exact denied _ (.head _) (fun hp => recover (ih (onCons hp given)))
  | forallRight _ ih =>
    intro given denied
    exact denied _ (.head _) (fun x => recover (ih x given))
  | andLeft _ ih =>
    intro given denied
    have pair := given _ (.head _)
    exact ih (onCons pair.1 (onCons pair.2 (fun x hx => given x (.tail _ hx)))) denied
  | existsLeft _ ih =>
    intro given denied
    obtain ⟨x, witness⟩ := given _ (.head _)
    exact ih x (onCons witness (fun a ha => given a (.tail _ ha))) denied
  | forallLeft x _ ih =>
    intro given denied
    have universal := given _ (List.mem_append_right _ (.head _))
    exact ih (holdsAppend (fun a ha => given a (List.mem_append_left _ ha))
      (onCons (universal x) onNil)) denied
  | impLeft _ _ first second =>
    intro given denied
    have fromLeft := fun a ha => given a (List.mem_append_left _ (List.mem_append_left _ ha))
    have fromRight := fun a ha => given a (List.mem_append_left _ (List.mem_append_right _ ha))
    have follows := given _ (List.mem_append_right _ (.head _))
    exact second (holdsAppend fromRight (onCons (follows (recover (first fromLeft))) onNil)) denied
  | iffRight _ _ forward backward =>
    intro given denied
    exact denied _ (.head _) ⟨fun hp => recover (forward (onCons hp given)),
      fun hq => recover (backward (onCons hq given))⟩

/-- Reading every singleton predicate sequent as a positive implication in
    the ambient logic has exactly the strength of double-negation elimination. -/
theorem singleton_reading_iff_dne :
    (∀ a b : Prop, PredicateSequent.{r} [a] [b] → a → b) ↔
      (∀ b : Prop, ¬ ¬ b → b) := by
  constructor
  · intro read b
    exact read (¬ ¬ b) b (.propositional (lk_step_eight Not Or b))
  · intro dne a b tree given
    apply dne b
    intro denied
    exact predicate_sequent_classical_sound
      (WaslFasl.PriorLogic.em_iff_dne.mpr dne) tree
      (onCons given onNil) (deniedSingleton denied)

#print axioms lk_converse
#print axioms lk_step_eight
#print axioms step_seven_refutes_denial_of_recovery
#print axioms sequent_excludes_counterassignment
#print axioms lk_necessity_from_no_failure
#print axioms lk_q2
#print axioms lk_no_failure_from_necessity
#print axioms lk_q3
#print axioms lk_q2_refutes_step_two
#print axioms lk_counterexample_from_denied_universal
#print axioms predicate_sequent_classical_sound
#print axioms singleton_reading_iff_dne


/-- A direct Boolean semantics for the whole propositional LK fragment.
    No decision function on arbitrary Lean propositions is used. -/
theorem neg_false_to_true (b : Bool) (h : (!b) = false) : b = true := by
  cases b with
  | false => exact False.elim (Bool.noConfusion h)
  | true => rfl

theorem neg_true_to_false (b : Bool) (h : (!b) = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion h)

theorem or_false_components (a b : Bool) (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a with
  | false =>
    cases b with
    | false => exact ⟨rfl,rfl⟩
    | true => exact False.elim (Bool.noConfusion h)
  | true => exact False.elim (Bool.noConfusion h)

private theorem boolOnCons {F : Type u} {test : F → Prop} {l : List F} {a : F}
    (head : test a) (tail : ∀ x ∈ l, test x) : ∀ x ∈ a :: l, test x := by
  intro x member
  cases member with
  | head => exact head
  | tail _ rest => exact tail x rest

theorem boolean_sequent_sound {F : Type u} {neg : F → F} {disj : F → F → F}
    (eval : F → Bool)
    (negEval : ∀ p, eval (neg p) = !(eval p))
    (orEval : ∀ p q, eval (disj p q) = (eval p || eval q))
    {g d : List F} (tree : Sequent neg disj g d) :
    (∀ p ∈ g, eval p = true) → (∀ p ∈ d, eval p = false) → False := by
  induction tree with
  | identity p =>
    intro given denied
    exact Bool.noConfusion ((given p (.head _)).symm.trans (denied p (.head _)))
  | @negRight p g d tree ih =>
    intro given denied
    have np : (!(eval p)) = false := (negEval p).symm.trans (denied (neg p) (.head _))
    exact ih (boolOnCons (test := fun x => eval x = true)
      (neg_false_to_true (eval p) np) given)
      (fun x hx => denied x (.tail _ hx))
  | exchange tree ih =>
    intro given denied
    apply ih given
    intro x hx
    cases hx with
    | head => exact denied _ (.tail _ (.head _))
    | tail _ h =>
      cases h with
      | head => exact denied _ (.head _)
      | tail _ h => exact denied _ (.tail _ (.tail _ h))
  | @orRight g p q d tree ih =>
    intro given denied
    have parts := or_false_components (eval p) (eval q)
      ((orEval p q).symm.trans (denied (disj p q) (.head _)))
    exact ih given (boolOnCons (test := fun x => eval x = false) parts.1
      (boolOnCons (test := fun x => eval x = false) parts.2 (fun x hx => denied x (.tail _ hx))))
  | @negLeft g p d tree ih =>
    intro given denied
    have np : (!(eval p)) = true := (negEval p).symm.trans (given (neg p) (.head _))
    exact ih (fun x hx => given x (.tail _ hx))
      (boolOnCons (test := fun x => eval x = false) (neg_true_to_false (eval p) np) denied)
  | @cut g p d h e left right ihLeft ihRight =>
    intro given denied
    exact WaslFasl.PriorLogic.bool_elim_eq (eval p) False
      (fun hp => ihLeft (fun x hx => given x (List.mem_append_left _ hx))
        (boolOnCons (test := fun x => eval x = false) hp (fun x hx => denied x (List.mem_append_left _ hx))))
      (fun hp => ihRight (boolOnCons (test := fun x => eval x = true) hp (fun x hx => given x (List.mem_append_right _ hx)))
        (fun x hx => denied x (List.mem_append_right _ hx)))

-- Every domain, including an infinite one, is admitted. Only the interpretation
-- of a classical predicate supplies a Boolean truth value for each instance.
theorem q2_in_every_bivalent_interpretation {I : Type u}
    (domain : I → Prop) (value : I → Bool)
    (noFailure : ¬ ∃ x, domain x ∧ value x = false) :
    ∀ x, domain x → value x = true :=
  fun x dx => WaslFasl.PriorLogic.bool_elim_eq (value x) (value x = true)
    (fun f => False.elim (noFailure ⟨x,dx,f⟩)) id

theorem q3_in_every_bivalent_interpretation {I : Type u}
    (domain : I → Prop) (value : I → Bool) :
    (∀ x, domain x → value x = true) ↔ ¬ ∃ x, domain x ∧ value x = false :=
  ⟨fun h bad => by
      obtain ⟨x,dx,f⟩ := bad
      exact Bool.noConfusion ((h x dx).symm.trans f),
    q2_in_every_bivalent_interpretation domain value⟩

-- Faithful interpretation transfers the original Q2 proposition unchanged.
-- No decision of an existential or universal proposition is required.
theorem q2_from_faithful_interpretation {I : Type u}
    (domain predicate : I → Prop) (value : I → Bool)
    (faithful : ∀ x, domain x → (value x = true ↔ predicate x))
    (noFailure : ¬ ∃ x, domain x ∧ ¬ predicate x) :
    ∀ x, domain x → predicate x := by
  have noFalse : ¬ ∃ x, domain x ∧ value x = false := by
    intro bad
    obtain ⟨x,dx,f⟩ := bad
    exact noFailure ⟨x,dx,fun hp =>
      Bool.noConfusion (f.symm.trans ((faithful x dx).mpr hp))⟩
  intro x dx
  exact (faithful x dx).mp (q2_in_every_bivalent_interpretation domain value noFalse x dx)

#print axioms boolean_sequent_sound
#print axioms q2_in_every_bivalent_interpretation
#print axioms q3_in_every_bivalent_interpretation
#print axioms q2_from_faithful_interpretation

end WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes

namespace WaslFasl.PriorLogic.Recovery

open WaslFasl.PriorMinusTwo.Core (Derives)

-- Lift the given proof without using the new hypothesis.
theorem weaken_core {G H : List Prop} {p : Prop} (proof : Derives G p)
    (includes : ∀ q, q ∈ G → q ∈ H) : Derives H p := by
  induction proof generalizing H with
  | given member => exact .given (includes _ member)
  | andLeft _ ih => exact .andLeft (ih includes)
  | andRight _ ih => exact .andRight (ih includes)
  | impElim _ _ major minor => exact .impElim (major includes) (minor includes)
  | impIntro _ ih =>
    apply Derives.impIntro
    apply ih
    intro q mem
    cases mem with
    | head => exact .head _
    | tail _ m => exact .tail _ (includes q m)

-- A genuine positive proof and its contradictory extension retain the same
-- conclusion and context. The certificate does not manufacture the positive proof.
inductive PreservedReductio (G : List Prop) (p : Prop) : Prop where
  | form : Derives G p → Derives ((¬ p) :: G) False → PreservedReductio G p

theorem make_reductio {G : List Prop} {p : Prop} (proof : Derives G p) :
    PreservedReductio G p :=
  .form proof (.impElim (.given List.mem_cons_self)
    (weaken_core proof (fun _ member => List.Mem.tail _ member)))

theorem read_reductio {G : List Prop} {p : Prop} (certificate : PreservedReductio G p) :
    Derives G p := by
  cases certificate with
  | form positive _ => exact positive

theorem reductio_preserves_exact_derivability (G : List Prop) (p : Prop) :
    Derives G p ↔ PreservedReductio G p :=
  ⟨make_reductio,read_reductio⟩

-- This is exactly the full Q2 implication when the actual domain is a singleton.
-- Both directions are explicit; strengthening an arbitrary judgment by mere
-- determination of its subject or scope cannot remove this obligation.
theorem full_q2_iff_recovery :
    (∀ (I : Type u) (d p : I → Prop), (¬ ∃ x, d x ∧ ¬ p x) →
      ∀ x, d x → p x) ↔ (∀ P : Prop, ¬ ¬ P → P) := by
  constructor
  · intro q2 P nn
    exact q2 (ULift.{u} Unit) (fun _ => True) (fun _ => P)
      (fun h => by obtain ⟨_,_,np⟩ := h; exact nn np) ⟨()⟩ True.intro
  · intro recover I d p noFailure x dx
    exact recover (p x) (fun np => noFailure ⟨x,dx,np⟩)

#print axioms weaken_core
#print axioms reductio_preserves_exact_derivability
#print axioms full_q2_iff_recovery

end WaslFasl.PriorLogic.Recovery

-- قبلي −١، الخلف والضرورة

namespace WaslFasl.PriorMinusOne

variable {Resource : Type} (domain predicate : Resource → Prop)

-- ت4* 57661B81 and ت5* 153B44A1. Domain membership keeps the original جهة.
def NecessaryIn : Prop := ∀ r, domain r → predicate r
def DecisiveFailure : Prop := ∃ r, domain r ∧ ¬ predicate r

-- ت4* 57661B81. Membership is given for the resource being instantiated.
theorem necessity_instantiates {r : Resource} (uniform : NecessaryIn domain predicate)
    (member : domain r) : predicate r :=
  uniform r member

theorem contrary_at_member_impossible {r : Resource} (uniform : NecessaryIn domain predicate)
    (member : domain r) (contrary : ¬ predicate r) : False :=
  PriorMinusTwo.Core.apply_decisive_rejection (necessity_instantiates domain predicate uniform member) contrary

def restrictedScope (r : Bool) : Prop := r = true

-- Both predicates agree inside the same nonempty scope but differ outside it.
theorem uniform_necessity_leaves_outside_scope_open :
    ∃ positive negative : Bool → Prop,
      NecessaryIn restrictedScope positive ∧ NecessaryIn restrictedScope negative ∧
        restrictedScope true ∧ ¬ restrictedScope false ∧ positive false ∧ ¬ negative false := by
  refine ⟨fun _ => True, restrictedScope, fun _ _ => True.intro, fun _ member => member,
    rfl, ?_, True.intro, ?_⟩
  · intro outsideIsInside
    exact nomatch outsideIsInside
  · intro negativeHolds
    exact nomatch negativeHolds

-- تعريف صفر ش 5FDD36D8. A local witness gives existential introduction.
theorem witness_exists {r : Resource} (present : predicate r) : ∃ x, predicate x :=
  ⟨r, present⟩

-- ق1 054D1B88 and 7A65BE70. This is negation introduction.
theorem necessity_excludes_failure
    (necessary : NecessaryIn domain predicate) : ¬ DecisiveFailure domain predicate := by
  rintro ⟨r, member, opposite⟩
  exact opposite (necessary r member)

-- ق2 2C47CBBF and 32DA3B3B. These are the positive deductive resources
-- supplied by steps 1 and 3–7 when the proposition at each resource is arbitrary.
theorem no_failure_yields_pointwise_double_negation
    (noFailure : ¬ DecisiveFailure domain predicate) :
    ∀ r, domain r → ¬ ¬ predicate r := by
  intro r member opposite
  exact noFailure ⟨r, member, opposite⟩

theorem no_failure_iff_pointwise_double_negation :
    (¬ DecisiveFailure domain predicate) ↔ (∀ r, domain r → ¬ ¬ predicate r) := by
  constructor
  · exact no_failure_yields_pointwise_double_negation domain predicate
  · rintro pointwise ⟨r, member, opposite⟩
    exact pointwise r member opposite

/-- A consumer can recover its own stable conclusion without recovering the
    arbitrary positive predicate used in the pointwise failure test. -/
theorem stable_consequence_at_member {r : Resource} {result : Prop}
    (member : domain r) (noFailure : ¬ DecisiveFailure domain predicate)
    (usePositive : predicate r → result) (stable : ¬ ¬ result → result) : result :=
  stable (fun denied => no_failure_yields_pointwise_double_negation domain predicate
    noFailure r member (fun positive => denied (usePositive positive)))

theorem negative_consequence_at_member {r : Resource} {opponent : Prop}
    (member : domain r) (noFailure : ¬ DecisiveFailure domain predicate)
    (clash : predicate r → opponent → False) : ¬ opponent :=
  stable_consequence_at_member domain predicate member noFailure clash
    (fun double assumed => double (fun denied => denied assumed))

#print axioms stable_consequence_at_member
#print axioms negative_consequence_at_member

-- The intended positive result is recoverable where stability has already been proved.
theorem no_failure_yields_necessity_for_stable_predicates
    (stability : ∀ r, domain r → ¬ ¬ predicate r → predicate r)
    (noFailure : ¬ DecisiveFailure domain predicate) : NecessaryIn domain predicate :=
  fun r member => stability r member
    (no_failure_yields_pointwise_double_negation domain predicate noFailure r member)

theorem decisively_failing_refutes_necessity
    (failure : DecisiveFailure domain predicate) : ¬ NecessaryIn domain predicate :=
  fun necessary => necessity_excludes_failure domain predicate necessary failure

-- For a singleton domain, the exact implication in ق2 1E24DB58 becomes DNE.
theorem q2_implies_double_negation_elimination
    (q2 : ∀ p : Unit → Prop,
      ¬ DecisiveFailure (fun _ => True) p → NecessaryIn (fun _ => True) p)
    (P : Prop) (doubleNegation : ¬ ¬ P) : P := by
  apply q2 (fun _ => P) _ () True.intro
  rintro ⟨_, _, opposite⟩
  exact doubleNegation opposite

-- This equivalence is proved conditionally without adopting either rule.
theorem universal_dne_iff_excluded_middle :
    (∀ P : Prop, ¬ ¬ P → P) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · intro dne P
    apply dne
    intro impossible
    have opposite : ¬ P := fun positive => impossible (Or.inl positive)
    exact impossible (Or.inr opposite)
  · intro em P doubleNegation
    cases em P with
    | inl positive => exact positive
    | inr opposite => exact False.elim (doubleNegation opposite)

-- ق٢، لمّة الرجوع قبل الخطوة ٨
theorem converse_contraposition_at_iff_stability (q : Prop) :
    (∀ p : Prop, (¬ q → ¬ p) → p → q) ↔ (¬ ¬ q → q) := by
  constructor
  · intro reverse
    exact reverse (¬ ¬ q) (fun denied doubleNegation => doubleNegation denied)
  · intro stable p contraposed positive
    exact stable (fun denied => contraposed denied positive)

theorem full_contraposition_iff_dne :
    (∀ p q : Prop, (p → q) ↔ (¬ q → ¬ p)) ↔ (∀ q : Prop, ¬ ¬ q → q) := by
  constructor
  · intro both q
    exact (converse_contraposition_at_iff_stability q).mp (fun p => (both p q).mpr)
  · intro stable p q
    exact ⟨fun forward denied positive => denied (forward positive),
      (converse_contraposition_at_iff_stability q).mpr (stable q) p⟩

theorem full_contraposition_iff_excluded_middle :
    (∀ p q : Prop, (p → q) ↔ (¬ q → ¬ p)) ↔ (∀ q : Prop, q ∨ ¬ q) :=
  full_contraposition_iff_dne.trans universal_dne_iff_excluded_middle

universe v

theorem full_contraposition_iff_q2 :
    (∀ p q : Prop, (p → q) ↔ (¬ q → ¬ p)) ↔
      (∀ (R : Type v) (d pred : R → Prop),
        (¬ ∃ x, d x ∧ ¬ pred x) → ∀ x, d x → pred x) := by
  constructor
  · intro both R d pred noFailure x member
    exact full_contraposition_iff_dne.mp both (pred x)
      (fun denied => noFailure ⟨x, member, denied⟩)
  · intro q2
    apply full_contraposition_iff_dne.mpr
    intro q doubleNegation
    apply q2 PUnit (fun _ => True) (fun _ => q) _ PUnit.unit True.intro
    rintro ⟨_, _, denied⟩
    exact doubleNegation denied

#print axioms converse_contraposition_at_iff_stability
#print axioms full_contraposition_iff_dne
#print axioms full_contraposition_iff_excluded_middle
#print axioms full_contraposition_iff_q2

namespace T3

-- This syntax records the expressly represented operations in القضية صفر 7
-- 41F03316 and ت3* 48EF22CC. It is an isolated fragment of the manuscript.
inductive Formula where
  | atom : Nat → Formula
  | neg : Formula → Formula
  | bottom : Formula

inductive Derivation : List Formula → Formula → Type where
  | premise {Γ : List Formula} {P : Formula} : P ∈ Γ → Derivation Γ P
  | weaken {Γ : List Formula} {P Q : Formula} : Derivation Γ P → Derivation (Q :: Γ) P
  | contradiction {Γ : List Formula} {P : Formula} :
      Derivation Γ P → Derivation Γ (.neg P) → Derivation Γ .bottom
  | t3 {Γ : List Formula} {P : Formula} :
      Derivation Γ P → Derivation (.neg P :: Γ) .bottom → Derivation Γ P

def Meaning (atoms : Nat → Prop) : Formula → Prop
  | .atom index => atoms index
  | .neg formula => ¬ Meaning atoms formula
  | .bottom => False

theorem derivation_sound (atoms : Nat → Prop) {Γ : List Formula} {P : Formula}
    (proof : Derivation Γ P) (truth : ∀ Q ∈ Γ, Meaning atoms Q) : Meaning atoms P := by
  induction proof with
  | premise member => exact truth _ member
  | weaken _ previous => exact previous (fun Q member => truth Q (List.mem_cons_of_mem _ member))
  | contradiction _ _ positive opposite => exact opposite truth (positive truth)
  | t3 _ _ positive _ => exact positive truth

def extended_contradiction {Γ : List Formula} {P : Formula} (original : Derivation Γ P) :
    Derivation (.neg P :: Γ) .bottom :=
  .contradiction (.weaken original) (.premise List.mem_cons_self)

-- قبلي -1 003577AF and 541D4BDF. The result has the same Γ and P by type.
-- Its last constructor is the actual weak t3 of 48EF22CC and 0BFD15C7.
def preservation_transform {Γ : List Formula} {P : Formula} (original : Derivation Γ P) :
    Derivation Γ P :=
  .t3 original (extended_contradiction original)

theorem transform_ends_in_t3 {Γ : List Formula} {P : Formula} (original : Derivation Γ P) :
    preservation_transform original = .t3 original (extended_contradiction original) :=
  rfl

-- A proof tree with t3 cannot yield any new derivable formula in this fragment.
inductive PlainDerivation : List Formula → Formula → Type where
  | premise {Γ : List Formula} {P : Formula} : P ∈ Γ → PlainDerivation Γ P
  | weaken {Γ : List Formula} {P Q : Formula} :
      PlainDerivation Γ P → PlainDerivation (Q :: Γ) P
  | contradiction {Γ : List Formula} {P : Formula} :
      PlainDerivation Γ P → PlainDerivation Γ (.neg P) → PlainDerivation Γ .bottom

def erase_t3 {Γ : List Formula} {P : Formula} : Derivation Γ P → PlainDerivation Γ P
  | .premise member => .premise member
  | .weaken proof => .weaken (erase_t3 proof)
  | .contradiction positive opposite => .contradiction (erase_t3 positive) (erase_t3 opposite)
  | .t3 positive _ => erase_t3 positive

def lift_plain {Γ : List Formula} {P : Formula} : PlainDerivation Γ P → Derivation Γ P
  | .premise member => .premise member
  | .weaken proof => .weaken (lift_plain proof)
  | .contradiction positive opposite => .contradiction (lift_plain positive) (lift_plain opposite)

theorem t3_does_not_change_derivability {Γ : List Formula} {P : Formula} :
    Nonempty (Derivation Γ P) ↔ Nonempty (PlainDerivation Γ P) :=
  ⟨fun ⟨proof⟩ => ⟨erase_t3 proof⟩, fun ⟨proof⟩ => ⟨lift_plain proof⟩⟩

theorem erasing_the_transform_recovers_original {Γ : List Formula} {P : Formula}
    (original : Derivation Γ P) :
    erase_t3 (preservation_transform original) = erase_t3 original :=
  rfl

end T3

#print axioms witness_exists
#print axioms necessity_instantiates
#print axioms contrary_at_member_impossible
#print axioms uniform_necessity_leaves_outside_scope_open
#print axioms necessity_excludes_failure
#print axioms no_failure_iff_pointwise_double_negation
#print axioms no_failure_yields_necessity_for_stable_predicates
#print axioms q2_implies_double_negation_elimination
#print axioms universal_dne_iff_excluded_middle
#print axioms T3.derivation_sound
#print axioms T3.transform_ends_in_t3
#print axioms T3.erase_t3
#print axioms T3.t3_does_not_change_derivability
#print axioms T3.erasing_the_transform_recovers_original

end WaslFasl.PriorMinusOne

-- قبلي −١، نماذج دلالة النفي والحصر

namespace WaslFasl.PriorMinusOneModels

-- A constant-domain Kripke frame with two incompatible terminal extensions.
inductive World where
  | root | left | right

def Extends (w v : World) : Prop := w = .root ∨ w = v

theorem extends_reflexive (w : World) : Extends w w := Or.inr rfl

theorem extends_transitive {w v u : World} (first : Extends w v)
    (second : Extends v u) : Extends w u := by
  rcases first with root | same
  · exact Or.inl root
  · subst v
    exact second

def ForcedNegation (predicate : World → Prop) (w : World) : Prop :=
  ∀ v, Extends w v → ¬ predicate v

def UniversalAt {Resource : Type} (predicate : World → Resource → Prop) (w : World) : Prop :=
  ∀ r, predicate w r

def FailureAt {Resource : Type} (predicate : World → Resource → Prop) (w : World) : Prop :=
  ∃ r, ForcedNegation (fun v => predicate v r) w

def singletonTruth (w : World) (_ : Unit) : Prop := w = .left ∨ w = .right

theorem singleton_truth_persistent {w v : World} (ext : Extends w v) {p : Unit}
    (present : singletonTruth w p) : singletonTruth v p := by
  rcases ext with root | same
  · subst w
    cases present with
    | inl left => exact nomatch left
    | inr right => exact nomatch right
  · subst v
    exact present

-- ق2 1E24DB58. The root forces ¬∃r¬P(r), while it fails to force ∀r P(r).
-- Reflexivity makes the root itself eligible when evaluating an implication at the root.
theorem q2_countermodel :
    ForcedNegation (FailureAt singletonTruth) .root ∧ ¬ UniversalAt singletonTruth .root := by
  constructor
  · rintro v _ ⟨resource, negative⟩
    cases v with
    | root => exact negative .left (Or.inl rfl) (Or.inl rfl)
    | left => exact negative .left (extends_reflexive .left) (Or.inl rfl)
    | right => exact negative .right (extends_reflexive .right) (Or.inr rfl)
  · intro universal
    cases universal () with
    | inl left => exact nomatch left
    | inr right => exact nomatch right

def splitTruth (w : World) : Bool → Prop
  | false => w = .right
  | true => w = .left

theorem split_truth_persistent {w v : World} (ext : Extends w v) {r : Bool}
    (present : splitTruth w r) : splitTruth v r := by
  rcases ext with root | same
  · subst w
    cases r with
    | false => exact nomatch present
    | true => exact nomatch present
  · subst v
    exact present

-- ت5* 153B44A1 steps 1–7 and 16AF6B45. The root forces ¬∀r P(r), but fails
-- to force ∃r ¬P(r). It also fails both disjuncts of the asserted exhaustive split.
theorem t5_countermodel :
    ForcedNegation (UniversalAt splitTruth) .root ∧ ¬ FailureAt splitTruth .root := by
  constructor
  · intro v _ universal
    cases v with
    | root => exact nomatch universal true
    | left => exact nomatch universal false
    | right => exact nomatch universal true
  · rintro ⟨r, negative⟩
    cases r with
    | false => exact negative .right (Or.inl rfl) rfl
    | true => exact negative .left (Or.inl rfl) rfl

theorem t5_split_not_forced_at_root :
    ¬ (UniversalAt splitTruth .root ∨ FailureAt splitTruth .root) := by
  intro split
  cases split with
  | inl universal => exact t5_countermodel.1 .root (extends_reflexive .root) universal
  | inr failure => exact t5_countermodel.2 failure

-- ت4* 033A001B and 6322BB63. The disjunction does not identify its first disjunct.
theorem t4_disjunct_not_selected : ∃ P : Prop, (P ∨ ¬ P) ∧ ¬ P :=
  ⟨False, Or.inr id, id⟩

#print axioms singleton_truth_persistent
#print axioms split_truth_persistent
#print axioms q2_countermodel
#print axioms t5_countermodel
#print axioms t5_split_not_forced_at_root
#print axioms t4_disjunct_not_selected

end WaslFasl.PriorMinusOneModels

-- قبلي −١، مراجعة استخراج الشاهد والموجب

namespace WaslFasl.PreliminariesMinusOneAudit

-- The quantified failure-extraction step in ت5 at document:00554–00562.
def RefutedUniformImpliesWitness : Prop :=
  ∀ (domain predicate : Bool → Prop),
    (¬ ∀ b, domain b → predicate b) → ∃ b, domain b ∧ ¬ predicate b

-- Varying the domain while keeping Bool as the carrier is legitimate in
-- the universal reading of ت4/ت5. This shows the classical burden exactly.
theorem t5_witness_extraction_implies_excluded_middle
    (extract : RefutedUniformImpliesWitness) (p : Prop) : p ∨ ¬ p := by
  let domain : Bool → Prop := fun b => if b then p else True
  let predicate : Bool → Prop := fun b => if b then False else p
  have refusal : ¬ ∀ b, domain b → predicate b := by
    intro uniform
    have positive : p := uniform false True.intro
    exact uniform true positive
  obtain ⟨resource, member, fails⟩ := extract domain predicate refusal
  cases resource with
  | false => exact Or.inr fails
  | true => exact Or.inl member

theorem excluded_middle_implies_t5_witness_extraction
    (excludedMiddle : ∀ p : Prop, p ∨ ¬ p) : RefutedUniformImpliesWitness := by
  intro domain predicate notUniform
  cases excludedMiddle (∃ b, domain b ∧ ¬ predicate b) with
  | inl witness => exact witness
  | inr noWitness =>
    have uniform : ∀ b, domain b → predicate b := by
      intro b member
      cases excludedMiddle (predicate b) with
      | inl present => exact present
      | inr absent => exact False.elim (noWitness ⟨b, member, absent⟩)
    exact False.elim (notUniform uniform)

-- document:00433–00437 and document:00439. A proposition true of the
-- registered witness does not determine how it fares at every resource.
theorem a_witness_does_not_establish_universality :
    ∃ predicate : Bool → Prop,
      predicate true ∧ ¬ ∀ resource, predicate resource :=
  ⟨fun resource => resource = true, rfl, fun general => nomatch general false⟩

-- document:00771 joins two independent questions as if both had the same
-- answer. This checks the classical omission independently of decidability.
theorem both_or_neither_is_not_exhaustive :
    ∃ first second : Prop,
      ¬ ((first ∧ second) ∨ (¬ first ∧ ¬ second)) := by
  refine ⟨True, False, ?_⟩
  intro proposedDivision
  cases proposedDivision with
  | inl both => exact both.2
  | inr neither => exact neither.1 True.intro

-- document:00753–00763. Exact complementarity needs the mixed cases:
-- refuting completeness does not assert that every component is absent.
theorem denying_full_determination_need_not_remove_each_component :
    ∃ content target respect : Prop,
      ¬ (content ∧ target ∧ respect) ∧ ¬ (¬ content ∧ ¬ target ∧ ¬ respect) := by
  refine ⟨True, True, False, ?_, ?_⟩
  · exact fun asserted => asserted.2.2
  · exact fun denied => denied.1 True.intro

-- A completed judgment supplies the disjunction, which is absent from
-- the arbitrary-member assumption in ق2 at document:00576–00581.
theorem q2_from_completed_judgments {Resource : Type} {domain predicate : Resource → Prop}
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (noFailure : ¬ ∃ r, domain r ∧ ¬ predicate r) :
    ∀ r, domain r → predicate r := by
  intro resource member
  cases complete resource member with
  | inl present => exact present
  | inr absent => exact False.elim (noFailure ⟨resource, member, absent⟩)

theorem double_negated_witness_from_completed_judgments {Resource : Type}
    {domain predicate : Resource → Prop}
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (notUniform : ¬ ∀ r, domain r → predicate r) :
    ¬ ¬ ∃ r, domain r ∧ ¬ predicate r :=
  fun deniedWitness => notUniform (q2_from_completed_judgments complete deniedWitness)

theorem t5_from_completed_judgments_and_completed_witness_test {Resource : Type}
    {domain predicate : Resource → Prop}
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (completeWitnessTest :
      (∃ r, domain r ∧ ¬ predicate r) ∨ ¬ ∃ r, domain r ∧ ¬ predicate r)
    (notUniform : ¬ ∀ r, domain r → predicate r) :
    ∃ r, domain r ∧ ¬ predicate r := by
  cases completeWitnessTest with
  | inl witness => exact witness
  | inr notAWitness =>
    exact False.elim (double_negated_witness_from_completed_judgments
      complete notUniform notAWitness)

private theorem closedListDecision {Resource : Type} {predicate : Resource → Prop}
    (resources : List Resource) (complete : ∀ r ∈ resources, predicate r ∨ ¬ predicate r) :
    (∀ r ∈ resources, predicate r) ∨ ∃ r, r ∈ resources ∧ ¬ predicate r := by
  induction resources with
  | nil =>
    exact Or.inl (fun _ member => nomatch member)
  | cons head tail previous =>
    have headVerdict := complete head List.mem_cons_self
    have tailVerdict := previous (fun r member => complete r (List.mem_cons_of_mem head member))
    rcases headVerdict with headPresent | headAbsent
    · rcases tailVerdict with allPresent | ⟨r, member, fails⟩
      · refine Or.inl fun r member => ?_
        cases member with
        | head => exact headPresent
        | tail _ inTail => exact allPresent r inTail
      · exact Or.inr ⟨r, List.mem_cons_of_mem head member, fails⟩
    · exact Or.inr ⟨head, List.mem_cons_self, headAbsent⟩

-- This is an alternative way of providing a complete witness test. It
-- needs actual exhaustive enumeration and verdicts, absent at document:00556.
theorem t5_from_finite_completed_domain {Resource : Type} {domain predicate : Resource → Prop}
    (resources : List Resource) (covers : ∀ r, domain r ↔ r ∈ resources)
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (notUniform : ¬ ∀ r, domain r → predicate r) :
    ∃ r, domain r ∧ ¬ predicate r := by
  rcases closedListDecision resources
      (fun r member => complete r ((covers r).mpr member)) with uniform | ⟨r, member, fails⟩
  · exact False.elim (notUniform (fun r inDomain => uniform r ((covers r).mp inDomain)))
  · exact ⟨r, (covers r).mpr member, fails⟩

#print axioms t5_witness_extraction_implies_excluded_middle
#print axioms excluded_middle_implies_t5_witness_extraction
#print axioms a_witness_does_not_establish_universality
#print axioms both_or_neither_is_not_exhaustive
#print axioms denying_full_determination_need_not_remove_each_component

#print axioms q2_from_completed_judgments
#print axioms double_negated_witness_from_completed_judgments
#print axioms t5_from_completed_judgments_and_completed_witness_test
#print axioms t5_from_finite_completed_domain

end WaslFasl.PreliminariesMinusOneAudit

-- قبلي ٠، التعيين والاعتماد والانتقال

namespace WaslFasl.PreliminariesZeroAudit

/-- A one-instance observation, as in document:01032, is weaker than universality. -/
theorem instance_does_not_prove_universality :
    ∃ property : Bool → Prop, property true ∧ ¬ (∀ resource, property resource) := by
  exact ⟨fun resource => resource = true, rfl, fun universal => nomatch universal false⟩

/-- The mutual entailments in 01065 and 01067 can hold with independent proofs. -/
theorem mutual_entailment_with_independent_proofs :
    ∃ P Q : Prop, (P → Q) ∧ (Q → P) ∧ P ∧ Q :=
  ⟨True, True ∧ True, fun present => ⟨present, present⟩, And.left,
    True.intro, True.intro, True.intro⟩

/-- A refutation of the opposite, by itself, supplies exactly this introduction rule. -/
theorem refutation_introduces_double_negation {P : Prop}
    (oppositeProducesContradiction : ¬ P → False) : ¬ ¬ P :=
  oppositeProducesContradiction

inductive Status where
  | fixed
  | rejected
  | suspended
  deriving DecidableEq

inductive Ruling where
  | permits
  | forbids
  | suspends
  deriving DecidableEq

structure Rules where
  content : Bool → Bool
  status : Bool → Bool → Status
  admission : Bool → Bool
  jointAdmission : Bool → Bool → Bool
  transfer : Bool → Bool → Option Ruling
  positiveEvent : Bool → Bool → Prop

def AssignedRuling (rules : Rules) : Prop :=
  ∃ earlier later ruling, rules.transfer earlier later = some ruling

/-- Weak interpretation of تنظّم صلاحيات الاعتماد. Both kinds of admission
depend on their inputs, and both content and status discriminate states. -/
def DifferentiatingAdmission (rules : Rules) : Prop :=
  rules.content true ≠ rules.content false ∧
  rules.status true true ≠ rules.status true false ∧
  (∀ state, rules.status true state ≠ rules.status false state) ∧
  rules.admission true ≠ rules.admission false ∧
  rules.jointAdmission true true ≠ rules.jointAdmission true false

def Silent : Rules where
  content state := state
  status stage state := if stage == state then .fixed else .suspended
  admission state := state
  jointAdmission earlier later := earlier && later
  transfer _ _ := none
  positiveEvent _ _ := False

/-- 01155 and 01299. The paired admission predicate regulates joint reliance,
while the Option encodes silence regarding warrant transfer. -/
theorem differentiated_admission_without_transfer :
    DifferentiatingAdmission Silent ∧ ¬ AssignedRuling Silent := by
  constructor
  · unfold DifferentiatingAdmission
    refine ⟨by decide, by decide, ?_, by decide, by decide⟩
    intro state
    cases state <;> decide
  · rintro ⟨earlier, later, ruling, supplied⟩
    exact nomatch supplied

def Blocked : Rules :=
  { Silent with transfer := fun _ _ => some .forbids }

/-- The optional rules distinguish prohibition from absence of a ruling. -/
theorem prohibition_is_a_ruling_and_silence_is_not :
    AssignedRuling Blocked ∧ ¬ AssignedRuling Silent :=
  ⟨⟨true, false, .forbids, rfl⟩, differentiated_admission_without_transfer.2⟩

/-- Holding a prohibition neither requires a positive transition nor makes the rule empty. -/
theorem ruling_without_any_positive_transfer :
    AssignedRuling Blocked ∧ (∀ earlier later, ¬ Blocked.positiveEvent earlier later) :=
  ⟨prohibition_is_a_ruling_and_silence_is_not.1, fun _ _ impossible => impossible⟩

/-- 01320–01325. Construct the counterinstance to sufficiency positively. -/
theorem positive_transfer_absence_not_sufficient :
    ¬ (∀ rules : Rules, DifferentiatingAdmission rules →
      (∀ earlier later, ¬ rules.positiveEvent earlier later) →
      ¬ AssignedRuling rules) := by
  intro sufficiency
  have organized : DifferentiatingAdmission Blocked :=
    differentiated_admission_without_transfer.1
  exact sufficiency Blocked organized ruling_without_any_positive_transfer.2
    ruling_without_any_positive_transfer.1

/-- 01144 and 01299. The antecedent addresses an epistemic entitlement
ruling on this actor and target, with that very transfer as its respect. -/
theorem explicit_actor_target_warrant_ruling_yields_transition {rules : Rules}
    {actor target : Bool} {ruling : Ruling}
    (governsTransfer : rules.transfer actor target = some ruling) :
    AssignedRuling rules :=
  ⟨actor, target, ruling, governsTransfer⟩

/-- 01364–01369. A definite content token remains under a rule of suspension
in a model that also has a transfer ruling. Bool tokens identify content here. -/
theorem determinate_content_with_suspended_assessment :
    ∃ rules : Rules, DifferentiatingAdmission rules ∧ rules.content false = false ∧
      rules.status true false = .suspended ∧ AssignedRuling rules :=
  ⟨Blocked, differentiated_admission_without_transfer.1, rfl, rfl,
    prohibition_is_a_ruling_and_silence_is_not.1⟩

/-- 01133 and 01280–01283. An inhabited domain with a total status supplies a witness. -/
theorem a_defined_status_supplies_a_witness {State : Type}
    (state : State) (status : State → Status) : ∃ target value, status target = value :=
  ⟨state, status state, rfl⟩

/-- 01124–01129 and 01269–01271. A total negative admission rule is a rule. -/
theorem no_admission_eligible_under_total_negative_rule :
    ∃ decision : Bool → Option Bool,
      (∀ state, decision state = some false) ∧ ¬ (∃ state, decision state = some true) := by
  refine ⟨fun _ => some false, fun _ => rfl, ?_⟩
  rintro ⟨_, positive⟩
  exact nomatch positive

/-- 01085–01097. Determinate and classified contents need not have variable status. -/
theorem assigned_status_can_remain_fixed :
    ∃ content : Bool → Bool, ∃ status : Bool → Status,
      content true ≠ content false ∧
      (∀ state, status state = .fixed) ∧
      ¬ (∃ first second : Bool, content first = content second ∧ status first ≠ status second) := by
  exact ⟨id, fun _ => .fixed, by decide, fun _ => rfl,
    fun ⟨_, _, _, different⟩ => different rfl⟩

/-- 01139 and 01285. A missing status for one state does not exclude other assignments. -/
theorem one_missing_status_does_not_exclude_every_status :
    ∃ status : Bool → Option Status,
      status true = none ∧ status false = some .fixed :=
  ⟨fun state => if state then none else some .fixed, rfl, rfl⟩

/-- 01488–01509. The final conjunction is assembled positively from its six components.
These inputs represent the stated target clauses, and do not certify their source proofs. -/
theorem conjunction_of_sections {S D I T W M F G C : Prop}
    (system : S) (semantic : S → D) (admissible : S → I)
    (status : S → T) (transition : S → W)
    (movement : S → M → F) (grades : S → G → C) :
    D ∧ I ∧ T ∧ W ∧ (M → F) ∧ (G → C) :=
  ⟨semantic system, admissible system, status system, transition system,
    movement system, grades system⟩

#print axioms instance_does_not_prove_universality
#print axioms mutual_entailment_with_independent_proofs
#print axioms refutation_introduces_double_negation
#print axioms differentiated_admission_without_transfer
#print axioms prohibition_is_a_ruling_and_silence_is_not
#print axioms ruling_without_any_positive_transfer
#print axioms positive_transfer_absence_not_sufficient
#print axioms explicit_actor_target_warrant_ruling_yields_transition
#print axioms determinate_content_with_suspended_assessment
#print axioms a_defined_status_supplies_a_witness
#print axioms no_admission_eligible_under_total_negative_rule
#print axioms assigned_status_can_remain_fixed
#print axioms one_missing_status_does_not_exclude_every_status
#print axioms conjunction_of_sections

inductive Case where
  | source
  | target
  | alternative
  | excluded
  deriving DecidableEq

inductive Stage where
  | initial
  | later

/-- Each field records what the system actually fixes in that respect.
An unassigned judgment differs from a judgment to refuse. -/
structure System where
  content : Case → Bool
  status : Stage → Case → Status
  ownAdmission : Case → Option Bool
  jointAdmission : List Case → Option Bool
  transfer : List Case → Case → Option Ruling

def DeterminateContent (s : System) : Prop :=
  s.content .source ≠ s.content .target

def DeterminateStatus (s : System) : Prop :=
  ∃ stage subject value, s.status stage subject = value

def DeterminateAdmission (s : System) : Prop :=
  (∃ subject decision, s.ownAdmission subject = some decision) ∨
  (∃ premises decision, s.jointAdmission premises = some decision)

def DeterminateTransfer (s : System) : Prop :=
  ∃ premises later ruling, s.transfer premises later = some ruling

def DifferentiatingStatus (s : System) : Prop :=
  s.status .initial .source ≠ s.status .later .source

def JointReliance (s : System) : Prop :=
  s.ownAdmission .source = some true ∧
  s.ownAdmission .target = some true ∧
  s.ownAdmission .alternative = some true ∧
  s.ownAdmission .excluded = some false ∧
  s.jointAdmission [.source, .target] = some true ∧
  s.jointAdmission [.source, .alternative] = some false ∧
  s.jointAdmission [.source, .excluded] = some false

def LocalOnly : System where
  content subject := subject == .source
  status stage subject :=
    match stage, subject with
    | .initial, .source => .suspended
    | _, .excluded => .rejected
    | _, _ => .fixed
  ownAdmission _ := none
  jointAdmission _ := none
  transfer _ _ := none

def JointOnly : System where
  content := LocalOnly.content
  status := LocalOnly.status
  ownAdmission subject := some (subject != .excluded)
  jointAdmission premises :=
    some (premises.all (· != .excluded) &&
      !(premises.contains .source && premises.contains .alternative))
  transfer := LocalOnly.transfer

/-- 01099, 01105, 01268–01274. Content and status alone under the
disjunctive reading of T3 admit a model with no judgment of admission. -/
theorem content_and_status_without_admission :
    DeterminateContent LocalOnly ∧ DifferentiatingStatus LocalOnly ∧
    DeterminateStatus LocalOnly ∧ ¬ DeterminateAdmission LocalOnly := by
  refine ⟨by unfold DeterminateContent; decide, by unfold DifferentiatingStatus; decide, ⟨.initial, .source, .suspended, rfl⟩, ?_⟩
  intro admission
  rcases admission with ⟨subject, decision, assigned⟩ | ⟨premises, decision, assigned⟩
  · exact nomatch assigned
  · exact nomatch assigned

/-- Where the wording of T3 supplies a rule determining joint eligibility,
positive or negative, that rule by itself already witnesses T5. -/
theorem joint_eligibility_witnesses_admission {s : System}
    {premises : List Case} {decision : Bool} (judgment : s.jointAdmission premises = some decision) :
    DeterminateAdmission s :=
  Or.inr ⟨premises, decision, judgment⟩

/-- 01155 and 01299. Independently admissible cases may qualify together
or conflict under a genuinely joint rule, while no transfer is governed. -/
theorem strong_local_determinations_without_transfer :
    DeterminateContent JointOnly ∧ DifferentiatingStatus JointOnly ∧ DeterminateStatus JointOnly ∧
    JointReliance JointOnly ∧ DeterminateAdmission JointOnly ∧ ¬ DeterminateTransfer JointOnly := by
  have joint : JointReliance JointOnly := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have witness := joint_eligibility_witnesses_admission (s := JointOnly)
    (premises := [.source, .target]) (decision := true) rfl
  refine ⟨by unfold DeterminateContent; decide, by unfold DifferentiatingStatus; decide,
    ⟨.initial, .source, .suspended, rfl⟩, joint, witness, ?_⟩
  rintro ⟨premises, later, ruling, assigned⟩
  exact nomatch assigned

/-- The judgment distinguishing prohibition from silence can change while
the entire content, status and admission structure stays identical. -/
theorem local_judgments_do_not_determine_transfer :
    ∃ s : System,
      s.content = JointOnly.content ∧ s.status = JointOnly.status ∧
      s.ownAdmission = JointOnly.ownAdmission ∧ s.jointAdmission = JointOnly.jointAdmission ∧
      DeterminateTransfer s ∧ ¬ DeterminateTransfer JointOnly := by
  exact ⟨{ JointOnly with transfer := fun _ _ => some .forbids },
    rfl, rfl, rfl, rfl, ⟨[.source], .target, .forbids, rfl⟩,
    strong_local_determinations_without_transfer.2.2.2.2.2⟩

/-- 01293–01301. An actual derived entitlement is tracked separately
from the local status of its premises and conclusion. -/
inductive Entitlement (s : System) (direct : Case → Prop) : Case → Prop where
  | original {subject} : direct subject → Entitlement s direct subject
  | transferred {earlier remaining later} : Entitlement s direct earlier →
      (∀ premise, premise ∈ remaining → Entitlement s direct premise) →
      s.transfer (earlier :: remaining) later = some .permits → Entitlement s direct later

/-- If an entitlement is established for a conclusion with no original grounds,
its last step supplies the nonempty list of premises and the rule authorizing transfer. -/
theorem entitlement_without_direct_ground_exposes_transfer {s : System}
    {direct : Case → Prop} {later : Case}
    (acquired : Entitlement s direct later) (nonOriginal : ¬ direct later) :
    ∃ earlier remaining, Entitlement s direct earlier ∧
      (∀ premise, premise ∈ remaining → Entitlement s direct premise) ∧
      s.transfer (earlier :: remaining) later = some .permits := by
  cases acquired with
  | original ground => exact False.elim (nonOriginal ground)
  | transferred firstGround remainingGrounds authority =>
    exact ⟨_, _, firstGround, remainingGrounds, authority⟩

/-- Direct grounds can already entitle both eligible cases in the
silent system. Thus acquiring their entitlements does not force a transfer. -/
theorem direct_entitlements_can_coexist_with_joint_reliance_and_silence :
    ∃ direct : Case → Prop,
      JointReliance JointOnly ∧ Entitlement JointOnly direct .source ∧
      Entitlement JointOnly direct .target ∧ ¬ DeterminateTransfer JointOnly :=
  ⟨fun subject => JointOnly.status .later subject = .fixed ∧
      JointOnly.ownAdmission subject = some true,
    strong_local_determinations_without_transfer.2.2.2.1,
    .original ⟨rfl, rfl⟩, .original ⟨rfl, rfl⟩,
    strong_local_determinations_without_transfer.2.2.2.2.2⟩

/-- The six-part conclusion of 01485 fails in the strong local model even
if the two conditional clauses concerning change and grades are provided. -/
theorem local_model_refutes_full_conjunction {Movement Indexing Grades Comparison : Prop}
    (_ : Movement → Indexing) (_ : Grades → Comparison) :
    ¬ (DeterminateContent JointOnly ∧ DeterminateAdmission JointOnly ∧
      DeterminateStatus JointOnly ∧ DeterminateTransfer JointOnly ∧
      (Movement → Indexing) ∧ (Grades → Comparison)) := by
  rintro ⟨_, _, _, transfer, _, _⟩
  exact strong_local_determinations_without_transfer.2.2.2.2.2 transfer

/-- A claim of an implication for every system fails on the structure
that satisfies each of the local judgments, including joint eligibility. -/
theorem all_local_determinations_do_not_force_transfer :
    ¬ (∀ s : System, DeterminateContent s → DifferentiatingStatus s →
      DeterminateStatus s → JointReliance s → DeterminateAdmission s → DeterminateTransfer s) := by
  intro claimed
  obtain ⟨content, alteration, status, joint, admission, silent⟩ :=
    strong_local_determinations_without_transfer
  exact silent (claimed JointOnly content alteration status joint admission)

/-- A difference of status can preserve the entire represented content,
even for distinct cases at one stage. -/
theorem a_difference_of_status_can_preserve_content :
    ∃ first second : Case, first ≠ second ∧ JointOnly.content first = JointOnly.content second ∧
      JointOnly.status .later first ≠ JointOnly.status .later second :=
  ⟨.target, .excluded, by decide, rfl, by decide⟩

#print axioms content_and_status_without_admission
#print axioms joint_eligibility_witnesses_admission
#print axioms strong_local_determinations_without_transfer
#print axioms local_judgments_do_not_determine_transfer
#print axioms entitlement_without_direct_ground_exposes_transfer
#print axioms direct_entitlements_can_coexist_with_joint_reliance_and_silence
#print axioms local_model_refutes_full_conjunction
#print axioms all_local_determinations_do_not_force_transfer
#print axioms a_difference_of_status_can_preserve_content

end WaslFasl.PreliminariesZeroAudit

-- قبلي ١، الحصر والحد والانطباق والمحافظة

namespace PreliminariesOneAudit

/--
The accepted case in Section I, definition 3 is accepted as belonging to the
extension of the same rule. Merely considering a case does not supply this
premise. See document:01579, document:01591, and document:01605–01609.
-/
theorem sameRuleExcludesContrary
    {Case : Type} {enters admitted contrary : Case → Prop}
    (sameRule : ∀ k, admitted k → enters k)
    (exclusion : ∀ k, contrary k → ¬ enters k) :
    ∀ k, contrary k → ¬ admitted k := by
  intro k hContrary hAdmitted
  exact exclusion k hContrary (sameRule k hAdmitted)

/--
Section I, proposition 4. The positive assertion uses the encompassing
division and the refutation stated at document:01671 and document:01672.
The conclusion ranges only over the domain those premises govern.
-/
theorem affirmedAfterExhaustiveDivision
    {Case : Type} {domain enters contrary : Case → Prop}
    (division : ∀ k, domain k → enters k ∨ contrary k)
    (refutation : ∀ k, domain k → ¬ contrary k) :
    ∀ k, domain k → enters k := by
  intro k inDomain
  cases division k inDomain with
  | inl hEntry => exact hEntry
  | inr hContrary => exact False.elim (refutation k inDomain hContrary)

/--
The matching reductio presentation. The positive entry is already available
from the two source premises, so discharging the negation requires no appeal
to unrestricted double-negation elimination. See document:01673–01677.
-/
theorem exhaustiveDivisionWithReductio
    {Case : Type} {domain enters contrary : Case → Prop}
    (division : ∀ k, domain k → enters k ∨ contrary k)
    (refutation : ∀ k, domain k → ¬ contrary k) :
    ∀ k, domain k → (enters k ∧ (¬ enters k → False)) := by
  intro k inDomain
  have entersByDivision := affirmedAfterExhaustiveDivision division refutation k inDomain
  exact ⟨entersByDivision, fun deniesEntry => deniesEntry entersByDivision⟩

/--
The asserted evidence can be absent while the contrary is still impossible.
The assumptions model only the evidence and completeness distinctions in
document:01618; no modal frame or claim about the whole book is encoded.
-/
theorem missingEvidenceDoesNotProduceAnAdmissibleContrary :
    ∃ complete proofAvailable contraryAdmissible : Prop,
      complete ∧
      (proofAvailable → complete) ∧
      (complete → ¬ contraryAdmissible) ∧
      ¬ proofAvailable ∧
      ¬ contraryAdmissible := by
  exact ⟨True, False, False, True.intro, fun _ => True.intro,
    fun _ h => h, fun h => h, fun h => h⟩

/--
Refuting a named branch cannot substitute for proving the coverage of the
division. The model isolates the relevant inference in document:01654–01665
and its use in document:02085–02093.
-/
theorem refutationWithoutCoverageIsInsufficient :
    ¬ (∀ inDomain enters contrary : Prop, inDomain → ¬ contrary → enters) := by
  intro claimedInference
  exact claimedInference True False False True.intro (fun h => h)

/-- Each determination law rejects its own contrary. No comparison of the extensions is used. -/
theorem eachLawExcludesItsOwnContrary {Law Case : Type}
    {enters admitted contrary : Law → Case → Prop}
    (respectsLaw : ∀ law k, admitted law k → enters law k)
    (contraryExcludesEntry : ∀ law k, contrary law k → ¬ enters law k) :
    ∀ law k, contrary law k → ¬ admitted law k := by
  intro law
  exact sameRuleExcludesContrary (respectsLaw law) (contraryExcludesEntry law)

/-- The alleged witness would give the implication that section I proposition 9 rejects. -/
theorem nonentailmentRulesOutDefinitionAsWitness {Complete ExternalMatch : Prop}
    (noEntailment : ¬ (Complete → ExternalMatch))
    (definitionAsWitness : Complete → ExternalMatch) : False :=
  noEntailment definitionAsWitness

/-- A putative refutation must demonstrate a violation of the same law. -/
theorem absentBreachEvidencePrecludesRefutation {Refutes DemonstratesBreach : Prop}
    (needed : Refutes → DemonstratesBreach) (missing : ¬ DemonstratesBreach) : ¬ Refutes :=
  fun refutes => missing (needed refutes)

/-- A derivation of an old-language claim survives the elimination of the new name. -/
theorem eliminateNamePreservesOldClaim {Claim : Type}
    {oldLanguage before after : Claim → Prop}
    (eliminate : ∀ c, oldLanguage c → after c → before c)
    (claim : Claim) (old : oldLanguage claim) (derivation : after claim) :
    before claim ∧ (¬ before claim → False) := by
  have retained := eliminate claim old derivation
  exact ⟨retained, fun denied => denied retained⟩

#print axioms sameRuleExcludesContrary
#print axioms affirmedAfterExhaustiveDivision
#print axioms exhaustiveDivisionWithReductio
#print axioms missingEvidenceDoesNotProduceAnAdmissibleContrary
#print axioms refutationWithoutCoverageIsInsufficient
#print axioms eachLawExcludesItsOwnContrary
#print axioms nonentailmentRulesOutDefinitionAsWitness
#print axioms absentBreachEvidencePrecludesRefutation
#print axioms eliminateNamePreservesOldClaim

/--
The determination stays fixed while the external inventory changes. The second
inventory is nonempty but has no matching member. This tests bare conceptual
completeness, rather than any definition accompanied by an external premise.
-/
theorem same_determination_law_with_and_without_external_match :
    ∃ law : Bool → Prop, law true ∧ ¬ law false ∧
      (∀ k, ¬ (law k ∧ ¬ law k)) ∧
      ∃ first second : Bool → Prop,
        (∃ k, first k ∧ law k) ∧
        (∃ k, second k) ∧
        ¬ (∃ k, second k ∧ law k) := by
  refine ⟨fun k => k = true, rfl, ?_, ?_, fun _ => True, fun k => k = false,
    ⟨true, True.intro, rfl⟩, ⟨false, rfl⟩, ?_⟩
  · intro impossible
    cases impossible
  · intro _ both
    exact both.2 both.1
  · rintro ⟨_, external, matched⟩
    cases external.symm.trans matched

/--
The strict order is the order of a given proof certificate. In particular, a
presupposed result cannot be an unresolved source of its own proof.
-/
theorem no_cycle_in_actual_proof_order {Node : Type}
    (level : Node → Nat) {earlier later : Node}
    (presentsResultFirst : level earlier < level later)
    (dependsOnResultFirst : level later < level earlier) : False :=
  Nat.lt_asymm presentsResultFirst dependsOnResultFirst

#print axioms same_determination_law_with_and_without_external_match
#print axioms no_cycle_in_actual_proof_order

end PreliminariesOneAudit

-- قبلي ٢، أصل الحق والنقل

namespace WaslFasl.PriorTwo

-- ن 0B4C26E2 and المبرهنة 4 07933935. Directed edges go from a source to a recipient.
def TransferRequiresSource {Node : Type} (right : Node → Prop)
    (transfer : Node → Node → Prop) : Prop :=
  ∀ source target, transfer source target → right target → right source

def TransferPropagates {Node : Type} (right : Node → Prop)
    (transfer : Node → Node → Prop) : Prop :=
  ∀ source target, transfer source target → right source → right target

-- أ 2BC8E66F. An actual right whose right is not attributed to a transfer edge.
def NonTransferred {Node : Type} (right : Node → Prop)
    (transfer : Node → Node → Prop) (target : Node) : Prop :=
  right target ∧ (∀ source, ¬ transfer source target)

def everyRight {Node : Type} (_ : Node) : Prop := True

def regressEdge (source target : Nat) : Prop := source = target + 1

theorem regress_strictly_earlier (source target : Nat) (transfer : regressEdge source target) :
    target < source := by
  change source = target + 1 at transfer
  rw [transfer]
  exact Nat.lt_succ_self target

inductive TransferPath {Node : Type} (transfer : Node → Node → Prop) : Node → Node → Prop where
  | edge {source target} : transfer source target → TransferPath transfer source target
  | extend {source middle target} : TransferPath transfer source middle → transfer middle target →
      TransferPath transfer source target

theorem regress_path_strict (source target : Nat) (path : TransferPath regressEdge source target) :
    target < source := by
  induction path with
  | edge edge => exact regress_strictly_earlier _ _ edge
  | extend _ edge earlier => exact Nat.lt_trans (regress_strictly_earlier _ _ edge) earlier

theorem regress_acyclic (node : Nat) : ¬ TransferPath regressEdge node node :=
  fun path => Nat.lt_irrefl node (regress_path_strict node node path)

-- الوصل 15 steps 82, 86 and 112 1D3DA5D7 19C20792 1BBCA156. This path
-- coexists with acyclicity. An independently proved no-regress premise is separate.
theorem regress_has_infinite_predecessor_path :
    ∃ path : Nat → Nat, (∀ index, regressEdge (path (index + 1)) (path index)) ∧
      (∀ a b, path a = path b → a = b) :=
  ⟨id, fun _ => rfl, fun _ _ same => same⟩

-- المبرهنة 6 15894243 and المبرهنة 8 7CA6D1D7. Local sourcing and propagation
-- together are compatible with an actually instantiated, strictly ordered regress.
theorem regress_countermodel :
    everyRight 0 ∧ TransferRequiresSource everyRight regressEdge ∧
      TransferPropagates everyRight regressEdge ∧
      (∀ target, ∃ source, regressEdge source target) ∧
      ¬ ∃ target, NonTransferred everyRight regressEdge target := by
  refine ⟨True.intro, fun _ _ _ _ => True.intro, fun _ _ _ _ => True.intro, ?_, ?_⟩
  · intro target
    exact ⟨target + 1, rfl⟩
  · rintro ⟨target, _, independent⟩
    exact independent (target + 1) rfl

namespace Q5

-- القضية 5, first part steps 4–6. Transitivity and irreflexivity are the
-- two named premises of this deduction, with no claim to establish them here.
theorem strict_dependence_excludes_mutuality {Node : Type} (prior : Node → Node → Prop)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a) (a b : Node) : ¬ (prior a b ∧ prior b a) := by
  rintro ⟨ab, ba⟩
  exact irreflexive a (transitive a b a ab ba)

-- القضية 5 ت5 45618F22. A parameter specifies an alternative assignment of
-- possession, with state zero as the actual one in this local model.
def possessesAt (state carrier : Nat) : Prop := state ≤ carrier

theorem source_removal_entails_target_removal (state target : Nat)
    (sourceRemoved : ¬ possessesAt state (target + 1)) : ¬ possessesAt state target :=
  fun targetPresent => sourceRemoved (Nat.le_succ_of_le targetPresent)

-- ت9 67F067FF and steps 14–17 3957353D 29F2C22E 61102A3D. Actual possession
-- can be mediated. An asymmetric withdrawal test keeps that case distinct from
-- independent possession and from outright lack of possession.
theorem intermediary_possession_is_a_third_case (carrier : Nat) :
    possessesAt 0 carrier ∧
      ¬ NonTransferred (possessesAt 0) regressEdge carrier ∧
      ∃ state, possessesAt state (carrier + 1) ∧ ¬ possessesAt state carrier := by
  refine ⟨Nat.zero_le carrier, ?_, carrier + 1, Nat.le_refl _, Nat.not_succ_le_self carrier⟩
  intro independent
  exact independent.2 (carrier + 1) rfl

end Q5

def cycleEdge (source target : Bool) : Prop := source = !target

theorem cycle_path_at_false : TransferPath cycleEdge false false :=
  .extend (.edge (show cycleEdge false true from rfl)) rfl

-- المبرهنة 5 14CA81E0. A graph can support a mutually dependent valuation.
-- This never yields a derivation of an actual right from edges alone.
theorem cycle_valuation_countermodel :
    everyRight false ∧ TransferRequiresSource everyRight cycleEdge ∧
      TransferPropagates everyRight cycleEdge ∧
      (∀ target, ∃ source, cycleEdge source target) ∧
      ¬ ∃ target, NonTransferred everyRight cycleEdge target := by
  refine ⟨True.intro, fun _ _ _ _ => True.intro, fun _ _ _ _ => True.intro, ?_, ?_⟩
  · intro target
    exact ⟨!target, rfl⟩
  · rintro ⟨target, _, independent⟩
    exact independent (!target) rfl

-- المبرهنة 6 steps 11–12 5B3F6E22 and 2B70E74B. Edges viewed only as local
-- constraints do not entail that any particular right holds. The empty valuation is closed.
theorem edges_alone_do_not_entail_right {Node : Type} (transfer : Node → Node → Prop)
    (target : Node) :
    ¬ (∀ right, TransferRequiresSource right transfer → TransferPropagates right transfer →
      right target) := by
  intro claimsAll
  exact claimsAll (fun _ => False) (fun _ _ _ impossible => impossible)
    (fun _ _ _ impossible => impossible)

-- A separate reading of generated warrant uses finite proof objects explicitly.
-- The manuscript's local transfer conditions do not assert this reading of actual warrant.
inductive Generated {Node : Type} (basis : Node → Prop) (transfer : Node → Node → Prop) :
    Node → Prop where
  | base {node} : basis node → Generated basis transfer node
  | transfer {source target} : Generated basis transfer source → transfer source target →
      Generated basis transfer target

theorem generated_has_basis {Node : Type} {basis : Node → Prop} {transfer : Node → Node → Prop}
    {target : Node} (generated : Generated basis transfer target) :
    ∃ source, basis source := by
  induction generated with
  | base right => exact ⟨_, right⟩
  | transfer _ _ antecedent => exact antecedent

#print axioms regress_acyclic
#print axioms regress_has_infinite_predecessor_path
#print axioms regress_countermodel
#print axioms Q5.strict_dependence_excludes_mutuality
#print axioms Q5.source_removal_entails_target_removal
#print axioms Q5.intermediary_possession_is_a_third_case
#print axioms cycle_path_at_false
#print axioms cycle_valuation_countermodel
#print axioms edges_alone_do_not_entail_right
#print axioms generated_has_basis

end WaslFasl.PriorTwo

-- قبلي ٢، مراجعة التأسيس والنقل المتفرع

namespace WaslFasl.PreliminariesTwoAudit

-- قبلي 2 ت ن 0B4C26E2، المبرهنة 4 07933935، والمبرهنة 7 #02599.
-- `attributed` tracks the justificatory source in the stated direction.
-- It is stronger than a claim that the result has a right by some route.
theorem absent_source_precludes_attribution {sourceRight attributed : Prop}
    (requiresSource : attributed → sourceRight) (absent : ¬ sourceRight) : ¬ attributed :=
  fun transferred => absent (requiresSource transferred)

-- المبرهنة 3 #02539. The complementary meanings of N and A ensure that
-- there is no judgmental gap of the form ¬N ∧ ¬¬N. They do not supply a choice.
theorem no_gap_between_complementary_statuses (transferred : Prop) :
    ¬ (¬ transferred ∧ ¬ ¬ transferred) :=
  fun absent => absent.2 absent.1

theorem complementary_statuses_have_double_negated_disjunction (transferred : Prop) :
    ¬ ¬ (transferred ∨ ¬ transferred) := by
  intro noStatus
  have notTransferred : ¬ transferred := fun transferredRight => noStatus (Or.inl transferredRight)
  exact noStatus (Or.inr notTransferred)

-- المبرهنة 5 14CA81E0 and المبرهنة 6 15894243. These two constraints
-- formalize `إذا ثبت حق المقدمة انتقل إلى النتيجة` and local source dependence.
def ConditionalTransfers {Node : Type} (link : Node → Node → Prop)
    (right : Node → Prop) : Prop :=
  ∀ source target, link source target → (right source ↔ right target)

theorem pure_links_do_not_entail_any_right {Node : Type} (link : Node → Node → Prop)
    (target : Node) :
    ¬ (∀ right, ConditionalTransfers link right → right target) := by
  intro impliesRight
  have emptyAdmissible : ConditionalTransfers link (fun _ => False) :=
    fun _ _ _ => Iff.rfl
  exact impliesRight (fun _ => False) emptyAdmissible

-- الاعتراض أو #02745 envisages genuinely joint dependence, which becomes
-- conditional on every source of each rule, including at least one source.
def ConditionalMultipleSources {Node Rule : Type} (source : Rule → Node → Prop)
    (target : Rule → Node) (right : Node → Prop) : Prop :=
  ∀ rule, (∀ previous, source rule previous → right previous) ↔ right (target rule)

theorem joint_links_do_not_entail_any_right {Node Rule : Type} (source : Rule → Node → Prop)
    (target : Rule → Node) (hasSource : ∀ rule, ∃ previous, source rule previous) (node : Node) :
    ¬ (∀ right, ConditionalMultipleSources source target right → right node) := by
  intro impliesRight
  apply impliesRight (fun _ => False)
  intro rule
  constructor
  · intro allSources
    obtain ⟨previous, isSource⟩ := hasSource rule
    exact allSources previous isSource
  · intro impossible
    exact False.elim impossible

/-- Each rule uses all of its sources jointly. An independent right enters
    through a ground, and never through a source-free transfer. -/
inductive JointDerivation {Node Rule : Type} (ground : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) : Node → Prop where
  | grounded {node} : ground node → JointDerivation ground source target node
  | transferred (rule : Rule) :
      (∀ node, source rule node → JointDerivation ground source target node) →
        JointDerivation ground source target (target rule)

def JointConsequence {Node Rule : Type} (ground : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) (node : Node) : Prop :=
  ∀ right : Node → Prop,
    (∀ item, ground item → right item) →
    (∀ rule, (∀ input, source rule input → right input) → right (target rule)) →
    right node

theorem joint_consequence_iff_derivation {Node Rule : Type} {ground : Node → Prop}
    {source : Rule → Node → Prop} {target : Rule → Node} {node : Node} :
    JointConsequence ground source target node ↔ JointDerivation ground source target node := by
  constructor
  · intro consequence
    exact consequence (JointDerivation ground source target)
      (fun _ basis => .grounded basis) (fun rule premises => .transferred rule premises)
  · intro derivation right needGround closed
    induction derivation with
    | grounded basis => exact needGround _ basis
    | transferred rule _ inherited => exact closed rule inherited

-- مبرهنة 8 7CA6D1D7 requires a stronger bridge than mere local dependence.
-- The conclusion below records the impossibility of entailing the intended
-- basis claim from the explicit conditional transfers and an actual right.
def earlierTransfer (source target : Nat) : Prop := source = target + 1

def NonTransferredRight {Node : Type} (link : Node → Node → Prop) (right : Node → Prop)
    (target : Node) : Prop := right target ∧ (∀ previous, ¬ link previous target)

theorem local_transfer_does_not_force_a_basis :
    ¬ (∀ right, ConditionalTransfers earlierTransfer right → right 0 →
      ∃ node, NonTransferredRight earlierTransfer right node) := by
  intro genesis
  have allAdmissible : ConditionalTransfers earlierTransfer (fun _ => True) :=
    fun _ _ _ => Iff.rfl
  obtain ⟨node, _, noTransfer⟩ := genesis (fun _ => True) allAdmissible True.intro
  exact noTransfer (node + 1) rfl

-- d00433–d00437 affirm a direct witness whose warrant has no transfer source
-- in the stated proof. d02631 and d02745 allow a result with several sources.
-- `PresentedWarrant` is the scope where full justification is supplied by an
-- inductive proof object, rather than inferred from the fact of use in a proof.
inductive PresentedWarrant {Node : Type} (right : Node → Prop) (link : Node → Node → Prop) :
    Node → Prop where
  | witnessed {node} : right node → (∀ previous, ¬ link previous node) →
      PresentedWarrant right link node
  | transmitted {node} (sources : List Node) :
      (∃ source, source ∈ sources) →
      (∀ source, source ∈ sources → link source node) →
      (∀ source, source ∈ sources → PresentedWarrant right link source) →
      PresentedWarrant right link node

inductive Reaches {Node : Type} (link : Node → Node → Prop) : Node → Node → Prop where
  | same {node} : Reaches link node node
  | along {root middle node} : Reaches link root middle → link middle node → Reaches link root node

def JointLink {Node Rule : Type} (source : Rule → Node → Prop) (target : Rule → Node)
    (input result : Node) : Prop :=
  ∃ rule, source rule input ∧ target rule = result

theorem joint_consequence_has_reaching_ground {Node Rule : Type} {ground : Node → Prop}
    {source : Rule → Node → Prop} {target : Rule → Node} {node : Node}
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    (consequence : JointConsequence ground source target node) :
    ∃ basis, ground basis ∧ Reaches (JointLink source target) basis node := by
  have derivation := joint_consequence_iff_derivation.mp consequence
  clear consequence
  induction derivation with
  | grounded basis => exact ⟨_, basis, .same⟩
  | transferred rule _ inherited =>
    obtain ⟨input, member⟩ := nonemptyTransfer rule
    obtain ⟨basis, independent, path⟩ := inherited input member
    exact ⟨basis, independent, .along path ⟨rule, member, rfl⟩⟩

def twoEarlierSources (rule input : Nat) : Prop := input = rule + 1 ∨ input = rule + 2

theorem acyclic_joint_network_can_have_actual_right_without_basis :
    ∃ right : Nat → Prop,
      right 0 ∧ ConditionalMultipleSources twoEarlierSources id right ∧
      (∀ input output, JointLink twoEarlierSources id input output → output < input) ∧
      ¬ (∃ basis, NonTransferredRight (JointLink twoEarlierSources id) right basis) := by
  refine ⟨fun _ => True, True.intro, fun _ => ⟨fun _ => True.intro, fun _ _ _ => True.intro⟩, ?_, ?_⟩
  · rintro input output ⟨rule, member, same⟩
    change rule = output at same
    subst output
    rcases member with first | second
    · exact first.symm ▸ Nat.lt_succ_self rule
    · exact second.symm ▸ Nat.lt_succ_of_lt (Nat.lt_succ_self rule)
  · rintro ⟨basis, _, independent⟩
    exact independent (basis + 1) ⟨basis, Or.inl rfl, rfl⟩

#print axioms joint_consequence_iff_derivation
#print axioms joint_consequence_has_reaching_ground
#print axioms acyclic_joint_network_can_have_actual_right_without_basis

theorem presented_warrant_has_reaching_basis {Node : Type} {right : Node → Prop}
    {link : Node → Node → Prop} {node : Node} (warrant : PresentedWarrant right link node) :
    ∃ root, NonTransferredRight link right root ∧ Reaches link root node := by
  induction warrant with
  | witnessed actual noSource => exact ⟨_, ⟨actual, noSource⟩, .same⟩
  | transmitted _ nonempty localLink _ previous =>
    obtain ⟨source, member⟩ := nonempty
    obtain ⟨root, independent, path⟩ := previous source member
    exact ⟨root, independent, .along path (localLink source member)⟩

-- The complete explicit source lists supply the division by their two list
-- constructors. Natural-number ranks encode the antecedent order of this
-- completed presentation, rather than a general postulate on right-sourcing.
theorem finite_ranked_sources_have_reaching_basis {Node : Type} (right : Node → Prop)
    (sources : Node → List Node) (rank : Node → Nat)
    (earlier : ∀ source target, source ∈ sources target → rank source < rank target)
    (actualSource : ∀ source target, source ∈ sources target → right target → right source)
    {node : Node} (actual : right node) :
    ∃ root, right root ∧ sources root = [] ∧ Reaches (fun s t => s ∈ sources t) root node := by
  suffices result : ∀ n target, rank target = n → right target →
      ∃ root, right root ∧ sources root = [] ∧ Reaches (fun s t => s ∈ sources t) root target by
    exact result (rank node) node rfl actual
  intro n
  induction n using Nat.strongRecOn with
  | ind n previous =>
    intro target rankEq targetRight
    cases sourceList : sources target with
    | nil => exact ⟨target, targetRight, sourceList, .same⟩
    | cons source others =>
      have member : source ∈ sources target := by
        rw [sourceList]
        exact List.mem_cons_self
      have sourceEarlier : rank source < n := rankEq ▸ earlier source target member
      obtain ⟨root, rootRight, noSources, path⟩ :=
        previous (rank source) sourceEarlier source rfl (actualSource source target member targetRight)
      exact ⟨root, rootRight, noSources, .along path member⟩

-- Definitions ح and ض #02444 #02476. This proof models the comparative as a
-- strict relation, whose reversal explicitly contains the negation at issue.
-- It does not assert that an arbitrary normative relation is comparative.
def StrictlyPrefers {Choice : Type} (allowsAtLeast : Choice → Choice → Prop)
    (first second : Choice) : Prop := allowsAtLeast first second ∧ ¬ allowsAtLeast second first

theorem one_direction_of_strict_comparison {Choice : Type} (allowsAtLeast : Choice → Choice → Prop)
    (first second : Choice) :
    ¬ (StrictlyPrefers allowsAtLeast first second ∧ StrictlyPrefers allowsAtLeast second first) :=
  fun opposed => opposed.1.2 opposed.2.1

def normalRank (_ : Nat) (first second : Bool) : Prop := first = true ∨ second = false

def actualRight (node : Nat) : Prop := StrictlyPrefers (normalRank node) true false

theorem actual_right_each_rank (node : Nat) : actualRight node := by
  refine ⟨Or.inl rfl, ?_⟩
  intro reverse
  cases reverse with
  | inl falseIsTrue => exact nomatch falseIsTrue
  | inr trueIsFalse => exact nomatch trueIsFalse

-- The same network realizes the strictly ranked branch of every actual right,
-- meets local sourcing and propagation, and still does not entail a particular
-- right from its rules alone. Thus both the local premises and the weaker claim
-- of no proof from pure transfer are jointly satisfiable with no basis.
theorem matching_lower_material_without_basis :
    actualRight 0 ∧
      (∀ node, ¬ StrictlyPrefers (normalRank node) false true) ∧
      (∀ source target, earlierTransfer source target → target < source) ∧
      (∀ target, actualRight target →
        (∃ source, earlierTransfer source target ∧ actualRight source) ∨
        NonTransferredRight earlierTransfer actualRight target) ∧
      ConditionalTransfers earlierTransfer actualRight ∧
      (¬ (∀ rights, ConditionalTransfers earlierTransfer rights → rights 0)) ∧
      ¬ ∃ root, NonTransferredRight earlierTransfer actualRight root := by
  refine ⟨actual_right_each_rank 0, ?_, ?_, ?_, ?_, pure_links_do_not_entail_any_right earlierTransfer 0, ?_⟩
  · intro node reverse
    exact one_direction_of_strict_comparison (normalRank node) true false ⟨actual_right_each_rank node, reverse⟩
  · intro source target link
    change source = target + 1 at link
    rw [link]
    exact Nat.lt_succ_self target
  · intro target _
    exact Or.inl ⟨target + 1, rfl, actual_right_each_rank (target + 1)⟩
  · intro source target _
    exact ⟨fun _ => actual_right_each_rank target, fun _ => actual_right_each_rank source⟩
  · rintro ⟨root, _, notTransferred⟩
    exact notTransferred (root + 1) rfl

#print axioms absent_source_precludes_attribution
#print axioms no_gap_between_complementary_statuses
#print axioms complementary_statuses_have_double_negated_disjunction
#print axioms pure_links_do_not_entail_any_right
#print axioms joint_links_do_not_entail_any_right
#print axioms local_transfer_does_not_force_a_basis
#print axioms presented_warrant_has_reaching_basis
#print axioms finite_ranked_sources_have_reaching_basis
#print axioms one_direction_of_strict_comparison
#print axioms matching_lower_material_without_basis

end WaslFasl.PreliminariesTwoAudit

-- قبلي ٣، الإغلاق وشروط الإلزام

/- قبلي 3 — حساب نطاق الشروط الفعلية، وفصل الإغلاق عن حق التسويغ والمطابقة.
   لا يُترجَم استعمال شرطٍ في الاستدلال إلى إثبات صلاحيته المستقلة. -/
namespace PreliminariesThreeAudit

def CoversUse {Judgment Evidence : Type}
    (active : Judgment → Prop) (requires : Judgment → Evidence → Prop)
    (domain : Evidence → Prop) : Prop :=
  ∀ j e, active j → requires j e → domain e

def ActualFootprint {Judgment Evidence : Type}
    (active : Judgment → Prop) (requires : Judgment → Evidence → Prop)
    (e : Evidence) : Prop :=
  ∃ j, active j ∧ requires j e

/-- document:02791–02792, document:02818–02823, document:02928.
    Inclusion in the actual footprint uses occurrence, not normative adequacy. -/
theorem footprint_covers_use {Judgment Evidence : Type}
    (active : Judgment → Prop) (requires : Judgment → Evidence → Prop) :
    CoversUse active requires (ActualFootprint active requires) := by
  intro j e occurring dependency
  exact ⟨j, occurring, dependency⟩

theorem footprint_least {Judgment Evidence : Type}
    {active : Judgment → Prop} {requires : Judgment → Evidence → Prop}
    {domain : Evidence → Prop} (cover : CoversUse active requires domain)
    {e : Evidence} (used : ActualFootprint active requires e) : domain e := by
  obtain ⟨j, occurring, dependency⟩ := used
  exact cover j e occurring dependency

theorem footprint_is_exactly_what_every_cover_retains {Judgment Evidence : Type}
    (active : Judgment → Prop) (requires : Judgment → Evidence → Prop) (e : Evidence) :
    ActualFootprint active requires e ↔
      (∀ domain, CoversUse active requires domain → domain e) := by
  constructor
  · intro used _ cover
    exact footprint_least cover used
  · intro inEveryCover
    exact inEveryCover (ActualFootprint active requires) (footprint_covers_use active requires)

theorem same_actual_use_allows_distinct_formulations :
    ∃ (active : Unit → Prop) (requires : Unit → Bool → Prop) (first second : Bool → Prop),
      CoversUse active requires first ∧ CoversUse active requires second ∧
      ActualFootprint active requires false ∧ first true ∧ ¬ second true := by
  let active : Unit → Prop := fun _ => True
  let requires : Unit → Bool → Prop := fun _ e => e = false
  refine ⟨active, requires, fun _ => True, ActualFootprint active requires,
    fun _ _ _ _ => True.intro, footprint_covers_use active requires,
    ⟨(), True.intro, rfl⟩, True.intro, ?_⟩
  rintro ⟨_, _, impossible⟩
  exact Bool.noConfusion impossible

#print axioms footprint_is_exactly_what_every_cover_retains
#print axioms same_actual_use_allows_distinct_formulations

/-- document:02848–02865. Membership checked in its actual state permits revision. -/
theorem changing_rules_are_compatible_with_footprint_closure :
    ∃ (required : Bool → Unit → Bool → Prop),
        CoversUse (fun _ => True) (required false)
          (ActualFootprint (fun _ => True) (required false)) ∧
        CoversUse (fun _ => True) (required true)
          (ActualFootprint (fun _ => True) (required true)) ∧
        ActualFootprint (fun _ => True) (required true) true ∧
        ¬ ActualFootprint (fun _ => True) (required false) true := by
  refine ⟨fun state _ evidence => evidence = state,
    footprint_covers_use _ _, footprint_covers_use _ _, ⟨(), trivial, rfl⟩, ?_⟩
  rintro ⟨_, _, impossible⟩
  cases impossible

/-- document:02922–02924, document:02949. A covered premise need not have
    evidential calibration, and closure need not make a material conclusion true. -/
theorem closure_does_not_entail_calibration_or_truth :
    ∃ (active : Unit → Prop) (requires : Unit → Unit → Prop)
        (calibrated : Unit → Prop) (matchesWorld : Unit → Prop),
      CoversUse active requires (ActualFootprint active requires) ∧
      active () ∧ requires () () ∧ ¬ calibrated () ∧ ¬ matchesWorld () := by
  refine ⟨fun _ => True, fun _ _ => True, fun _ => False, fun _ => False,
    footprint_covers_use _ _, trivial, trivial, ?_, ?_⟩
  · intro impossible
    exact impossible
  · intro impossible
    exact impossible

/-- document:02871–02875. The same function in the same act and respect
    is required and denied only by the qualified refutation that denies its use. -/
theorem no_refutation_that_denies_its_own_condition {Refutation Uses : Prop}
    (use_for_refutation : Refutation → Uses)
    (denial_in_same_respect : Refutation → ¬ Uses) : ¬ Refutation := by
  intro refutation
  exact denial_in_same_respect refutation (use_for_refutation refutation)

/-- document:02888, document:02913. Self-application of the universal testability
    requirement is warranted only when the premise covers the rule itself. -/
theorem universal_test_does_not_accept_untestable_instance {Claim : Type}
    {accepted testable : Claim → Prop}
    (universal_test : ∀ p, accepted p → testable p) {p : Claim}
    (untestable : ¬ testable p) : ¬ accepted p := by
  intro accepted_rule
  exact untestable (universal_test p accepted_rule)

/-- document:02911–02920. Testability as empirical demarcation is weaker than
    testability as a universal condition on admissible reasoning. -/
theorem demarcation_does_not_require_every_accepted_claim_to_be_testable :
    ∃ (empirical testable accepted : Bool → Prop),
      (∀ p, empirical p → testable p) ∧
      (∃ p, accepted p ∧ ¬ testable p) := by
  refine ⟨fun p => p = true, fun p => p = true, fun _ => True, ?_, ?_⟩
  · intro _ h
    exact h
  · refine ⟨false, trivial, ?_⟩
    intro impossible
    cases impossible

/-- The declared foundational premise is applied to the very right used in the act. -/
theorem appliesDeclaredFoundationToActualBinding {Node : Type} {Binding Right : Prop}
    {originInNetwork : Node → Prop}
    (bindingHasRight : Binding → Right)
    (declaredFoundation : Right → ∃ node, originInNetwork node) :
    Binding → ∃ node, originInNetwork node :=
  fun binding => declaredFoundation (bindingHasRight binding)

/-- A change can block a test without providing independent support for its acceptance. -/
theorem blockingAnObjectionDoesNotEntailWarrant :
    ¬ (∀ blocks hasWarrant : Prop, blocks → hasWarrant) :=
  fun entailment => entailment True False True.intro

#print axioms footprint_covers_use
#print axioms footprint_least
#print axioms changing_rules_are_compatible_with_footprint_closure
#print axioms closure_does_not_entail_calibration_or_truth
#print axioms no_refutation_that_denies_its_own_condition
#print axioms universal_test_does_not_accept_untestable_instance
#print axioms demarcation_does_not_require_every_accepted_claim_to_be_testable
#print axioms appliesDeclaredFoundationToActualBinding
#print axioms blockingAnObjectionDoesNotEntailWarrant

end PreliminariesThreeAudit

-- صدر الباب الأول، التعريفات والقضيتان ناقص ٢ وناقص ١

namespace WaslFasl.ChapterOneFoundations

inductive Polarity where
  | affirmation
  | negation

structure Judgment (Subject Content Respect : Type) where
  subject : Subject
  content : Content
  respect : Respect
  polarity : Polarity

/-- An arbitrary performed predication supplies its own coordinates. The
    operation is on the report in its context and not on its expression in
    isolation. It applies equally to affirmations and denials. -/
theorem arbitrary_judgment_determines_its_coordinates {Subject Content Respect : Type}
    (judgment : Judgment Subject Content Respect) :
    ∃ subject content respect,
      judgment.subject = subject ∧ judgment.content = content ∧ judgment.respect = respect ∧
      (∀ otherSubject otherContent otherRespect,
        judgment.subject = otherSubject → judgment.content = otherContent →
        judgment.respect = otherRespect →
        subject = otherSubject ∧ content = otherContent ∧ respect = otherRespect) := by
  refine ⟨judgment.subject, judgment.content, judgment.respect, rfl, rfl, rfl, ?_⟩
  intro _ _ _ sameSubject sameContent sameRespect
  exact ⟨sameSubject, sameContent, sameRespect⟩

#print axioms arbitrary_judgment_determines_its_coordinates

-- Definition 8. The disjunction concerns the form of a completed judgment.
theorem report_has_either_form {Subject Content Respect : Type}
    (judgment : Judgment Subject Content Respect) :
    judgment.polarity = .affirmation ∨ judgment.polarity = .negation := by
  cases judgment.polarity with
  | affirmation => exact Or.inl rfl
  | negation => exact Or.inr rfl

-- Definition 13. Identity of the taking preserves the coordinates it holds fixed.
theorem same_taking_preserves_respect {Subject Content Respect : Type}
    {first second : Judgment Subject Content Respect} (same : first = second) :
    first.subject = second.subject ∧ first.respect = second.respect := by
  cases same
  exact ⟨rfl, rfl⟩

def Requires (dependent condition : Prop) : Prop := dependent → condition

-- Definition 12. Removal is tested with both propositions in their fixed respect.
theorem withdrawal_test {dependent condition : Prop}
    (requires : Requires dependent condition) : ¬ condition → ¬ dependent :=
  fun removed preserved => removed (requires preserved)

-- The reverse direction of the withdrawal test is constructive when
-- the positive condition already has a proof in each actual case.
theorem withdrawal_and_given_condition {dependent condition : Prop}
    (given : dependent → condition) : Requires dependent condition ∧ (¬ condition → ¬ dependent) :=
  ⟨given, withdrawal_test given⟩

-- Proposition −2. The two links concern the same subject in the same judgment.
theorem appearance_required_for_judgment {Occurs SubjectTaken Appears : Prop}
    (takesSubject : Occurs → SubjectTaken)
    (presenceOfTakenSubject : SubjectTaken → Appears) :
    Requires Occurs Appears ∧ (¬ Appears → ¬ Occurs) :=
  withdrawal_and_given_condition (fun occurs => presenceOfTakenSubject (takesSubject occurs))

-- Proposition −1. Predicate means the matter affirmed or negated, including
-- in a negative judgment. It is not an assumption of an external property.
theorem judgment_requires_subject_and_predicate {Occurs SubjectTaken MatterReported : Prop}
    (subjectOfJudgment : Occurs → SubjectTaken)
    (matterOfJudgment : Occurs → MatterReported) :
    Requires Occurs (SubjectTaken ∧ MatterReported) ∧
      (¬ SubjectTaken → ¬ Occurs) ∧ (¬ MatterReported → ¬ Occurs) :=
  ⟨fun occurs => ⟨subjectOfJudgment occurs, matterOfJudgment occurs⟩,
    withdrawal_test subjectOfJudgment, withdrawal_test matterOfJudgment⟩

-- Mere readiness for a judgment does not assert that a judgment is made.
theorem readiness_does_not_entail_report :
    ¬ (∀ ready reported : Prop, ready → reported) :=
  fun alleged => alleged True False True.intro

-- A pair may bear the constitutive relation in the same temporal state.
theorem dependence_allows_simultaneity :
    ∃ (condition dependent : Nat → Prop) (time : Nat),
      (∀ t, Requires (dependent t) (condition t)) ∧ condition time ∧ dependent time :=
  ⟨fun t => t = 0, fun t => t = 0, 0, fun _ present => present, rfl, rfl⟩

#print axioms report_has_either_form
#print axioms same_taking_preserves_respect
#print axioms withdrawal_test
#print axioms withdrawal_and_given_condition
#print axioms appearance_required_for_judgment
#print axioms judgment_requires_subject_and_predicate
#print axioms readiness_does_not_entail_report
#print axioms dependence_allows_simultaneity

end WaslFasl.ChapterOneFoundations

-- السبق الرتبي والتوقف

namespace WaslFasl.RankDependence

inductive Claim where
  | commonGround
  | existence
  | specification

-- A common ground can support two distinct claims without ordering them.
def Prior : Claim → Claim → Prop
  | .commonGround, .existence => True
  | .commonGround, .specification => True
  | _, _ => False

theorem prior_irreflexive (a : Claim) : ¬ Prior a a := by
  cases a <;> intro h <;> exact h

theorem prior_transitive (a b c : Claim) :
    Prior a b → Prior b c → Prior a c := by
  intro hab hbc
  cases a <;> cases b <;> cases c <;>
    first | exact False.elim hab | exact False.elim hbc

theorem joint_support_with_no_order_between_claims :
    Prior .commonGround .existence ∧ Prior .commonGround .specification ∧
    ¬ Prior .existence .specification ∧ ¬ Prior .specification .existence :=
  ⟨True.intro, True.intro, id, id⟩

#print axioms prior_irreflexive
#print axioms prior_transitive
#print axioms joint_support_with_no_order_between_claims

end WaslFasl.RankDependence

-- الشرطية والكفاية في القضية ٢٠

namespace WaslFasl.NecessaryCondition

def Entails {Case : Type} (antecedent consequent : Case → Prop) : Prop :=
  ∀ c, antecedent c → consequent c

theorem withdrawal {Case : Type} {condition conditioned : Case → Prop}
    (necessity : Entails conditioned condition) (c : Case) :
    ¬ condition c → ¬ conditioned c :=
  fun absent holds => absent (necessity c holds)

theorem necessity_does_not_supply_sufficiency :
    ∃ condition conditioned : Bool → Prop,
      Entails conditioned condition ∧ ¬ Entails condition conditioned := by
  refine ⟨fun _ => True, fun c => c = true, ?_, ?_⟩
  · intro _ _
    exact True.intro
  · intro converse
    exact Bool.noConfusion (converse false True.intro)

theorem necessity_is_compatible_with_sufficiency :
    ∃ condition conditioned : Bool → Prop,
      Entails conditioned condition ∧ Entails condition conditioned := by
  refine ⟨fun c => c = true, fun c => true = c, ?_, ?_⟩
  · intro _ holds
    exact holds.symm
  · intro _ holds
    exact holds.symm

#print axioms withdrawal
#print axioms necessity_does_not_supply_sufficiency
#print axioms necessity_is_compatible_with_sufficiency

end WaslFasl.NecessaryCondition

-- ملازمات القضايا والوصول اللاحقة

namespace WaslFasl.LaterInferences

namespace W28

def NecessaryAt {Case : Type} (accessible : Case → Case → Prop) (fact : Case → Prop)
    (current : Case) : Prop :=
  ∀ other, accessible current other → fact other

def PossibleAt {Case : Type} (accessible : Case → Case → Prop) (fact : Case → Prop)
    (current : Case) : Prop :=
  ∃ other, accessible current other ∧ fact other

-- الوصل 28 steps 25–29 40CD223B and 71F72C1D. The positive result supported
-- after rejecting a necessary contrary in a modality containing the actual case.
theorem actual_excludes_necessary_opposite {Case : Type} (accessible : Case → Case → Prop)
    (fact : Case → Prop) {current : Case} (reflexiveHere : accessible current current)
    (actual : fact current) : ¬ NecessaryAt accessible (fun c => ¬ fact c) current :=
  fun necessary => necessary current reflexiveHere actual

def alwaysAccessible (_ _ : Bool) : Prop := True
def presentAt (case : Bool) : Prop := case = true

-- Steps 30 and 36 270F3BE8 and 7586A869. The scope and attribution stay fixed,
-- while alternatives differ only in whether the given predication obtains.
theorem possible_opposite_compatible_with_noncontradiction :
    presentAt true ∧ PossibleAt alwaysAccessible (fun c => ¬ presentAt c) true ∧
      (∀ c, ¬ (presentAt c ∧ ¬ presentAt c)) ∧
      (∀ c, presentAt c ∨ ¬ presentAt c) := by
  refine ⟨rfl, ⟨false, True.intro, ?_⟩, ?_, ?_⟩
  · intro opposite
    exact nomatch opposite
  · rintro _ ⟨positive, negative⟩
    exact negative positive
  · intro c
    cases c with
    | false => exact Or.inr (fun positive => nomatch positive)
    | true => exact Or.inl rfl

end W28

namespace W22W33

-- الوصل 22 ت12* 320148D2 and steps 58, 64 and 85. An index names a distinct
-- occurrence, while its Bool value denotes a type. Indices model extension of
-- an arbitrary finite prefix, without assuming actual coexistence of all tokens.
def typeAt : Nat → Bool
  | 0 => false
  | n + 1 => !typeAt n

theorem next_has_different_type (n : Nat) : typeAt (n + 1) ≠ typeAt n := by
  change (!typeAt n) ≠ typeAt n
  cases typeAt n <;> intro same <;> exact nomatch same

theorem continued_succession : ∀ n, ∃ later, n < later ∧ typeAt later ≠ typeAt n :=
  fun n => ⟨n + 1, Nat.lt_succ_self n, next_has_different_type n⟩

theorem only_two_types (n : Nat) : typeAt n = typeAt 0 ∨ typeAt n = typeAt 1 := by
  cases typeAt n with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

-- الوصل 33 step 93 01C8FE31 and final caveat 4D667408 quantify over distinct types.
-- Ongoing succession, even with a change at each step, supplies no such width.
theorem continued_succession_does_not_supply_novel_types :
    ¬ ∀ n, ∃ later, n < later ∧ (∀ previous, previous ≤ n → typeAt later ≠ typeAt previous) := by
  intro novelAfterEveryPrefix
  obtain ⟨later, _, novel⟩ := novelAfterEveryPrefix 1
  cases only_two_types later with
  | inl repeatsFalse => exact novel 0 (Nat.zero_le 1) repeatsFalse
  | inr repeatsTrue => exact novel 1 (Nat.le_refl 1) repeatsTrue

end W22W33

namespace Q23

-- القضية 23 القسم الثاني ت14 0598C095 and step 33 4A858B65. Mention of the
-- target predicate in a major conditional differs from assuming its existential
-- instantiation. The implication is a benchmark for the form of the objection.
theorem existential_bridge {Object : Type} (middle target : Object → Prop)
    (minor : ∃ x, middle x) (major : ∀ x, middle x → target x) : ∃ x, target x := by
  obtain ⟨x, differentEvidence⟩ := minor
  exact ⟨x, major x differentEvidence⟩

theorem major_does_not_already_assert_conclusion :
    ∃ middle target : Unit → Prop,
      (∀ x, middle x → target x) ∧ ¬ (∃ x, target x) :=
  ⟨fun _ => False, fun _ => False, fun _ hypothetical => hypothetical, by
    rintro ⟨_, actual⟩
    exact actual⟩

theorem minor_does_not_already_assert_conclusion :
    ∃ middle target : Unit → Prop, (∃ x, middle x) ∧ ¬ (∃ x, target x) :=
  ⟨fun _ => True, fun _ => False, ⟨(), True.intro⟩, by
    rintro ⟨_, actual⟩
    exact actual⟩

-- اعتراض ك 3BBDD0EE. Soundness does not identify truth with establishment
-- in a proof system. The finite fragment here challenges that general inference.
inductive Observation : Bool → Prop where
  | recorded : Observation true

def Actual (_ : Bool) : Prop := True

theorem observation_sound {item : Bool} (_ : Observation item) : Actual item := True.intro

theorem truth_can_exceed_recorded_derivability :
    ∃ item, Actual item ∧ ¬ Observation item :=
  ⟨false, True.intro, fun impossible => nomatch impossible⟩

end Q23

#print axioms W28.actual_excludes_necessary_opposite
#print axioms W28.possible_opposite_compatible_with_noncontradiction
#print axioms W22W33.continued_succession
#print axioms W22W33.only_two_types
#print axioms W22W33.continued_succession_does_not_supply_novel_types
#print axioms Q23.existential_bridge
#print axioms Q23.major_does_not_already_assert_conclusion
#print axioms Q23.minor_does_not_already_assert_conclusion
#print axioms Q23.observation_sound
#print axioms Q23.truth_can_exceed_recorded_derivability

end WaslFasl.LaterInferences

-- الإلزام الحادي عشر

namespace WaslFasl.AnnexEleven

-- إلزام 11 04F7767A treats W as a nullary propositional symbol. Option.none
-- is reserved for W. Existing symbols are represented by Option.some.
inductive Formula (Atom : Type) where
  | atom : Option Atom → Formula Atom
  | bottom : Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | disj : Formula Atom → Formula Atom → Formula Atom
  | implies : Formula Atom → Formula Atom → Formula Atom

variable {Atom : Type}

def revelation : Formula Atom := .atom none

def Eval (valuation : Option Atom → Prop) : Formula Atom → Prop
  | .atom atom => valuation atom
  | .bottom => False
  | .conj P Q => Eval valuation P ∧ Eval valuation Q
  | .disj P Q => Eval valuation P ∨ Eval valuation Q
  | .implies P Q => Eval valuation P → Eval valuation Q

def WFree : Formula Atom → Prop
  | .atom none => False
  | .atom (some _) => True
  | .bottom => True
  | .conj P Q | .disj P Q | .implies P Q => WFree P ∧ WFree Q

def expansion (original : Atom → Prop) (WValue : Prop) : Option Atom → Prop
  | none => WValue
  | some atom => original atom

-- 1978157D through 1B066736 and 2396941A through 03E40F36. A W-free
-- formula has invariant truth under changing only W's interpretation.
theorem eval_stable_on_w_free (original : Atom → Prop) (first second : Prop)
    (formula : Formula Atom) (free : WFree formula) :
    Eval (expansion original first) formula ↔ Eval (expansion original second) formula := by
  induction formula with
  | atom symbol =>
    cases symbol with
    | none => exact False.elim free
    | some _ => exact Iff.rfl
  | bottom => exact Iff.rfl
  | conj _ _ left right =>
    exact ⟨fun evidence => ⟨(left free.1).mp evidence.1, (right free.2).mp evidence.2⟩,
      fun evidence => ⟨(left free.1).mpr evidence.1, (right free.2).mpr evidence.2⟩⟩
  | disj _ _ left right =>
    exact ⟨Or.imp (left free.1).mp (right free.2).mp,
      Or.imp (left free.1).mpr (right free.2).mpr⟩
  | implies _ _ left right =>
    exact ⟨fun implication evidence => (right free.2).mp (implication ((left free.1).mpr evidence)),
      fun implication evidence => (right free.2).mpr (implication ((left free.1).mp evidence))⟩

abbrev Theory (Atom : Type) := Formula Atom → Prop

def Models (valuation : Option Atom → Prop) (Γ : Theory Atom) : Prop :=
  ∀ formula, Γ formula → Eval valuation formula

def Entails (Γ : Theory Atom) (formula : Formula Atom) : Prop :=
  ∀ valuation, Models valuation Γ → Eval valuation formula

theorem two_expansions {Γ : Theory Atom} (original : Atom → Prop) (initial : Prop)
    (satisfies : Models (expansion original initial) Γ) (free : ∀ formula, Γ formula → WFree formula) :
    Models (expansion original True) Γ ∧ Models (expansion original False) Γ :=
  ⟨fun formula member => (eval_stable_on_w_free original initial True formula (free formula member)).mp
      (satisfies formula member),
    fun formula member => (eval_stable_on_w_free original initial False formula (free formula member)).mp
      (satisfies formula member)⟩

theorem fresh_atom_not_entailed {Γ : Theory Atom} (original : Atom → Prop) (initial : Prop)
    (satisfies : Models (expansion original initial) Γ) (free : ∀ formula, Γ formula → WFree formula) :
    ¬ Entails Γ revelation :=
  fun entails => entails (expansion original False) (two_expansions original initial satisfies free).2

def Adjunction (Γ : Theory Atom) (extra : Formula Atom) : Theory Atom :=
  fun formula => formula = extra ∨ Γ formula

-- Implication introduction and elimination suffice for single cut. The
-- calculus additionally supplies the propositional connectives used above.
inductive Proves : Theory Atom → Formula Atom → Prop where
  | premise {Γ : Theory Atom} {P : Formula Atom} : Γ P → Proves Γ P
  | falsum {Γ : Theory Atom} {P : Formula Atom} : Proves Γ .bottom → Proves Γ P
  | conj_intro {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ P → Proves Γ Q → Proves Γ (.conj P Q)
  | conj_left {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ (.conj P Q) → Proves Γ P
  | conj_right {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ (.conj P Q) → Proves Γ Q
  | disj_left {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ P → Proves Γ (.disj P Q)
  | disj_right {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ Q → Proves Γ (.disj P Q)
  | disj_cases {Γ : Theory Atom} {P Q R : Formula Atom} : Proves Γ (.disj P Q) →
      Proves (Adjunction Γ P) R → Proves (Adjunction Γ Q) R → Proves Γ R
  | implies_intro {Γ : Theory Atom} {P Q : Formula Atom} :
      Proves (Adjunction Γ P) Q → Proves Γ (.implies P Q)
  | implies_elim {Γ : Theory Atom} {P Q : Formula Atom} :
      Proves Γ (.implies P Q) → Proves Γ P → Proves Γ Q

theorem extend_model {Γ : Theory Atom} {P : Formula Atom} {valuation : Option Atom → Prop}
    (model : Models valuation Γ) (extra : Eval valuation P) : Models valuation (Adjunction Γ P) := by
  intro formula present
  cases present with
  | inl same => exact same ▸ extra
  | inr original => exact model formula original

theorem sound {Γ : Theory Atom} {P : Formula Atom} (proof : Proves Γ P) : Entails Γ P := by
  intro valuation model
  induction proof with
  | premise premise => exact model _ premise
  | falsum _ impossible => exact False.elim (impossible model)
  | conj_intro _ _ left right => exact ⟨left model, right model⟩
  | conj_left _ pair => exact (pair model).1
  | conj_right _ pair => exact (pair model).2
  | disj_left _ present => exact Or.inl (present model)
  | disj_right _ present => exact Or.inr (present model)
  | disj_cases _ _ _ alternative left right =>
    exact Or.elim (alternative model) (fun lp => left (extend_model model lp))
      (fun rp => right (extend_model model rp))
  | implies_intro _ implication =>
    exact fun input => implication (extend_model model input)
  | implies_elim _ _ implication input => exact implication model (input model)

-- 25443BD6 to 250E39F6. Semantic countermodels exclude derivation by
-- soundness, whose direction is derivability to entailment.
theorem countermodel_excludes_derivation {Γ : Theory Atom} {P : Formula Atom}
    (valuation : Option Atom → Prop) (model : Models valuation Γ) (denies : ¬ Eval valuation P) :
    ¬ Proves Γ P :=
  fun proof => denies (sound proof valuation model)

theorem fresh_atom_not_derivable {Γ : Theory Atom} (original : Atom → Prop) (initial : Prop)
    (satisfies : Models (expansion original initial) Γ) (free : ∀ formula, Γ formula → WFree formula) :
    ¬ Proves Γ revelation :=
  fun proof => fresh_atom_not_entailed original initial satisfies free (sound proof)

theorem cut {Γ : Theory Atom} {C W : Formula Atom} (bridge : Proves Γ C)
    (usesBridge : Proves (Adjunction Γ C) W) : Proves Γ W :=
  .implies_elim (.implies_intro usesBridge) bridge

-- 1DA0AF00 3866432E 462C0DAF 2315C17A 14AC2310. The relevant premise is
-- that the bridge suffices with Γ to derive W. Occurrence of the symbol alone is insufficient.
theorem productive_bridge_not_derivable {Γ : Theory Atom} {C W : Formula Atom}
    (notW : ¬ Proves Γ W) (usesBridge : Proves (Adjunction Γ C) W) : ¬ Proves Γ C :=
  fun proof => notW (cut proof usesBridge)

theorem productive_bridge_refuted_in_w_countermodel {Γ : Theory Atom} {C W : Formula Atom}
    (valuation : Option Atom → Prop) (model : Models valuation Γ) (deniesW : ¬ Eval valuation W)
    (usesBridge : Proves (Adjunction Γ C) W) : ¬ Eval valuation C :=
  fun present => deniesW (sound usesBridge valuation (extend_model model present))

theorem w_occurrence_compatible_with_derivability (Γ : Theory Atom) :
    Proves Γ (.implies revelation revelation) ∧ ¬ WFree (.implies (revelation : Formula Atom) revelation) :=
  ⟨.implies_intro (.premise (Or.inl rfl)), fun free => free.1⟩

def TheoryUnion (Γ additional : Theory Atom) : Theory Atom :=
  fun formula => Γ formula ∨ additional formula

-- اعتراض 3 36141490. Joint production justifies the collective claim, with
-- no requirement that a particular addition already suffice in isolation.
theorem jointly_productive_additions_not_all_derivable {Γ additional : Theory Atom} {W : Formula Atom}
    (valuation : Option Atom → Prop) (model : Models valuation Γ) (deniesW : ¬ Eval valuation W)
    (usesAdditions : Proves (TheoryUnion Γ additional) W) : ¬ (∀ C, additional C → Proves Γ C) := by
  intro allAvailable
  apply deniesW
  apply sound usesAdditions valuation
  intro formula member
  cases member with
  | inl original => exact model formula original
  | inr added => exact sound (allAvailable formula added) valuation model

-- المبرهنة 3 269EAD3C. The augmented context itself must admit the model.
theorem add_w_free_norm {Γ : Theory Atom} {N : Formula Atom} (original : Atom → Prop)
    (initial : Prop) (satisfies : Models (expansion original initial) (Adjunction Γ N))
    (freeΓ : ∀ formula, Γ formula → WFree formula) (freeN : WFree N) :
    ¬ Proves (Adjunction Γ N) revelation := by
  apply fresh_atom_not_derivable original initial satisfies
  intro formula member
  cases member with
  | inl equal => exact equal ▸ freeN
  | inr original => exact freeΓ formula original

-- 5E8D33AE. The existence of an instance differs from its fixed designation.
theorem existential_does_not_identify_designated_report :
    ∃ claim : Bool → Prop, (∃ report, claim report) ∧ ¬ claim false :=
  ⟨fun report => report = true, ⟨true, rfl⟩, fun impossible => nomatch impossible⟩

#print axioms eval_stable_on_w_free
#print axioms two_expansions
#print axioms sound
#print axioms countermodel_excludes_derivation
#print axioms fresh_atom_not_derivable
#print axioms cut
#print axioms productive_bridge_not_derivable
#print axioms productive_bridge_refuted_in_w_countermodel
#print axioms w_occurrence_compatible_with_derivability
#print axioms jointly_productive_additions_not_all_derivable
#print axioms add_w_free_norm
#print axioms existential_does_not_identify_designated_report

end WaslFasl.AnnexEleven
namespace WaslFasl.ObjectionReview

-- 515BD782 746DDD54. A failed external match leaves the reported structure intact.
theorem structural_parts_persist_under_external_failure
    {Occurs SubjectTaken Reported Corresponds : Prop}
    (takesSubject : Occurs → SubjectTaken) (hasContent : Occurs → Reported)
    (failedReport : Occurs ∧ ¬ Corresponds) :
    SubjectTaken ∧ Reported ∧ ¬ Corresponds :=
  ⟨takesSubject failedReport.1, hasContent failedReport.1, failedReport.2⟩

-- 36E34D42. A prohibition concerns admissibility, independently of occurrence.
theorem absent_transfer_does_not_entail_prohibition :
    ¬ (∀ (Occurs Accepted Forbidden : Prop),
      (Accepted → Occurs) → (Forbidden → ¬ Accepted) → ¬ Occurs → Forbidden) := by
  intro entailment
  have acceptedRequiresOccurrence : False → False := fun accepted => accepted
  have prohibitionExcludesAcceptance : False → ¬ False :=
    fun forbidden => False.elim forbidden
  exact entailment False False False acceptedRequiresOccurrence
    prohibitionExcludesAcceptance (fun absent => absent)

#print axioms structural_parts_persist_under_external_failure
#print axioms absent_transfer_does_not_entail_prohibition

end WaslFasl.ObjectionReview

namespace WaslFasl.PreliminariesMinusOneAudit

-- ق2 2C47CBBF and 32DA3B3B. The full schema recovers and follows from
-- arbitrary double-negation elimination, with no witness selector supplied.
theorem q2_for_arbitrary_resources_iff_double_negation_elimination :
    (∀ (Resource : Type) (domain predicate : Resource → Prop),
      (¬ ∃ resource, domain resource ∧ ¬ predicate resource) →
        ∀ resource, domain resource → predicate resource) ↔
    (∀ proposition : Prop, ¬ ¬ proposition → proposition) := by
  constructor
  · intro general proposition doubleNegation
    apply PriorMinusOne.q2_implies_double_negation_elimination
      (fun predicate => general Unit (fun _ => True) predicate) proposition doubleNegation
  · intro eliminate Resource domain predicate noFailure resource member
    exact eliminate (predicate resource)
      (PriorMinusOne.no_failure_yields_pointwise_double_negation
        domain predicate noFailure resource member)

#print axioms q2_for_arbitrary_resources_iff_double_negation_elimination

end WaslFasl.PreliminariesMinusOneAudit

namespace WaslFasl.PriorMinusOneModels

-- القضية صفر 5 080587D7 and ق2 1E24DB58. Noncontradiction is forced
-- at every world, and the same model distinguishes absent from refuted.
theorem q2_countermodel_preserves_noncontradiction :
    (∀ (predicate : World → Prop) (world : World),
      ForcedNegation (fun point => predicate point ∧ ForcedNegation predicate point) world) ∧
    ForcedNegation (FailureAt singletonTruth) .root ∧
    ¬ UniversalAt singletonTruth .root ∧
    ¬ ForcedNegation (UniversalAt singletonTruth) .root := by
  refine ⟨?_, q2_countermodel.1, q2_countermodel.2, ?_⟩
  · intro predicate world point _ conflict
    exact conflict.2 point (extends_reflexive point) conflict.1
  · intro refutedUniversal
    apply refutedUniversal .left (Or.inl rfl)
    exact fun _ => Or.inl rfl

#print axioms q2_countermodel_preserves_noncontradiction

end WaslFasl.PriorMinusOneModels

namespace WaslFasl.PreliminariesZeroAudit

/-- 01105, 01121, 01155 and 01299. The two interpretations have identical
content, local status, individual and joint admission, and positive events.
Even status variation at a fixed content does not decide the existence of a
ruling about warrant transfer. -/
theorem identical_epistemic_rules_apart_from_transfer_can_disagree_on_ruling :
    ∃ silent blocked : Rules,
      DifferentiatingAdmission silent ∧ DifferentiatingAdmission blocked ∧
      (∀ state, ∃ first second, silent.status first state ≠ silent.status second state) ∧
      silent.content = blocked.content ∧ silent.status = blocked.status ∧
      silent.admission = blocked.admission ∧ silent.jointAdmission = blocked.jointAdmission ∧
      silent.positiveEvent = blocked.positiveEvent ∧
      ¬ AssignedRuling silent ∧ AssignedRuling blocked := by
  have silentAdmission := differentiated_admission_without_transfer
  have blockedAdmission : DifferentiatingAdmission Blocked := silentAdmission.1
  refine ⟨Silent, Blocked, silentAdmission.1, blockedAdmission, ?_, rfl, rfl, rfl, rfl, rfl,
    silentAdmission.2, prohibition_is_a_ruling_and_silence_is_not.1⟩
  intro state
  exact ⟨true, false, silentAdmission.1.2.2.1 state⟩

#print axioms identical_epistemic_rules_apart_from_transfer_can_disagree_on_ruling

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesTwoAudit

-- المبرهنة 8، الخطوات 2–7. Excluding a basis gives the double negation of
-- finding a source at an actual, reachable right, even if source edges branch.
theorem basis_absence_gives_double_negated_source {Node : Type} {right : Node → Prop}
    {link : Node → Node → Prop} {node target : Node}
    (actual : right node) (reachesTarget : Reaches link node target)
    (noBasis : ¬ ∃ root, NonTransferredRight link right root ∧ Reaches link root target) :
    ¬ ¬ (∃ source, link source node) := by
  intro noSource
  have hasNoSource : ∀ source, ¬ link source node :=
    fun source isSource => noSource ⟨source, isSource⟩
  exact noBasis ⟨node, ⟨actual, hasNoSource⟩, reachesTarget⟩

-- A distinct sufficient route requires the accessibility of actual source
-- dependence and an exhaustive local witness division. Neither finite lists
-- nor an integer rank bound are required in this proof.
theorem accessible_sources_have_reaching_basis {Node : Type} {right : Node → Prop}
    {link : Node → Node → Prop}
    (requiresActual : ∀ source target, link source target → right target → right source)
    (divide : ∀ target, right target → (∀ source, ¬ link source target) ∨
      (∃ source, link source target)) {node : Node}
    (accessible : Acc link node) (actual : right node) :
    ∃ root, NonTransferredRight link right root ∧ Reaches link root node := by
  induction accessible with
  | intro target _ priorCases =>
    rcases divide target actual with noSource | ⟨source, isSource⟩
    · exact ⟨target, ⟨actual, noSource⟩, .same⟩
    · obtain ⟨root, independent, path⟩ :=
        priorCases source isSource (requiresActual source target isSource actual)
      exact ⟨root, independent, .along path isSource⟩

-- Strict precedence and a known source at every node coexist with a failure
-- of accessibility, so the second route's premise is substantive.
theorem regress_sources_are_not_accessible (node : Nat) : ¬ Acc earlierTransfer node := by
  intro accessible
  induction accessible with
  | intro target _ priorCases => exact priorCases (target + 1) rfl

#print axioms basis_absence_gives_double_negated_source
#print axioms accessible_sources_have_reaching_basis
#print axioms regress_sources_are_not_accessible

end WaslFasl.PreliminariesTwoAudit

namespace WaslFasl.PreliminariesThreeRevision

-- قبلي 3، القسم الرابع 18–22. A necessary condition can have a source
-- distinct from the source of the warrant. That condition must still hold.
theorem independent_warrant_does_not_waive_testability
    {Warranted Testable IndependentGround : Prop}
    (requiresTestability : Warranted → Testable)
    (warrantFromGround : IndependentGround → Warranted)
    (ground : IndependentGround) : Warranted ∧ Testable := by
  have warrant := warrantFromGround ground
  exact ⟨warrant, requiresTestability warrant⟩

-- قبلي 3، القسم الرابع 5–9. Using a function in the refutation does
-- rule out denying it in that act. A different conjunct needs its own proof.
theorem denial_of_conjunction_at_a_preserved_conjunct
    {UsedFunction FurtherClaim : Prop} (actualUse : UsedFunction) :
    (¬ (UsedFunction ∧ FurtherClaim)) ↔ ¬ FurtherClaim := by
  constructor
  · intro denial further
    exact denial ⟨actualUse, further⟩
  · intro denial both
    exact denial both.2

#print axioms independent_warrant_does_not_waive_testability
#print axioms denial_of_conjunction_at_a_preserved_conjunct

end WaslFasl.PreliminariesThreeRevision

namespace WaslFasl.ChapterOneFoundations

-- T12 and proposition −2, step 17. Withdrawal proves double negation of
-- the condition at a realized occurrence; the positive link has its own proof.
theorem withdrawal_at_occurrence {Occurs Condition : Prop}
    (withdraws : ¬ Condition → ¬ Occurs) (actual : Occurs) : ¬ ¬ Condition :=
  fun absent => withdraws absent actual

-- A single model preserves the positive link in every case, has a readiness
-- case without a report, and has a report and readiness in a single state.
theorem appearance_with_or_without_report :
    ∃ (appearance report : Bool → Prop),
      (∀ site, report site → appearance site) ∧
      (appearance false ∧ ¬ report false) ∧
      (appearance true ∧ report true) := by
  exact ⟨fun _ => True, fun site => site = true, fun _ _ => True.intro,
    ⟨True.intro, fun impossible => nomatch impossible⟩, ⟨True.intro, rfl⟩⟩

-- Definition 12, steps 12 and 13. A conjunct and its whole can begin
-- at the same time. The whole still loses its first conjunct if it is removed.
theorem constituent_and_whole_can_begin_together :
    ∃ (first other compound : Nat → Prop) (onset : Nat),
      (∀ time, compound time ↔ first time ∧ other time) ∧
      (first onset ∧ other onset ∧ compound onset) ∧
      (∀ time, time < onset → ¬ first time ∧ ¬ compound time) := by
  let first : Nat → Prop := fun time => time = 1
  let other : Nat → Prop := fun _ => True
  let compound : Nat → Prop := fun time => first time ∧ other time
  refine ⟨first, other, compound, 1, fun _ => Iff.rfl,
    ⟨rfl, True.intro, rfl, True.intro⟩, ?_⟩
  intro time previous
  have absent : ¬ first time := fun same => Nat.ne_of_lt previous same
  exact ⟨absent, fun holds => absent holds.1⟩

-- Proposition −1, steps 20 and 28. The intersection of the two positive
-- coordinates and the three withdrawal tests all apply to the same report.
theorem joint_constituents_of_same_report {Case : Type}
    (occurs subjectTaken matterReported : Case → Prop)
    (subjectOf : ∀ sameCase, occurs sameCase → subjectTaken sameCase)
    (matterOf : ∀ sameCase, occurs sameCase → matterReported sameCase) :
    ∀ sameCase,
      Requires (occurs sameCase) (subjectTaken sameCase ∧ matterReported sameCase) ∧
      (¬ (subjectTaken sameCase ∧ matterReported sameCase) → ¬ occurs sameCase) ∧
      (¬ subjectTaken sameCase → ¬ occurs sameCase) ∧
      (¬ matterReported sameCase → ¬ occurs sameCase) := by
  intro sameCase
  have parts := judgment_requires_subject_and_predicate (subjectOf sameCase) (matterOf sameCase)
  exact ⟨parts.1, withdrawal_test parts.1, parts.2⟩

#print axioms withdrawal_at_occurrence
#print axioms appearance_with_or_without_report
#print axioms constituent_and_whole_can_begin_together
#print axioms joint_constituents_of_same_report

end WaslFasl.ChapterOneFoundations

-- القضية صفر، التقرير في صدق القضية وما يأخذه من موضوعها
namespace WaslFasl.ChapterOne.PropositionZero

open WaslFasl.ChapterOneFoundations

inductive ExpressionForm where
  | mentalComposite
  | verbalComposite
  | other

structure Claim (Meaning : Type) where
  meaning : Meaning
  form : ExpressionForm

inductive Matter where
  | truth
  | suspension

abbrev Report (Meaning Respect : Type) := Judgment (Claim Meaning) Matter Respect

-- The two inferential fields are the positive links from propositions −1 and −2.
-- At each occurrence the respect includes the operative standpoint and occasion.
structure Grounds (Meaning Respect : Type) where
  occurs : Report Meaning Respect → Prop
  taken : Claim Meaning → Respect → Prop
  present : Claim Meaning → Respect → Prop
  aptForJudgment : Claim Meaning → Respect → Prop
  conceivable : Claim Meaning → Respect → Prop
  takesSubject : ∀ j, occurs j → taken j.subject j.respect
  disclosesSubject : ∀ q r, taken q r →
    present q r ∧ aptForJudgment q r ∧ conceivable q r

variable {Meaning Respect : Type}

def TruthJudgment (g : Grounds Meaning Respect) (j : Report Meaning Respect) : Prop :=
  g.occurs j ∧ j.content = .truth

-- Definition 11 supplies a functional name for the act of reporting.
def UsesIntellect (g : Grounds Meaning Respect) (j : Report Meaning Respect) : Prop :=
  ∃ polarity, g.occurs j ∧ j.polarity = polarity

-- The relevant presence is the claim's presence in the very respect of its taking.
def MentalPresence (g : Grounds Meaning Respect) (q : Claim Meaning) (r : Respect) : Prop :=
  g.present q r ∧ g.aptForJudgment q r

def Appears (g : Grounds Meaning Respect) (q : Claim Meaning) (r : Respect) : Prop :=
  MentalPresence g q r ∧ g.conceivable q r

def JudgingRelation (g : Grounds Meaning Respect)
    (q : Claim Meaning) (m : Matter) (r : Respect) : Prop :=
  ∃ j, g.occurs j ∧ j.subject = q ∧ j.content = m ∧ j.respect = r

def TruthEligible (g : Grounds Meaning Respect) (q : Claim Meaning) (r : Respect) : Prop :=
  g.aptForJudgment q r ∧ ∃ j : Report Meaning Respect,
    j.subject = q ∧ j.respect = r ∧ j.content = .truth

-- M1. Both terms must concern one coordinate and one proposition.
theorem incompatible_at_same_respect {P : Prop} (affirmed : P) (denied : ¬ P) : False :=
  denied affirmed

-- M2 and T1. An actual report has precisely a formal polarity, independently
-- of whether the corresponding proposition is true or already known.
theorem actual_polarity_partition (j : Report Meaning Respect) :
    (j.polarity = .affirmation ∨ j.polarity = .negation) ∧
      ¬ (j.polarity = .affirmation ∧ j.polarity = .negation) := by
  refine ⟨report_has_either_form j, ?_⟩
  rintro ⟨affirmed, denied⟩
  have impossible : Polarity.affirmation = Polarity.negation := affirmed.symm.trans denied
  exact nomatch impossible

-- T2, proof 2−12. A positive occurrence of either form supplies the required act.
theorem uses_intellect_via_actual_polarity (g : Grounds Meaning Respect)
    (j : Report Meaning Respect) (actual : g.occurs j) : UsesIntellect g j := by
  cases (actual_polarity_partition j).1 with
  | inl affirmative => exact ⟨.affirmation, actual, affirmative⟩
  | inr negative => exact ⟨.negation, actual, negative⟩

theorem no_occurrence_without_intellectual_act (g : Grounds Meaning Respect)
    (j : Report Meaning Respect) : ¬ UsesIntellect g j → ¬ g.occurs j :=
  withdrawal_test (uses_intellect_via_actual_polarity g j)

-- T5. The prior positive route provides presence of the actual object before
-- the adverse hypothesis is introduced. It licenses no claim of external truth.
theorem present_through_own_taking (g : Grounds Meaning Respect) (q : Claim Meaning) (r : Respect)
    (taking : g.taken q r) : MentalPresence g q r :=
  let result := g.disclosesSubject q r taking
  ⟨result.1, result.2.1⟩

-- T3 and T4, and proof 20−21.
theorem taking_yields_appearance (g : Grounds Meaning Respect) (q : Claim Meaning)
    (r : Respect) (taking : g.taken q r) : Appears g q r :=
  ⟨present_through_own_taking g q r taking, (g.disclosesSubject q r taking).2.2⟩

theorem appearing_is_conceivable (g : Grounds Meaning Respect) (q : Claim Meaning) (r : Respect)
    (appears : Appears g q r) : g.conceivable q r :=
  appears.2

-- M3 and T6. The report's relation has two coordinates from the same occurrence.
theorem actual_judging_relation (g : Grounds Meaning Respect) (j : Report Meaning Respect)
    (actual : g.occurs j) :
    g.taken j.subject j.respect ∧ JudgingRelation g j.subject j.content j.respect :=
  ⟨g.takesSubject j actual, ⟨j, actual, rfl, rfl, rfl⟩⟩

theorem judging_relation_takes_own_subject (g : Grounds Meaning Respect)
    (q : Claim Meaning) (m : Matter) (r : Respect) (relation : JudgingRelation g q m r) :
    g.taken q r := by
  obtain ⟨j, actual, subject, _matter, respect⟩ := relation
  have taking := g.takesSubject j actual
  simpa only [subject, respect] using taking

theorem withdrawing_subject_withdraws_judging_relation (g : Grounds Meaning Respect)
    (q : Claim Meaning) (m : Matter) (r : Respect) :
    ¬ g.taken q r → ¬ JudgingRelation g q m r :=
  withdrawal_test (judging_relation_takes_own_subject g q m r)

-- T7. Form of a claim and ability for a truth report. Actuality warrants
-- eligibility in the same respect. The reverse implication is separate.
def InitiallyClassifiedComposition (q : Claim Meaning) : Prop :=
  q.form = .mentalComposite ∨ q.form = .verbalComposite

theorem claim_form_cases (q : Claim Meaning) (givenComposition : q.form ≠ .other) :
    InitiallyClassifiedComposition q := by
  cases form : q.form with
  | mentalComposite => exact Or.inl form
  | verbalComposite => exact Or.inr form
  | other => exact (givenComposition form).elim

theorem actual_truth_report_is_eligible (g : Grounds Meaning Respect)
    (j : Report Meaning Respect) (truth : TruthJudgment g j) :
    TruthEligible g j.subject j.respect :=
  ⟨(present_through_own_taking g j.subject j.respect (g.takesSubject j truth.1)).2,
    j, rfl, rfl, truth.2⟩

theorem truth_report_requires_rational_act_and_mental_presence (g : Grounds Meaning Respect)
    (j : Report Meaning Respect) (truth : TruthJudgment g j) :
    UsesIntellect g j ∧ MentalPresence g j.subject j.respect ∧ Appears g j.subject j.respect := by
  have actual := truth.1
  have exercise := uses_intellect_via_actual_polarity g j actual
  have taking := (actual_judging_relation g j actual).1
  exact ⟨exercise, present_through_own_taking g j.subject j.respect taking,
    taking_yields_appearance g j.subject j.respect taking⟩

theorem mental_withdrawal_suppresses_relation_and_truth_report (g : Grounds Meaning Respect)
    (j : Report Meaning Respect) (absent : ¬ MentalPresence g j.subject j.respect) :
    ¬ g.taken j.subject j.respect ∧ ¬ JudgingRelation g j.subject j.content j.respect ∧
      ¬ TruthJudgment g j := by
  have unseized := withdrawal_test (present_through_own_taking g j.subject j.respect) absent
  have unrelated := withdrawing_subject_withdraws_judging_relation g j.subject j.content
    j.respect unseized
  exact ⟨unseized, unrelated, fun truth => unrelated (actual_judging_relation g j truth.1).2⟩

theorem impossible_truth_report_with_either_requirement_removed (g : Grounds Meaning Respect)
    (j : Report Meaning Respect)
    (adverse : ¬ UsesIntellect g j ∨ ¬ MentalPresence g j.subject j.respect) :
    ¬ TruthJudgment g j := by
  intro judgment
  obtain ⟨exercise, present, _⟩ :=
    truth_report_requires_rational_act_and_mental_presence g j judgment
  cases adverse with
  | inl deniesExercise => exact incompatible_at_same_respect exercise deniesExercise
  | inr deniesPresence => exact incompatible_at_same_respect present deniesPresence

-- Knowledge of truth as actually settling the polarity of this truth attribution.
-- Knowledge interpreted as a capacity or a disposition needs a separate bridge.
def SettledTruthStatus (g : Grounds Meaning Respect) (q : Claim Meaning) (r : Respect) : Prop :=
  JudgingRelation g q .truth r

theorem settled_truth_contains_actual_attribution (g : Grounds Meaning Respect)
    (q : Claim Meaning) (r : Respect) (settled : SettledTruthStatus g q r) :
    ∃ j, TruthJudgment g j ∧ j.subject = q ∧ j.respect = r := by
  obtain ⟨j, occurs, subject, truth, respect⟩ := settled
  exact ⟨j, ⟨occurs, truth⟩, subject, respect⟩

theorem no_settled_truth_without_attribution (g : Grounds Meaning Respect)
    (q : Claim Meaning) (r : Respect)
    (without : ¬ ∃ j, TruthJudgment g j ∧ j.subject = q ∧ j.respect = r) :
    ¬ SettledTruthStatus g q r :=
  withdrawal_test (settled_truth_contains_actual_attribution g q r) without

-- Objections A and Y. Denial supplies the adverse hypothesis for the very
-- occurrence whose subject and rational exercise are available positively.
theorem actual_truth_denial_retains_exercise_and_subject (g : Grounds Meaning Respect)
    (j : Report Meaning Respect) (negativeReport : TruthJudgment g j)
    (_polarity : j.polarity = .negation) :
    UsesIntellect g j ∧ MentalPresence g j.subject j.respect :=
  let retained := truth_report_requires_rational_act_and_mental_presence g j negativeReport
  ⟨retained.1, retained.2.1⟩

-- Objection B. The function of a mere sound/inscription is kept distinct
-- from a truth judgment made by a speaker through that token.
theorem lexical_token_without_meaning_not_a_truth_report {Token : Type}
    (g : Grounds Meaning Respect) (expresses : Token → Claim Meaning → Prop)
    (judgesBy : Token → Report Meaning Respect → Prop)
    (tiesToContent : ∀ token j, judgesBy token j → expresses token j.subject)
    (token : Token) (withoutMeaning : ¬ ∃ q, expresses token q) :
    (¬ ∃ j, judgesBy token j ∧ TruthJudgment g j) :=
  fun ⟨j, mediated, _⟩ => withoutMeaning ⟨j.subject, tiesToContent token j mediated⟩

theorem meaningful_token_with_actual_truth_report (g : Grounds Meaning Respect)
    (j : Report Meaning Respect) (actualTruth : TruthJudgment g j) :
    MentalPresence g j.subject j.respect :=
  (truth_report_requires_rational_act_and_mental_presence g j actualTruth).2.1

-- Objections D and E. The same positive link continues to operate with an
-- arbitrary external property or counterpart in the comparison.
theorem rational_report_compatible_with_external_absence (g : Grounds Meaning Respect)
    (outside : Claim Meaning → Prop) (j : Report Meaning Respect)
    (actualTruth : TruthJudgment g j) (exteriorAbsent : ¬ outside j.subject) :
    MentalPresence g j.subject j.respect ∧ ¬ outside j.subject :=
  ⟨meaningful_token_with_actual_truth_report g j actualTruth, exteriorAbsent⟩

-- Objection W. Removing presence at a fixed site must remove the same taking.
theorem taking_cannot_stand_with_mental_absence (g : Grounds Meaning Respect)
    (q : Claim Meaning) (r : Respect) (taking : g.taken q r)
    (absent : ¬ MentalPresence g q r) : False :=
  incompatible_at_same_respect (present_through_own_taking g q r taking) absent

-- Objection H (doubt). The perception of possibilities can retain the subject.
-- An actual report about suspension has its own matter and rational exercise.
theorem doubt_as_present_or_reported (g : Grounds Meaning Respect) (q : Claim Meaning) (r : Respect)
    (specification : Appears g q r ∨ JudgingRelation g q .suspension r) :
    MentalPresence g q r ∧
      (JudgingRelation g q .suspension r → ∃ j,
        j.subject = q ∧ j.respect = r ∧ j.content = .suspension ∧ UsesIntellect g j) := by
  have present : MentalPresence g q r := by
    cases specification with
    | inl perceived => exact perceived.1
    | inr related =>
      exact present_through_own_taking g q r
        (judging_relation_takes_own_subject g q .suspension r related)
  refine ⟨present, ?_⟩
  rintro ⟨j, actual, subject, suspension, position⟩
  exact ⟨j, subject, position, suspension, uses_intellect_via_actual_polarity g j actual⟩

-- Objection T. Inquiry by inference is a separate relation on the act.
theorem direct_report_uses_intellect_without_inferential_process
    (g : Grounds Meaning Respect) (requiresInference : Report Meaning Respect → Prop)
    (j : Report Meaning Respect) (actualTruth : TruthJudgment g j)
    (direct : ¬ requiresInference j) : UsesIntellect g j ∧ ¬ requiresInference j :=
  ⟨(truth_report_requires_rational_act_and_mental_presence g j actualTruth).1, direct⟩

-- Objection K. A bare appearance supplies presence, not an actual attribution.
theorem appearance_preserves_mental_presence (g : Grounds Meaning Respect)
    (q : Claim Meaning) (r : Respect) (appears : Appears g q r) :
    MentalPresence g q r :=
  appears.1

-- A concrete structure tests several equivocations: an appearing claim can
-- lack an actual truth report, presence can lack an external counterpart or
-- full comprehension, and a suspensive report is not a report of truth.
private def fixedClaim : Claim Unit := ⟨(), .mentalComposite⟩

private def fixedReport (matter : Matter) : Report Unit Unit :=
  ⟨fixedClaim, matter, (), .affirmation⟩

private def quietGrounds : Grounds Unit Unit where
  occurs j := j.content = .suspension
  taken _ _ := True
  present _ _ := True
  aptForJudgment _ _ := True
  conceivable _ _ := True
  takesSubject _ _ := True.intro
  disclosesSubject _ _ _ := ⟨True.intro, True.intro, True.intro⟩

theorem mere_appearance_eligibility_and_suspension_do_not_settle_truth_status :
    ∃ (g : Grounds Unit Unit) (q : Claim Unit) (r : Unit),
      Appears g q r ∧ TruthEligible g q r ∧ JudgingRelation g q .suspension r ∧
      ¬ ∃ j, TruthJudgment g j ∧ j.subject = q ∧ j.respect = r := by
  refine ⟨quietGrounds, fixedClaim, (), ⟨⟨True.intro, True.intro⟩, True.intro⟩,
    ⟨True.intro, fixedReport .truth, rfl, rfl, rfl⟩,
    ⟨fixedReport .suspension, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨j, ⟨suspended, truth⟩, _, _⟩
  have differentMatter : Matter.truth = Matter.suspension := truth.symm.trans suspended
  exact nomatch differentMatter

theorem presence_does_not_entail_external_reference_or_exhaustive_understanding :
    ∃ (g : Grounds Unit Unit) (q : Claim Unit) (r : Unit)
      (external exhaustive : Claim Unit → Prop),
      MentalPresence g q r ∧ ¬ external q ∧ ¬ exhaustive q :=
  ⟨quietGrounds, fixedClaim, (), fun _ => False, fun _ => False, ⟨True.intro, True.intro⟩, id, id⟩

-- Objection C and the annex. Sensory exhibition may provide presence. The
-- same proof for an actual attribution applies regardless of its delivery.
theorem sensory_delivery_of_report_leaves_its_function (g : Grounds Meaning Respect)
    (deliveredBySense : Report Meaning Respect → Prop) (j : Report Meaning Respect)
    (sensory : deliveredBySense j) (truth : TruthJudgment g j) :
    deliveredBySense j ∧ UsesIntellect g j ∧ MentalPresence g j.subject j.respect :=
  let result := truth_report_requires_rational_act_and_mental_presence g j truth
  ⟨sensory, result.1, result.2.1⟩


-- A token may itself be the taken subject in a judgment with a distinct respect.
theorem token_as_subject_is_not_its_unexpressed_content {Token : Type}
    (g : Grounds Meaning Respect) (asClaim : Token → Claim Meaning) (token : Token)
    (j : Report Meaning Respect) (truth : TruthJudgment g j) (subject : j.subject = asClaim token) :
    MentalPresence g (asClaim token) j.respect := by
  exact subject ▸ meaningful_token_with_actual_truth_report g j truth

-- Q0 T7. The form of the actual report leaves intrinsic constitution open.
private def reportingGrounds : Grounds Unit Unit :=
  { quietGrounds with
    occurs := fun _ => True
    takesSubject := fun _ _ => True.intro }

theorem composition_of_verdict_does_not_entail_composition_of_subject :
    ∃ (g : Grounds Unit Unit) (j : Report Unit Unit),
      TruthJudgment g j ∧ TruthEligible g j.subject j.respect ∧
      JudgingRelation g j.subject j.content j.respect ∧
      ¬ InitiallyClassifiedComposition j.subject := by
  let j : Report Unit Unit := ⟨⟨(), .other⟩, .truth, (), .affirmation⟩
  have truth : TruthJudgment reportingGrounds j := ⟨True.intro, rfl⟩
  refine ⟨reportingGrounds, j, truth, actual_truth_report_is_eligible reportingGrounds j truth,
    (actual_judging_relation reportingGrounds j truth.1).2, ?_⟩
  intro classed
  cases classed with
  | inl mental => exact nomatch mental
  | inr verbal => exact nomatch verbal

-- Evaluating an attributed description does not identify its event with the
-- event being described. This tests the withdrawn metajudgment argument.
theorem mental_act_of_reporting_does_not_transfer_to_its_object :
    ∃ judged usesFaculty : Bool → Prop,
      judged true ∧ judged false ∧ usesFaculty true ∧ ¬ usesFaculty false :=
  ⟨fun _ => True, fun site => site = true,
    True.intro, True.intro, rfl, fun impossible => nomatch impossible⟩

-- Factivity by itself does not turn arbitrary knowledge into an occurring verdict.
theorem factive_truth_knowledge_does_not_give_an_actual_verdict_by_itself :
    ∃ knows truth reports presence : Bool → Prop,
      (∀ site, knows site → truth site) ∧
      (∀ site, reports site → presence site) ∧
      reports true ∧ knows false ∧ ¬ reports false :=
  ⟨fun _ => True, fun _ => True, fun site => site = true, fun site => site = true,
    fun _ _ => True.intro, fun _ report => report, rfl, True.intro,
    fun impossible => nomatch impossible⟩

#print axioms incompatible_at_same_respect
#print axioms actual_polarity_partition
#print axioms uses_intellect_via_actual_polarity
#print axioms no_occurrence_without_intellectual_act
#print axioms present_through_own_taking
#print axioms taking_yields_appearance
#print axioms appearing_is_conceivable
#print axioms actual_judging_relation
#print axioms judging_relation_takes_own_subject
#print axioms withdrawing_subject_withdraws_judging_relation
#print axioms claim_form_cases
#print axioms actual_truth_report_is_eligible
#print axioms truth_report_requires_rational_act_and_mental_presence
#print axioms mental_withdrawal_suppresses_relation_and_truth_report
#print axioms impossible_truth_report_with_either_requirement_removed
#print axioms settled_truth_contains_actual_attribution
#print axioms no_settled_truth_without_attribution
#print axioms actual_truth_denial_retains_exercise_and_subject
#print axioms lexical_token_without_meaning_not_a_truth_report
#print axioms meaningful_token_with_actual_truth_report
#print axioms rational_report_compatible_with_external_absence
#print axioms taking_cannot_stand_with_mental_absence
#print axioms doubt_as_present_or_reported
#print axioms direct_report_uses_intellect_without_inferential_process
#print axioms appearance_preserves_mental_presence
#print axioms mere_appearance_eligibility_and_suspension_do_not_settle_truth_status
#print axioms presence_does_not_entail_external_reference_or_exhaustive_understanding
#print axioms sensory_delivery_of_report_leaves_its_function
#print axioms token_as_subject_is_not_its_unexpressed_content
#print axioms composition_of_verdict_does_not_entail_composition_of_subject
#print axioms mental_act_of_reporting_does_not_transfer_to_its_object
#print axioms factive_truth_knowledge_does_not_give_an_actual_verdict_by_itself

end WaslFasl.ChapterOne.PropositionZero

-- ق٠٫٥، النسبة العقلية في فعل الأخذ المعيّن

namespace WaslFasl.MentalRelation

inductive Role where
  | whatTo
  | whatBy

/-- A presentation can register a term without making a connection. A made
connection has a term for each role. Terms may themselves be complex. -/
inductive Presentation (Term : Type) where
  | isolated (term : Term)
  | connects (whatTo whatBy : Term)

structure Taking (Act Term Respect : Type) where
  act : Act
  respect : Respect
  presentation : Presentation Term

def IsConnection {Act Term Respect : Type} (taking : Taking Act Term Respect) : Prop :=
  ∃ whatTo whatBy, taking.presentation = .connects whatTo whatBy

/-- Occupation of a role is relative to the presentation made in this act and
respect. The same term can occupy more than one role. -/
inductive Occupies {Term : Type} : Presentation Term → Role → Term → Prop where
  | whatTo (first second : Term) : Occupies (.connects first second) .whatTo first
  | whatBy (first second : Term) : Occupies (.connects first second) .whatBy second

def Endpoint {Act Term Respect : Type} (taking : Taking Act Term Respect)
    (role : Role) (term : Term) : Prop :=
  Occupies taking.presentation role term

def ActualInTaking {Act Term Respect : Type} (taking : Taking Act Term Respect)
    (term : Term) : Prop :=
  ∃ role, Endpoint taking role term

def AppearsInTaking {Act Term Respect : Type} (taking : Taking Act Term Respect) (term : Term) :
    Prop :=
  taking.presentation = .isolated term ∨ ActualInTaking taking term

def HasBothRoles {Act Term Respect : Type} (taking : Taking Act Term Respect) : Prop :=
  ∃ first second, Endpoint taking .whatTo first ∧ Endpoint taking .whatBy second

def RoleDistinctness {Act Term Respect : Type} (taking : Taking Act Term Respect) : Prop :=
  HasBothRoles taking ∧ Role.whatTo ≠ Role.whatBy

-- M1. The negation applies to the same taking and the same predicate.
theorem same_taking_contradiction {Act Term Respect : Type}
    (predicate : Taking Act Term Respect → Prop) {taking : Taking Act Term Respect}
    (affirmed : predicate taking) (denied : ¬ predicate taking) : False :=
  denied affirmed

-- M2/T3. The exhaustive division available for the form of a completed judgment.
theorem completed_judgment_form {Subject Matter Respect : Type}
    (judgment : ChapterOneFoundations.Judgment Subject Matter Respect) :
    judgment.polarity = .affirmation ∨ judgment.polarity = .negation :=
  ChapterOneFoundations.report_has_either_form judgment

-- M3/T1 and steps 1–4. The source act of an actual taking is provided by the taking.
theorem connection_has_constitutive_act {Act Term Respect : Type}
    (taking : Taking Act Term Respect) (_link : IsConnection taking) :
    ∃ constituentAct, taking.act = constituentAct :=
  ⟨taking.act, rfl⟩

-- T5 and steps 2, 18, 31. The two occupants are extracted from the formed connection.
theorem connection_exhibits_roles {Act Term Respect : Type}
    {taking : Taking Act Term Respect} (connected : IsConnection taking) :
    HasBothRoles taking := by
  rcases connected with ⟨first, second, form⟩
  refine ⟨first, second, ?_, ?_⟩
  · unfold Endpoint
    rw [form]
    exact Occupies.whatTo first second
  · unfold Endpoint
    rw [form]
    exact Occupies.whatBy first second

-- T6. Role occupation entails that this very taking has a formed connection.
theorem occupation_exhibits_connection {Act Term Respect : Type}
    {taking : Taking Act Term Respect} {role : Role} {term : Term}
    (occupied : Endpoint taking role term) : IsConnection taking := by
  cases taking with
  | mk act respect presentation =>
    change Occupies presentation role term at occupied
    cases occupied <;> exact ⟨_, _, rfl⟩

theorem formed_connection_iff_occupied_roles {Act Term Respect : Type}
    (taking : Taking Act Term Respect) : IsConnection taking ↔ HasBothRoles taking :=
  ⟨connection_exhibits_roles, fun ⟨_, _, occupied, _⟩ => occupation_exhibits_connection occupied⟩

-- T7. Realization in this taking is witnessed by the occupying role.
theorem endpoint_realized_in_same_taking {Act Term Respect : Type}
    {taking : Taking Act Term Respect} {role : Role} {term : Term}
    (occupied : Endpoint taking role term) : ActualInTaking taking term :=
  ⟨role, occupied⟩

-- M6/T4. The appearing side of a link is present as the same term in its role.
theorem endpoint_appears_in_same_taking {Act Term Respect : Type}
    {taking : Taking Act Term Respect} {role : Role} {term : Term}
    (occupied : Endpoint taking role term) : AppearsInTaking taking term :=
  Or.inr (endpoint_realized_in_same_taking occupied)

-- M4/T2. The term already occupying a role can be considered separately.
theorem endpoint_available_for_isolated_consideration {Act Term Respect : Type}
    {taking : Taking Act Term Respect} {role : Role} {term : Term}
    (_occupied : Endpoint taking role term) :
    ∃ consideration : Taking Act Term Respect,
      consideration.respect = taking.respect ∧ AppearsInTaking consideration term :=
  ⟨⟨taking.act, taking.respect, .isolated term⟩, rfl, Or.inl rfl⟩

-- Steps 5–12 and the first clause of the proposition.
theorem both_endpoints_realized {Act Term Respect : Type}
    {taking : Taking Act Term Respect} (connected : IsConnection taking) :
    ∃ first second, Endpoint taking .whatTo first ∧ Endpoint taking .whatBy second ∧
      ActualInTaking taking first ∧ ActualInTaking taking second := by
  rcases connection_exhibits_roles connected with ⟨first, second, atFirst, atSecond⟩
  exact ⟨first, second, atFirst, atSecond, endpoint_realized_in_same_taking atFirst,
    endpoint_realized_in_same_taking atSecond⟩

-- Steps 5–10. The suppression test keeps the actual endpoint under consideration.
theorem withdrawal_of_actuality_removes_endpoint {Act Term Respect : Type}
    {taking : Taking Act Term Respect} {role : Role} {term : Term}
    (removed : ¬ ActualInTaking taking term) : ¬ Endpoint taking role term :=
  ChapterOneFoundations.withdrawal_test endpoint_realized_in_same_taking removed

-- T8 and steps 13–20, 28–33. Distinct roles need not have distinct occupants.
theorem connection_distinguishes_roles {Act Term Respect : Type}
    {taking : Taking Act Term Respect} (connected : IsConnection taking) :
    RoleDistinctness taking := by
  refine ⟨connection_exhibits_roles connected, ?_⟩
  intro collapsed
  cases collapsed

theorem collapsing_roles_or_erasing_an_occupied_role_removes_connection
    {Act Term Respect : Type} {taking : Taking Act Term Respect}
    (erased : ¬ HasBothRoles taking ∨ Role.whatTo = Role.whatBy) :
    ¬ IsConnection taking := by
  intro connected
  have distinction := connection_distinguishes_roles connected
  cases erased with
  | inl noRoles => exact noRoles distinction.1
  | inr equalRoles => exact distinction.2 equalRoles

-- Steps 41–47. Self-relation preserves the role difference.
theorem same_term_can_occupy_distinct_roles {Act Term Respect : Type}
    (act : Act) (respect : Respect) (term : Term) :
    ∃ taking : Taking Act Term Respect, RoleDistinctness taking ∧
      Endpoint taking .whatTo term ∧ Endpoint taking .whatBy term :=
  ⟨⟨act, respect, .connects term term⟩, connection_distinguishes_roles ⟨term, term, rfl⟩,
    Occupies.whatTo term term, Occupies.whatBy term term⟩

/-- T9. Apprehension of this connection as a connection pairs the actual
presentation with a presented taking of its two terms in the same respect. -/
def ApprehendsAsConnection {Act Term Respect : Type}
    (target apprehension : Taking Act Term Respect) : Prop :=
  target.respect = apprehension.respect ∧
    ∃ first second, target.presentation = .connects first second ∧
      apprehension.presentation = .connects first second

-- Steps 21–27. Relational apprehension makes both role-occupants available
-- in its own presentation, including under a fixed-respect negation test.
theorem apprehends_the_endpoint_pair {Act Term Respect : Type}
    {target apprehension : Taking Act Term Respect}
    (apprehended : ApprehendsAsConnection target apprehension) :
    ∃ first second, Endpoint target .whatTo first ∧ Endpoint target .whatBy second ∧
      Endpoint apprehension .whatTo first ∧ Endpoint apprehension .whatBy second := by
  rcases apprehended with ⟨_, first, second, targetForm, apprehensionForm⟩
  refine ⟨first, second, ?_, ?_, ?_, ?_⟩
  · unfold Endpoint
    rw [targetForm]
    exact Occupies.whatTo first second
  · unfold Endpoint
    rw [targetForm]
    exact Occupies.whatBy first second
  · unfold Endpoint
    rw [apprehensionForm]
    exact Occupies.whatTo first second
  · unfold Endpoint
    rw [apprehensionForm]
    exact Occupies.whatBy first second

theorem without_presented_endpoints_no_apprehension_as_connection {Act Term Respect : Type}
    {target apprehension : Taking Act Term Respect} (missing : ¬ HasBothRoles apprehension) :
    ¬ ApprehendsAsConnection target apprehension := by
  intro apprehended
  obtain ⟨first, second, _, _, atFirst, atSecond⟩ := apprehends_the_endpoint_pair apprehended
  exact missing ⟨first, second, atFirst, atSecond⟩

-- T10 and steps 34–40. External fulfillment is separately indexed by a term.
def ExternallyInstantiated {Term Entity : Type} (registry : Term → Entity → Prop) (term : Term) :
    Prop :=
  ∃ entity, registry term entity

theorem uninstantiated_title_retains_mental_role {Act Term Respect Entity : Type}
    {taking : Taking Act Term Respect} {role : Role} {term : Term}
    {registry : Term → Entity → Prop} (occupied : Endpoint taking role term)
    (absent : ¬ ExternallyInstantiated registry term) :
    ActualInTaking taking term ∧ ¬ ExternallyInstantiated registry term :=
  ⟨endpoint_realized_in_same_taking occupied, absent⟩

-- Steps 48–54. The proof applies to titles declared general without asserting
-- that their extensions are nonempty or populated with distinct entities.
theorem relation_between_general_titles_requires_their_actual_occupation
    {Act Term Respect : Type} {taking : Taking Act Term Respect} {first second : Term}
    {GeneralTitle : Term → Prop}
    (formedBetweenTitles : taking.presentation = .connects first second)
    (firstGeneral : GeneralTitle first) (secondGeneral : GeneralTitle second) :
    GeneralTitle first ∧ GeneralTitle second ∧
      Endpoint taking .whatTo first ∧ Endpoint taking .whatBy second ∧
      ActualInTaking taking first ∧ ActualInTaking taking second := by
  have firstEndpoint : Endpoint taking .whatTo first := by
    unfold Endpoint
    rw [formedBetweenTitles]
    exact Occupies.whatTo first second
  have secondEndpoint : Endpoint taking .whatBy second := by
    unfold Endpoint
    rw [formedBetweenTitles]
    exact Occupies.whatBy first second
  exact ⟨firstGeneral, secondGeneral, firstEndpoint, secondEndpoint,
    endpoint_realized_in_same_taking firstEndpoint, endpoint_realized_in_same_taking secondEndpoint⟩

-- Step 55. The original conclusion within the model of a constituted mental
-- connection, preserving the quantifier over acts, terms, and respects.
theorem constituted_mental_connection {Act Term Respect : Type} (taking : Taking Act Term Respect)
    (connected : IsConnection taking) :
    (∃ constituentAct, taking.act = constituentAct) ∧ RoleDistinctness taking ∧
      (∃ first second, ActualInTaking taking first ∧ ActualInTaking taking second) ∧
      (∀ apprehension, ApprehendsAsConnection taking apprehension → HasBothRoles apprehension) := by
  obtain ⟨first, second, _, _, firstActual, secondActual⟩ := both_endpoints_realized connected
  refine ⟨connection_has_constitutive_act taking connected, connection_distinguishes_roles connected,
    ⟨first, second, firstActual, secondActual⟩, ?_⟩
  intro apprehension apprehended
  obtain ⟨first, second, _, _, atFirst, atSecond⟩ := apprehends_the_endpoint_pair apprehended
  exact ⟨first, second, atFirst, atSecond⟩

-- Objections B, S, and Ghayn. No external existence follows from an actual title.
theorem connection_compatible_with_external_absence :
    ∃ (taking : Taking Unit Unit Unit) (registry : Unit → Unit → Prop),
      IsConnection taking ∧ ActualInTaking taking () ∧ ¬ ExternallyInstantiated registry () := by
  refine ⟨⟨(), (), .connects () ()⟩, fun _ _ => False, ⟨(), (), rfl⟩, ?_, ?_⟩
  · exact ⟨.whatTo, Occupies.whatTo () ()⟩
  · exact fun ⟨_, absent⟩ => absent

-- Objections Ta and Shin. Subject and what is reported remain available in a
-- negative judgment. Negativity concerns the reported polarity.
def judgmentTaking {Act Subject Content Respect : Type} (act : Act)
    (judgment : ChapterOneFoundations.Judgment Subject Content Respect) :
    Taking Act (Sum Subject Content) Respect :=
  ⟨act, judgment.respect, .connects (.inl judgment.subject) (.inr judgment.content)⟩

theorem judgment_even_when_negative_occupies_roles {Act Subject Content Respect : Type} (act : Act)
    (judgment : ChapterOneFoundations.Judgment Subject Content Respect) :
    Endpoint (judgmentTaking act judgment) .whatTo (.inl judgment.subject) ∧
      Endpoint (judgmentTaking act judgment) .whatBy (.inr judgment.content) :=
  ⟨Occupies.whatTo _ _, Occupies.whatBy _ _⟩

-- Objections Sad, Dha, Fa. A bare presented term has no current role occupants.
theorem isolated_content_not_a_connection {Act Term Respect : Type}
    {taking : Taking Act Term Respect} {term : Term}
    (bare : taking.presentation = .isolated term) : ¬ IsConnection taking := by
  rintro ⟨first, second, connected⟩
  rw [bare] at connected
  cases connected

theorem actual_consideration_or_aptitude_does_not_entail_actual_occupation :
    ∃ (bare connected : Taking Unit Unit Unit),
      (∃ term, bare.presentation = .isolated term) ∧
      IsConnection connected ∧ ActualInTaking connected () ∧ ¬ ActualInTaking bare () := by
  refine ⟨⟨(), (), .isolated ()⟩, ⟨(), (), .connects () ()⟩,
    ⟨(), rfl⟩, ⟨(), (), rfl⟩, ⟨.whatTo, Occupies.whatTo () ()⟩, ?_⟩
  intro ⟨_, occupied⟩
  exact isolated_content_not_a_connection rfl (occupation_exhibits_connection occupied)

-- Objections Ḥa, Dhad, and Tta. Constitutive necessity and simultaneity are compatible.
theorem no_chronological_priority_from_constitutive_requirement :
    ∃ (timeOfLink timeOfEndpoints : Nat) (withEndpoints withLink : Nat → Prop),
      (∀ time, withLink time → withEndpoints time) ∧
      withLink timeOfLink ∧ withEndpoints timeOfEndpoints ∧ timeOfLink = timeOfEndpoints := by
  obtain ⟨withEndpoints, withLink, time, requires, endpoints, link⟩ :=
    ChapterOneFoundations.dependence_allows_simultaneity
  exact ⟨time, time, withEndpoints, withLink, requires, link, endpoints, rfl⟩

-- Objections Kha and Ayn. Truth of a presented connection and its actual
-- formation use separate judgments, as does being externally caused.
theorem no_truth_or_causal_claim_from_the_form_alone :
    (¬ (∀ (taking : Taking Unit Unit Unit) (Correct : Prop), IsConnection taking → Correct)) ∧
      ¬ (∀ (taking : Taking Unit Unit Unit) (ExternallyCaused : Prop),
        IsConnection taking → ExternallyCaused) := by
  have occupied : IsConnection (⟨(), (), .connects () ()⟩ : Taking Unit Unit Unit) :=
    ⟨(), (), rfl⟩
  exact ⟨fun assertedTruth => assertedTruth _ False occupied,
    fun assertedCause => assertedCause _ False occupied⟩

-- A ternary predicate does not in general factor through its first two positions.
-- This is an arity check on scope, not a denial of the modeled proposition.
theorem arbitrary_ternary_relation_need_not_reduce_to_first_two :
    ∃ ternary : Bool → Bool → Bool → Prop,
      ¬ ∃ binary : Bool → Bool → Prop, ∀ first second third,
        ternary first second third ↔ binary first second := by
  refine ⟨fun _ _ third => third = true, ?_⟩
  rintro ⟨binary, factor⟩
  have present : binary false false := (factor false false true).1 rfl
  have impossible : false = true := (factor false false false).2 present
  cases impossible

#print axioms same_taking_contradiction
#print axioms completed_judgment_form
#print axioms connection_has_constitutive_act
#print axioms connection_exhibits_roles
#print axioms occupation_exhibits_connection
#print axioms formed_connection_iff_occupied_roles
#print axioms endpoint_realized_in_same_taking
#print axioms endpoint_appears_in_same_taking
#print axioms endpoint_available_for_isolated_consideration
#print axioms both_endpoints_realized
#print axioms withdrawal_of_actuality_removes_endpoint
#print axioms connection_distinguishes_roles
#print axioms collapsing_roles_or_erasing_an_occupied_role_removes_connection
#print axioms same_term_can_occupy_distinct_roles
#print axioms apprehends_the_endpoint_pair
#print axioms without_presented_endpoints_no_apprehension_as_connection
#print axioms uninstantiated_title_retains_mental_role
#print axioms relation_between_general_titles_requires_their_actual_occupation
#print axioms constituted_mental_connection
#print axioms connection_compatible_with_external_absence
#print axioms judgment_even_when_negative_occupies_roles
#print axioms isolated_content_not_a_connection
#print axioms actual_consideration_or_aptitude_does_not_entail_actual_occupation
#print axioms no_chronological_priority_from_constitutive_requirement
#print axioms no_truth_or_causal_claim_from_the_form_alone
#print axioms arbitrary_ternary_relation_need_not_reduce_to_first_two

end WaslFasl.MentalRelation

namespace WaslFasl.MentalRelation

-- Packing two arguments into the second role keeps both arguments available
-- and preserves the evaluated relation. It proves the scope of this
-- representation, while the manuscript still examines when it applies.
theorem composite_role_preserves_all_three_inputs
    {First Middle Last Act Respect : Type}
    (act : Act) (respect : Respect) (r : First → Middle → Last → Prop)
    (first : First) (middle : Middle) (last : Last) :
    let t : Taking Act (Sum First (Middle × Last)) Respect :=
      ⟨act, respect, .connects (.inl first) (.inr (middle, last))⟩
    let grouped : First → (Middle × Last) → Prop := fun a rest => r a rest.1 rest.2
    Endpoint t .whatTo (.inl first) ∧
      Endpoint t .whatBy (.inr (middle, last)) ∧
      (grouped first (middle, last) ↔ r first middle last) := by
  exact ⟨.whatTo _ _, .whatBy _ _, Iff.rfl⟩

#print axioms composite_role_preserves_all_three_inputs

end WaslFasl.MentalRelation
namespace WaslFasl.OpeningDependencyAudit

-- Q0.5 objection ح and its later use. Roles and link can be taken together in
-- one act. The model retains two roles and the requirement that a realized
-- link has both. It gives no stage where they obtain without that link.
theorem endpoint_requirement_compatible_with_joint_determination :
    ∃ (linkAt : Bool → Prop) (endpointAt : Bool → Bool → Prop),
      (∀ stage, linkAt stage → endpointAt stage false ∧ endpointAt stage true) ∧
      (linkAt true ∧ ¬ linkAt false) ∧
      (∀ role, endpointAt true role ∧ ¬ endpointAt false role) ∧
      ¬ (∃ stage, (endpointAt stage false ∧ endpointAt stage true) ∧ ¬ linkAt stage) := by
  refine ⟨(· = true), fun stage _ => stage = true,
    fun _ realized => ⟨realized, realized⟩,
    ⟨rfl, fun impossible => nomatch impossible⟩,
    fun _ => ⟨rfl, fun impossible => nomatch impossible⟩, ?_⟩
  rintro ⟨_, bothRoles, absent⟩
  exact absent bothRoles.1

#print axioms endpoint_requirement_compatible_with_joint_determination

end WaslFasl.OpeningDependencyAudit

namespace WaslFasl.PreliminariesMinusOneAudit

/-- Even refuting the outer hypothesis of Q2 requires a separate step.
    Quantifying the pointwise double negations does not move them outside
    the quantifier. The exact proposed shortcut is double-negation shift. -/
theorem no_failure_refutes_nonnecessity_iff_double_negation_shift :
    (∀ (Resource : Type) (domain predicate : Resource → Prop),
      (¬ PriorMinusOne.DecisiveFailure domain predicate) →
        ¬ ¬ PriorMinusOne.NecessaryIn domain predicate) ↔
    (∀ (Resource : Type) (predicate : Resource → Prop),
      (∀ resource, ¬ ¬ predicate resource) → ¬ ¬ (∀ resource, predicate resource)) := by
  constructor
  · intro general Resource predicate pointwise deniesUniversal
    have noFailure : ¬ PriorMinusOne.DecisiveFailure (fun _ => True) predicate := by
      rintro ⟨resource, _, opposite⟩
      exact pointwise resource opposite
    exact general Resource (fun _ => True) predicate noFailure
      (fun necessary => deniesUniversal (fun resource => necessary resource True.intro))
  · intro shift Resource domain predicate noFailure deniesNecessary
    have pointwise :=
      PriorMinusOne.no_failure_yields_pointwise_double_negation domain predicate noFailure
    have inDomain (resource : Resource) : ¬ ¬ (domain resource → predicate resource) := by
      intro denies
      have member : ¬ ¬ domain resource := fun outside =>
        denies (fun inside => False.elim (outside inside))
      have opposite : ¬ predicate resource := fun positive =>
        denies (fun _ => positive)
      exact member (fun inside => pointwise resource inside opposite)
    exact shift Resource (fun resource => domain resource → predicate resource)
      inDomain deniesNecessary

theorem recovering_necessity_from_its_double_negation_iff_universal_stability :
    (∀ (Resource : Type) (domain predicate : Resource → Prop),
      ¬ ¬ PriorMinusOne.NecessaryIn domain predicate → PriorMinusOne.NecessaryIn domain predicate) ↔
    (∀ p : Prop, ¬ ¬ p → p) := by
  constructor
  · intro recover p doubleNegation
    have uniformDoubleNegation :
        ¬ ¬ PriorMinusOne.NecessaryIn (fun _ : Unit => True) (fun _ => p) :=
      fun deniesUniform => doubleNegation (fun positive => deniesUniform (fun _ _ => positive))
    exact recover Unit (fun _ => True) (fun _ => p) uniformDoubleNegation () True.intro
  · intro stable Resource domain predicate
    exact stable (PriorMinusOne.NecessaryIn (Resource := Resource) domain predicate)

#print axioms no_failure_refutes_nonnecessity_iff_double_negation_shift
#print axioms recovering_necessity_from_its_double_negation_iff_universal_stability

end WaslFasl.PreliminariesMinusOneAudit


namespace WaslFasl.PriorMinusOneModels.IncreasingVerification

-- The original quantifier domain is constant. New states verify more members.
def Verified (state resource : Nat) : Prop := resource < state

def NegatedAt (proposition : Nat → Prop) (state : Nat) : Prop :=
  ∀ later, state ≤ later → ¬ proposition later

def FailureAt (state : Nat) : Prop :=
  ∃ resource, NegatedAt (fun later => Verified later resource) state

def NecessaryAt (state : Nat) : Prop :=
  ∀ later, state ≤ later → ∀ resource, Verified later resource

theorem verification_is_preserved {earlier later resource : Nat}
    (extendsEarlier : earlier ≤ later) (verified : Verified earlier resource) :
    Verified later resource :=
  Nat.lt_of_lt_of_le verified extendsEarlier

theorem contradiction_is_excluded
    (proposition : Nat → Prop) (state : Nat) :
    ¬ (proposition state ∧ NegatedAt proposition state) := by
  intro contradictory
  exact contradictory.2 state (Nat.le_refl state) contradictory.1

-- ق٢, steps 1–7 and 2/11. The no-failure premise and the actual
-- negation of necessity hold together, even in every later state.
theorem no_decisive_failure_coexists_with_negated_necessity (state : Nat) :
    NegatedAt FailureAt state ∧ NegatedAt NecessaryAt state := by
  constructor
  · rintro later _ ⟨resource, denied⟩
    have extendsLater : later ≤ later + resource + 1 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
    have verified : Verified (later + resource + 1) resource :=
      Nat.lt_succ_of_le (Nat.le_add_left _ _)
    exact denied (later + resource + 1) extendsLater verified
  · intro later _ necessary
    exact Nat.lt_irrefl later (necessary later (Nat.le_refl later) later)

-- Every finite list has a common extension witnessing all its members.
-- The model still never obtains a single state verifying the whole domain.
theorem each_finite_list_gets_joint_verification (resources : List Nat) (state : Nat) :
    ∃ later, state ≤ later ∧ ∀ resource ∈ resources, Verified later resource := by
  induction resources with
  | nil => exact ⟨state, Nat.le_refl state, fun _ member => nomatch member⟩
  | cons first tail inductionHypothesis =>
    obtain ⟨later, extendsState, verifiesTail⟩ := inductionHypothesis
    have liftState : later ≤ later + first + 1 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
    refine ⟨later + first + 1, Nat.le_trans extendsState liftState, ?_⟩
    intro resource member
    cases member with
    | head => exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
    | tail _ inTail => exact verification_is_preserved liftState (verifiesTail resource inTail)

#print axioms contradiction_is_excluded
#print axioms verification_is_preserved
#print axioms no_decisive_failure_coexists_with_negated_necessity
#print axioms each_finite_list_gets_joint_verification

end WaslFasl.PriorMinusOneModels.IncreasingVerification

namespace WaslFasl.PreliminariesMinusOneAudit

/-- The exact Q2 inference for one fixed predicate over every direction is
    equivalent to stability at each resource. The forward direction tests
    an equality-defined singleton, without assuming decidable equality. -/
theorem q2_in_every_direction_iff_stability_at_each_resource
    {Resource : Type} (predicate : Resource → Prop) :
    (∀ domain : Resource → Prop, ¬ PriorMinusOne.DecisiveFailure domain predicate →
      PriorMinusOne.NecessaryIn domain predicate) ↔
    (∀ resource, ¬ ¬ predicate resource → predicate resource) := by
  constructor
  · intro everyDirection resource doubleNegation
    have noFailure : ¬ PriorMinusOne.DecisiveFailure (fun item => item = resource) predicate := by
      rintro ⟨item, same, opposite⟩
      subst item
      exact doubleNegation opposite
    exact everyDirection (fun item => item = resource) noFailure resource rfl
  · intro stability domain noFailure
    exact PriorMinusOne.no_failure_yields_necessity_for_stable_predicates domain predicate
      (fun resource _ => stability resource) noFailure

/-- A whole refutative judgment can be recovered from the no-failure
    premise. The contexts and the direction both retain their quantifiers.
    This uses the witness construction in Q2 step 5 and not a verdict
    on either branch of a case division. -/
theorem necessity_of_refutative_judgments_without_failure
    {Resource Context : Type} (domain : Resource → Prop)
    (available objection : Resource → Context → Prop)
    (noFailure : ¬ PriorMinusOne.DecisiveFailure domain
      (fun resource => ∀ context, available resource context → ¬ objection resource context)) :
    PriorMinusOne.NecessaryIn domain
      (fun resource => ∀ context, available resource context → ¬ objection resource context) := by
  intro resource member context supplied opposed
  have contrary : ¬ (∀ current, available resource current → ¬ objection resource current) :=
    fun proposed => proposed context supplied opposed
  exact noFailure ⟨resource, member, contrary⟩

/-- A proof of stability recovers the judgment from its double negation. -/
def Stable (judgment : Prop) : Prop := ¬ ¬ judgment → judgment

/-- Stability is assembled from refutations or an established decision,
    using constructors that preserve the justification. -/
inductive RefutationBuilt : Prop → Prop where
  | refutation (opponent : Prop) : RefutationBuilt (¬ opponent)
  | decided {judgment : Prop} : judgment ∨ ¬ judgment → RefutationBuilt judgment
  | conjunction {left right : Prop} :
      RefutationBuilt left → RefutationBuilt right → RefutationBuilt (left ∧ right)
  | implication (premise : Prop) {result : Prop} :
      RefutationBuilt result → RefutationBuilt (premise → result)
  | universal {Index : Type} {judgment : Index → Prop} :
      (∀ index, RefutationBuilt (judgment index)) → RefutationBuilt (∀ index, judgment index)
  | equivalent {preserved judgment : Prop} :
      RefutationBuilt preserved → (judgment ↔ preserved) → RefutationBuilt judgment

theorem refutation_built_is_stable {judgment : Prop} (form : RefutationBuilt judgment) :
    Stable judgment := by
  induction form with
  | refutation opponent =>
    intro doubleNegation opposed
    exact doubleNegation (fun refutesOpponent => refutesOpponent opposed)
  | decided verdict =>
    intro doubleNegation
    exact verdict.elim id (fun denied => False.elim (doubleNegation denied))
  | conjunction leftForm rightForm leftStable rightStable =>
    intro doubleNegation
    exact ⟨leftStable (fun deniesLeft => doubleNegation (fun both => deniesLeft both.1)),
      rightStable (fun deniesRight => doubleNegation (fun both => deniesRight both.2))⟩
  | implication premise resultForm resultStable =>
    intro doubleNegation supplied
    exact resultStable (fun deniesResult => doubleNegation (fun rule => deniesResult (rule supplied)))
  | universal instances instanceStable =>
    intro doubleNegation index
    exact instanceStable index
      (fun deniesInstance => doubleNegation (fun general => deniesInstance (general index)))
  | equivalent preservedForm same preservedStable =>
    intro doubleNegation
    exact same.mpr (preservedStable (fun deniesPreserved =>
      doubleNegation (fun positive => deniesPreserved (same.mp positive))))

theorem necessity_of_refutation_built_judgments_without_failure
    {Resource : Type} (domain predicate : Resource → Prop)
    (form : ∀ resource, domain resource → RefutationBuilt (predicate resource))
    (noFailure : ¬ PriorMinusOne.DecisiveFailure domain predicate) :
    PriorMinusOne.NecessaryIn domain predicate :=
  PriorMinusOne.no_failure_yields_necessity_for_stable_predicates domain predicate
    (fun resource member => refutation_built_is_stable (form resource member)) noFailure

theorem necessity_iff_no_failure_for_refutation_built_judgments
    {Resource : Type} (domain predicate : Resource → Prop)
    (form : ∀ resource, domain resource → RefutationBuilt (predicate resource)) :
    PriorMinusOne.NecessaryIn domain predicate ↔ ¬ PriorMinusOne.DecisiveFailure domain predicate :=
  ⟨PriorMinusOne.necessity_excludes_failure domain predicate,
    necessity_of_refutation_built_judgments_without_failure domain predicate form⟩

/-- A report of one of the two polarities settles the judgment only when
    a sound report of that very content is supplied. -/
theorem sound_completed_polarity_iff_excluded_middle (judgment : Prop) :
    (∃ polarity : ChapterOneFoundations.Polarity, match polarity with
      | .affirmation => judgment
      | .negation => ¬ judgment) ↔ judgment ∨ ¬ judgment := by
  constructor
  · rintro ⟨polarity, sound⟩
    cases polarity with
    | affirmation => exact Or.inl sound
    | negation => exact Or.inr sound
  · intro split
    cases split with
    | inl positive => exact ⟨.affirmation, positive⟩
    | inr negative => exact ⟨.negation, negative⟩

-- Denying this disjunction entails denying each branch, and a denial of
-- the first branch supplies the second.
theorem exhaustive_disjunction_cannot_be_refuted (proposition : Prop) :
    ¬ ¬ (proposition ∨ ¬ proposition) := by
  intro deniesBoth
  have opposite : ¬ proposition := fun positive => deniesBoth (Or.inl positive)
  exact deniesBoth (Or.inr opposite)

theorem negating_a_split_iff_negating_both_disjuncts (p q : Prop) :
    ¬ (p ∨ q) ↔ (¬ p ∧ ¬ q) := by
  constructor
  · intro denied
    exact ⟨fun positive => denied (.inl positive), fun negative => denied (.inr negative)⟩
  · rintro ⟨denyFirst, denySecond⟩ each
    exact each.elim denyFirst denySecond

-- The preparatory theorem supplies the double negation of this fixed split.
-- Evidence of stability of the split itself recovers the split.
theorem a_split_is_stable_iff_it_is_established (p : Prop) :
    Stable (p ∨ ¬ p) ↔ (p ∨ ¬ p) :=
  ⟨fun stable => stable (exhaustive_disjunction_cannot_be_refuted p),
    fun split _ => split⟩

theorem a_third_condition_cannot_deny_both_opposites {p third : Prop}
    (deniesAffirmation : third → ¬ p) (deniesDenial : third → ¬ ¬ p) : ¬ third :=
  fun obtained => deniesDenial obtained (deniesAffirmation obtained)

theorem distinct_respects_can_support_affirmation_and_denial {Respect : Type}
    {affirmative negative : Respect} (distinct : affirmative ≠ negative) :
    ∃ predicate : Respect → Prop, predicate affirmative ∧ ¬ predicate negative :=
  ⟨fun respect => affirmative = respect, rfl, distinct⟩

#print axioms exhaustive_disjunction_cannot_be_refuted
#print axioms negating_a_split_iff_negating_both_disjuncts
#print axioms a_split_is_stable_iff_it_is_established
#print axioms a_third_condition_cannot_deny_both_opposites
#print axioms distinct_respects_can_support_affirmation_and_denial
#print axioms q2_in_every_direction_iff_stability_at_each_resource
#print axioms necessity_of_refutative_judgments_without_failure
#print axioms refutation_built_is_stable
#print axioms necessity_of_refutation_built_judgments_without_failure
#print axioms necessity_iff_no_failure_for_refutation_built_judgments
#print axioms sound_completed_polarity_iff_excluded_middle

end WaslFasl.PreliminariesMinusOneAudit

namespace WaslFasl.PriorMinusOneModels.IncreasingVerification

open WaslFasl.ChapterOneFoundations

abbrev SignedReport := Judgment Nat (Nat → Prop) Unit

/-- A completed report has the polarity from Definition 8. Its correctness
    in this interpretation is measured against the proposition in its state. -/
def SoundReportAt (state : Nat) (report : SignedReport) : Prop :=
  match report.polarity with
  | .affirmation => report.content state
  | .negation => NegatedAt report.content state

-- The premise and the negated consequent of Q2 can both be soundly
-- reported. The still-undecided instance has a determinate content and
-- subject, and assessing their names from the outside does not settle it.
theorem sound_reports_do_not_settle_every_determinate_predicate (state : Nat) :
    SoundReportAt state ⟨state, NegatedAt FailureAt, (), .affirmation⟩ ∧
    SoundReportAt state ⟨state, NecessaryAt, (), .negation⟩ ∧
    ¬ (∃ polarity, SoundReportAt state
      ⟨state, fun later => Verified later state, (), polarity⟩) := by
  obtain ⟨noFailure, noNecessity⟩ := no_decisive_failure_coexists_with_negated_necessity state
  refine ⟨noFailure, noNecessity, ?_⟩
  rintro ⟨polarity, sound⟩
  let target : SignedReport := ⟨state, fun later => Verified later state, (), polarity⟩
  change SoundReportAt state target at sound
  rcases report_has_either_form target with affirmed | denied
  · unfold SoundReportAt at sound
    rw [affirmed] at sound
    exact Nat.lt_irrefl state sound
  · unfold SoundReportAt at sound
    rw [denied] at sound
    exact sound (state + 1) (Nat.le_succ state) (Nat.lt_succ_self state)

def SplitAt (resource state : Nat) : Prop :=
  Verified state resource ∨ NegatedAt (fun later => Verified later resource) state

theorem split_at_corresponding_state_not_forced (state : Nat) :
    ¬ SplitAt state state := by
  intro settled
  rcases settled with positive | negative
  · exact Nat.lt_irrefl state positive
  · exact negative (state + 1) (Nat.le_succ state) (Nat.lt_succ_self state)

-- The quantifier domain is fixed. Each instance becomes verifiable, while
-- every state leaves its corresponding instance unsettled.
theorem pointwise_unrefutability_coexists_with_negated_uniform_split (state : Nat) :
    (∀ resource, NegatedAt (NegatedAt (SplitAt resource)) state) ∧
      NegatedAt (fun stage => ∀ resource, SplitAt resource stage) state := by
  constructor
  · intro resource later _ denySplit
    obtain ⟨future, extendsState, verified⟩ :=
      each_finite_list_gets_joint_verification [resource] later
    exact denySplit future extendsState
      (.inl (verified resource (List.mem_cons_self)))
  · intro later _ uniform
    exact split_at_corresponding_state_not_forced later (uniform later)

#print axioms sound_reports_do_not_settle_every_determinate_predicate
#print axioms split_at_corresponding_state_not_forced
#print axioms pointwise_unrefutability_coexists_with_negated_uniform_split

end WaslFasl.PriorMinusOneModels.IncreasingVerification

namespace WaslFasl.PreliminariesMinusOneAudit.SplitSemantics

theorem designated_split_iff_coverage {Value : Type} (designated : Value → Prop)
    (negate : Value → Value) (join : Value → Value → Value)
    (designatesJoin : ∀ a b, designated (join a b) ↔ (designated a ∨ designated b)) :
    (∀ a, designated (join a (negate a))) ↔
      (∀ a, designated a ∨ designated (negate a)) :=
  ⟨fun covers a => (designatesJoin a (negate a)).mp (covers a),
    fun covers a => (designatesJoin a (negate a)).mpr (covers a)⟩

-- Two independent bits record support for truth and falsity. LP leaves out
-- the gap, and K3 leaves out the glut.
structure TruthStatus where
  supportsTruth : Bool
  supportsFalsity : Bool

def negate (a : TruthStatus) : TruthStatus := ⟨a.supportsFalsity, a.supportsTruth⟩

def join (a b : TruthStatus) : TruthStatus :=
  ⟨a.supportsTruth || b.supportsTruth, a.supportsFalsity && b.supportsFalsity⟩

def Designated (a : TruthStatus) : Prop := a.supportsTruth = true

theorem join_designated_iff_disjunct_designated (a b : TruthStatus) :
    Designated (join a b) ↔ (Designated a ∨ Designated b) := by
  change (a.supportsTruth || b.supportsTruth) = true ↔
    (a.supportsTruth = true ∨ b.supportsTruth = true)
  cases a.supportsTruth <;> cases b.supportsTruth <;> decide

theorem lp_keeps_split_and_allows_both_without_explosion :
    (∀ a, (Designated a ∨ Designated (negate a)) → Designated (join a (negate a))) ∧
      (∃ a b, Designated a ∧ Designated (negate a) ∧ Designated (negate b) ∧ ¬ Designated b) := by
  refine ⟨fun a covered => (join_designated_iff_disjunct_designated a (negate a)).mpr covered,
    ⟨⟨true, true⟩, ⟨false, true⟩, rfl, rfl, rfl, ?_⟩⟩
  intro impossible
  exact Bool.noConfusion impossible

theorem lp_can_designate_both_the_split_and_its_negation :
    ∃ a, Designated (join a (negate a)) ∧ Designated (negate (join a (negate a))) :=
  ⟨⟨true, true⟩, rfl, rfl⟩

theorem kleene_gap_leaves_split_and_its_negation_undesignated :
    let gap : TruthStatus := ⟨false, false⟩
    ¬ Designated (join gap (negate gap)) ∧ ¬ Designated (negate (join gap (negate gap))) := by
  exact ⟨fun impossible => Bool.noConfusion impossible,
    fun impossible => Bool.noConfusion impossible⟩

/-- Kripke negation refutes the proposition at every accessible state.
    A local decision gives the split precisely when later verification
    can be reflected back to the current state. -/
theorem forced_split_iff_local_decision_and_reflection {State : Type}
    (access : State → State → Prop) (holds : State → Prop) (current : State)
    (reflexiveHere : access current current) :
    (holds current ∨ (∀ later, access current later → ¬ holds later)) ↔
      ((holds current ∨ ¬ holds current) ∧
        (∀ later, access current later → holds later → holds current)) := by
  constructor
  · rintro (positive | denied)
    · exact ⟨.inl positive, fun _ _ _ => positive⟩
    · exact ⟨.inr (denied current reflexiveHere),
        fun later accessible positive => False.elim (denied later accessible positive)⟩
  · rintro ⟨decision, reflect⟩
    rcases decision with positive | denied
    · exact .inl positive
    · exact .inr (fun later accessible positive => denied (reflect later accessible positive))

/-- For Boolean valuations on a decidable preorder, the split is valid at
    the given state for every persistent valuation exactly when every
    accessible state also accesses the initial one. -/
theorem uniform_boolean_split_iff_reverse_accessibility {State : Type}
    (access : State → State → Prop) (reflexive : ∀ state, access state state)
    (transitive : ∀ {a b c}, access a b → access b c → access a c)
    (decidesAccess : (a b : State) → Decidable (access a b))
    (current : State) :
    (∀ v : State → Bool,
      (∀ a b, access a b → v a = true → v b = true) →
        (v current = true ∨ (∀ later, access current later → ¬ (v later = true)))) ↔
      (∀ later, access current later → access later current) := by
  constructor
  · intro split later reachable
    let above (state : State) := @decide (access later state) (decidesAccess later state)
    have fromTrue (state : State) (value : above state = true) : access later state :=
      @of_decide_eq_true (access later state) (decidesAccess later state) value
    have toTrue (state : State) (path : access later state) : above state = true :=
      @decide_eq_true (access later state) (decidesAccess later state) path
    have monotone (a b : State) (path : access a b) (value : above a = true) : above b = true :=
      toTrue b (transitive (fromTrue a value) path)
    rcases split above monotone with positive | denied
    · exact fromTrue current positive
    · exact False.elim (denied later reachable (toTrue later (reflexive later)))
  · intro reversed v monotone
    apply (forced_split_iff_local_decision_and_reflection
      access (fun state => v state = true) current (reflexive current)).mpr
    refine ⟨?_, fun later reachable positive => monotone later current (reversed later reachable) positive⟩
    cases v current with
    | false => exact .inr (fun impossible => Bool.noConfusion impossible)
    | true => exact .inl rfl

/-- Allowing arbitrary propositional valuations also requires a separate
    decision principle. Constant valuations recover that principle at any
    reflexive state, even a state with no strict extensions. -/
theorem uniform_propositional_split_iff_decision_and_reverse_accessibility {State : Type}
    (access : State → State → Prop) (reflexive : ∀ state, access state state)
    (transitive : ∀ {a b c}, access a b → access b c → access a c)
    (current : State) :
    (∀ v : State → Prop, (∀ a b, access a b → v a → v b) →
      (v current ∨ (∀ later, access current later → ¬ v later))) ↔
      ((∀ p : Prop, p ∨ ¬ p) ∧ (∀ later, access current later → access later current)) := by
  constructor
  · intro uniform
    constructor
    · intro p
      have settled := uniform (fun _ => p) (fun _ _ _ positive => positive)
      exact ((forced_split_iff_local_decision_and_reflection
        access (fun _ => p) current (reflexive current)).mp settled).1
    · intro later reachable
      have settled := uniform (access later) (fun _ _ extension reached =>
        transitive reached extension)
      rcases settled with back | denied
      · exact back
      · exact False.elim (denied later reachable (reflexive later))
  · rintro ⟨decision, reversed⟩ v monotone
    exact (forced_split_iff_local_decision_and_reflection access v current (reflexive current)).mpr
      ⟨decision (v current), fun later reachable positive =>
        monotone later current (reversed later reachable) positive⟩

#print axioms designated_split_iff_coverage
#print axioms lp_keeps_split_and_allows_both_without_explosion
#print axioms lp_can_designate_both_the_split_and_its_negation
#print axioms kleene_gap_leaves_split_and_its_negation_undesignated
#print axioms forced_split_iff_local_decision_and_reflection
#print axioms uniform_boolean_split_iff_reverse_accessibility
#print axioms uniform_propositional_split_iff_decision_and_reverse_accessibility

end WaslFasl.PreliminariesMinusOneAudit.SplitSemantics

namespace WaslFasl.PreliminariesMinusOneAudit.Derivability

open WaslFasl.PriorMinusOneModels.IncreasingVerification (Verified NegatedAt FailureAt
  no_decisive_failure_coexists_with_negated_necessity verification_is_preserved)

inductive Formula where
  | atom (resource : Nat)
  | bottom
  | implies (antecedent consequent : Formula)
  | both (first second : Formula)
  | either (first second : Formula)
  | all (body : Nat → Formula)
  | exists_ (body : Nat → Formula)

def Formula.negation (formula : Formula) : Formula := .implies formula .bottom

def Forces : Formula → Nat → Prop
  | .atom resource, state => Verified state resource
  | .bottom, _ => False
  | .implies first second, state =>
    ∀ later, state ≤ later → Forces first later → Forces second later
  | .both first second, state => Forces first state ∧ Forces second state
  | .either first second, state => Forces first state ∨ Forces second state
  | .all body, state => ∀ resource, Forces (body resource) state
  | .exists_ body, state => ∃ resource, Forces (body resource) state

theorem forces_persist {formula : Formula} {state later : Nat} (extendsState : state ≤ later)
    (forced : Forces formula state) : Forces formula later := by
  induction formula generalizing state later with
  | atom => exact verification_is_preserved extendsState forced
  | bottom => exact forced
  | implies _ _ _ _ =>
    intro future extendsLater antecedent
    exact forced future (Nat.le_trans extendsState extendsLater) antecedent
  | both _ _ first second =>
    exact ⟨first extendsState forced.1, second extendsState forced.2⟩
  | either _ _ first second =>
    exact forced.elim (fun holds => Or.inl (first extendsState holds))
      (fun holds => Or.inr (second extendsState holds))
  | all _ perResource =>
    exact fun resource => perResource resource extendsState (forced resource)
  | exists_ _ perResource =>
    obtain ⟨resource, holds⟩ := forced
    exact ⟨resource, perResource resource extendsState holds⟩

-- This fragment admits the book's constructive uses of witness introduction,
-- universal instantiation, conjunction, explicit divisions, and preserved
-- reductio (ت3 in the presence of its prior positive derivation).
inductive Derivation : List Formula → Formula → Prop where
  | given {assumptions formula} : formula ∈ assumptions → Derivation assumptions formula
  | weaken {assumptions formula extra} :
    Derivation assumptions formula → Derivation (extra :: assumptions) formula
  | cut {assumptions premise formula} :
    Derivation assumptions premise → Derivation (premise :: assumptions) formula →
      Derivation assumptions formula
  | impliesIntro {assumptions first second} :
    Derivation (first :: assumptions) second → Derivation assumptions (.implies first second)
  | impliesElim {assumptions first second} :
    Derivation assumptions (.implies first second) → Derivation assumptions first →
      Derivation assumptions second
  | bottomElim {assumptions formula} :
    Derivation assumptions .bottom → Derivation assumptions formula
  | bothIntro {assumptions first second} :
    Derivation assumptions first → Derivation assumptions second →
      Derivation assumptions (.both first second)
  | firstOfBoth {assumptions first second} :
    Derivation assumptions (.both first second) → Derivation assumptions first
  | secondOfBoth {assumptions first second} :
    Derivation assumptions (.both first second) → Derivation assumptions second
  | eitherLeft {assumptions first second} :
    Derivation assumptions first → Derivation assumptions (.either first second)
  | eitherRight {assumptions first second} :
    Derivation assumptions second → Derivation assumptions (.either first second)
  | eitherElim {assumptions first second formula} :
    Derivation assumptions (.either first second) → Derivation (first :: assumptions) formula →
      Derivation (second :: assumptions) formula → Derivation assumptions formula
  | allIntro {assumptions body} :
    (∀ resource, Derivation assumptions (body resource)) →
      Derivation assumptions (.all body)
  | allElim {assumptions body} (resource : Nat) :
    Derivation assumptions (.all body) → Derivation assumptions (body resource)
  | existsIntro {assumptions body} (resource : Nat) :
    Derivation assumptions (body resource) → Derivation assumptions (.exists_ body)
  | existsElim {assumptions body formula} :
    Derivation assumptions (.exists_ body) →
      (∀ resource, Derivation (body resource :: assumptions) formula) →
        Derivation assumptions formula
  | preservedReductio {assumptions formula} :
    Derivation assumptions formula →
      Derivation (formula.negation :: assumptions) .bottom → Derivation assumptions formula

-- The sole admitted principle is available for every formula in every context.
theorem noncontradiction_in_context (assumptions : List Formula) (formula : Formula) :
    Derivation assumptions (Formula.negation (.both formula formula.negation)) := by
  apply Derivation.impliesIntro
  have pair : Derivation (.both formula formula.negation :: assumptions)
      (.both formula formula.negation) := Derivation.given (List.Mem.head assumptions)
  exact Derivation.impliesElim (Derivation.secondOfBoth pair) (Derivation.firstOfBoth pair)

-- Preparatory theorem for Q2, steps 1–4. The fixed split is introduced
-- twice, once from the temporary affirmation and once from its refutation.
theorem double_negated_split_is_derivable (assumptions : List Formula) (p : Formula) :
    Derivation assumptions (Formula.either p p.negation).negation.negation := by
  let split := Formula.either p p.negation
  let context := split.negation :: assumptions
  change Derivation assumptions (split.negation.negation)
  apply Derivation.impliesIntro
  have deniesSplit : Derivation context split.negation := .given List.mem_cons_self
  have deniesFirst : Derivation context p.negation := by
    apply Derivation.impliesIntro
    have first : Derivation (p :: context) p := .given List.mem_cons_self
    exact Derivation.impliesElim (Derivation.weaken deniesSplit) (Derivation.eitherLeft first)
  exact Derivation.impliesElim deniesSplit (Derivation.eitherRight deniesFirst)

private def Satisfied (assumptions : List Formula) (state : Nat) : Prop :=
  ∀ formula ∈ assumptions, Forces formula state

private theorem satisfy_cons {state : Nat} {formula : Formula} {assumptions : List Formula}
    (forced : Forces formula state) (satisfied : Satisfied assumptions state) :
    Satisfied (formula :: assumptions) state := by
  intro item membership
  cases membership with
  | head => exact forced
  | tail _ priorMembership => exact satisfied item priorMembership

theorem derivation_preserves_forcing {assumptions : List Formula} {formula : Formula}
    (proof : Derivation assumptions formula) {state : Nat}
    (satisfied : Satisfied assumptions state) : Forces formula state := by
  induction proof generalizing state with
  | given membership => exact satisfied _ membership
  | weaken _ previous => exact previous (fun item membership =>
      satisfied item (List.Mem.tail _ membership))
  | cut _ _ premise rest => exact rest (satisfy_cons (premise satisfied) satisfied)
  | impliesIntro _ consequent =>
    intro later extendsState antecedent
    exact consequent (satisfy_cons antecedent (fun item membership =>
      forces_persist extendsState (satisfied item membership)))
  | impliesElim _ _ implication antecedent =>
    exact implication satisfied state (Nat.le_refl state) (antecedent satisfied)
  | bottomElim _ contradiction => exact False.elim (contradiction satisfied)
  | bothIntro _ _ first second => exact ⟨first satisfied, second satisfied⟩
  | firstOfBoth _ combined => exact (combined satisfied).1
  | secondOfBoth _ combined => exact (combined satisfied).2
  | eitherLeft _ first => exact Or.inl (first satisfied)
  | eitherRight _ second => exact Or.inr (second satisfied)
  | eitherElim _ _ _ divided first second =>
    exact (divided satisfied).elim
      (fun holds => first (satisfy_cons holds satisfied))
      (fun holds => second (satisfy_cons holds satisfied))
  | allIntro _ universal => exact fun resource => universal resource satisfied
  | allElim resource _ universal => exact universal satisfied resource
  | existsIntro resource _ witness => exact ⟨resource, witness satisfied⟩
  | existsElim _ _ witnessed perResource =>
    obtain ⟨resource, witness⟩ := witnessed satisfied
    exact perResource resource (satisfy_cons witness satisfied)
  | preservedReductio _ _ original _ => exact original satisfied

-- Later lemma proofs may use any earlier lemma already added to the context.
-- This records well-ordered addition without an unproved extra premise.
inductive DerivedContext (base : List Formula) : List Formula → Prop where
  | start : DerivedContext base base
  | add {assumptions formula} :
    DerivedContext base assumptions → Derivation assumptions formula →
      DerivedContext base (formula :: assumptions)

private theorem intermediate_lemmas_preserve_forcing {base assumptions : List Formula}
    (extended : DerivedContext base assumptions) {state : Nat}
    (satisfied : Satisfied base state) : Satisfied assumptions state := by
  induction extended with
  | start => exact satisfied
  | add _ proof prior =>
    exact satisfy_cons (derivation_preserves_forcing proof prior) prior

def noDecisiveFailure : Formula :=
  Formula.negation (.exists_ (fun resource => (Formula.atom resource).negation))
def necessary : Formula := .all Formula.atom

theorem no_decisive_failure_forced (state : Nat) : Forces noDecisiveFailure state := by
  change NegatedAt FailureAt state
  exact (no_decisive_failure_coexists_with_negated_necessity state).1

theorem necessity_not_forced (state : Nat) : ¬ Forces necessary state := by
  intro uniform
  exact Nat.lt_irrefl state (uniform state)

private def counterexample_state : Satisfied [noDecisiveFailure] 0 :=
  satisfy_cons (no_decisive_failure_forced 0)
    (fun _ membership => nomatch membership)

-- The formula is a full-domain instance of Q2, not a subclaim about a
-- selected class of predicates. Any claimed uniform proof must yield it.
theorem q2_instance_is_not_derivable :
    ¬ Derivation [] (.implies noDecisiveFailure necessary) := by
  intro alleged
  have forced := derivation_preserves_forcing alleged
    (state := 0) (fun _ membership => nomatch membership)
  exact necessity_not_forced 0 (forced 0 (Nat.le_refl 0) (no_decisive_failure_forced 0))

theorem no_number_of_derived_lemmas_repairs_q2 {assumptions : List Formula}
    (extended : DerivedContext [noDecisiveFailure] assumptions) :
    ¬ Derivation assumptions necessary := by
  intro alleged
  have satisfied := intermediate_lemmas_preserve_forcing extended counterexample_state
  exact necessity_not_forced 0 (derivation_preserves_forcing alleged satisfied)

theorem excluded_middle_for_atom_is_not_derivable (resource : Nat) :
    ¬ Derivation [] (.either (.atom resource) (Formula.atom resource).negation) := by
  intro alleged
  have forced := derivation_preserves_forcing alleged
    (state := resource) (fun _ membership => nomatch membership)
  change Verified resource resource ∨ NegatedAt (fun state => Verified state resource) resource at forced
  rcases forced with positive | negative
  · exact Nat.lt_irrefl resource positive
  · exact negative (resource + 1) (Nat.le_succ resource) (Nat.lt_succ_self resource)

theorem arbitrary_positive_atom_cannot_be_stabilized (resource : Nat) :
    ¬ Derivation [] (.implies (Formula.atom resource).negation.negation (.atom resource)) := by
  intro alleged
  have forced := derivation_preserves_forcing alleged
    (state := resource) (fun _ membership => nomatch membership)
  have doubleNegation : Forces (Formula.atom resource).negation.negation resource := by
    intro later extendsResource denial
    exact no_decisive_failure_forced resource later extendsResource ⟨resource, denial⟩
  exact Nat.lt_irrefl resource (forced resource (Nat.le_refl resource) doubleNegation)

#print axioms noncontradiction_in_context
#print axioms double_negated_split_is_derivable
#print axioms forces_persist
#print axioms derivation_preserves_forcing
#print axioms no_decisive_failure_forced
#print axioms necessity_not_forced
#print axioms q2_instance_is_not_derivable
#print axioms no_number_of_derived_lemmas_repairs_q2
#print axioms excluded_middle_for_atom_is_not_derivable
#print axioms arbitrary_positive_atom_cannot_be_stabilized

end WaslFasl.PreliminariesMinusOneAudit.Derivability

-- Proposed reading with the original second postulate explicitly supplied.
universe u

namespace WaslFasl.PreliminariesMinusOneDraft.Q2FromScratch

theorem decisive_failure_exclusion_implies_necessity
    (excludedMiddle : ∀ proposition : Prop, proposition ∨ ¬ proposition)
    {Resource : Type u} (domain predicate : Resource → Prop)
    (noFailure : ¬ ∃ resource, domain resource ∧ ¬ predicate resource) :
    ∀ resource, domain resource → predicate resource := by
  intro resource member
  cases excludedMiddle (predicate resource) with
  | inl established => exact established
  | inr denied =>
    exact False.elim (noFailure ⟨resource, member, denied⟩)

-- Truth values obtained by case analysis prove the indicated result in a
-- two-valued interpretation. Exhaustiveness is a premise of applying that
-- interpretation to each arbitrary proposition of the original scope.
theorem two_values_represent_all_propositions_iff_excluded_middle :
    (∀ proposition : Prop, ∃ value : Bool, proposition ↔ value = true) ↔
      (∀ proposition : Prop, proposition ∨ ¬ proposition) := by
  constructor
  · intro representation proposition
    obtain ⟨value, represents⟩ := representation proposition
    cases value with
    | false =>
      right
      intro established
      exact Bool.noConfusion (represents.mp established)
    | true => exact Or.inl (represents.mpr rfl)
  · intro split proposition
    cases split proposition with
    | inl established => exact ⟨true, fun _ => rfl, fun _ => established⟩
    | inr denied =>
      refine ⟨false, fun established => False.elim (denied established), ?_⟩
      intro disagreement
      exact Bool.noConfusion disagreement

#print axioms decisive_failure_exclusion_implies_necessity
#print axioms two_values_represent_all_propositions_iff_excluded_middle

end WaslFasl.PreliminariesMinusOneDraft.Q2FromScratch

namespace WaslFasl.PreliminariesMinusOneAudit.Diaconescu

def Left (p : Prop) (x : Bool) : Prop := x = false ∨ p
def Right (p : Prop) (x : Bool) : Prop := x = true ∨ p

def SameMembers (p : Prop) : Prop := ∀ x, Left p x ↔ Right p x

/-- Each predicate has a known inhabitant. Coherence asks for equal selections
    when the two predicates have the same members. -/
def CoherentSelections (p : Prop) : Prop :=
  ∃ first second, Left p first ∧ Right p second ∧ (SameMembers p → first = second)

theorem coherent_selections_iff_excluded_middle (p : Prop) :
    CoherentSelections p ↔ p ∨ ¬ p := by
  constructor
  · rintro ⟨first, second, left, right, coherent⟩
    by_cases same : first = second
    · have rightAtFirst : Right p first := same.symm ▸ right
      apply Or.inl
      rcases left with firstFalse | established
      · rcases rightAtFirst with firstTrue | established
        · exact Bool.noConfusion (firstFalse.symm.trans firstTrue)
        · exact established
      · exact established
    · apply Or.inr
      intro established
      exact same (coherent (fun _ =>
        ⟨fun _ => Or.inr established, fun _ => Or.inr established⟩))
  · intro split
    rcases split with established | denied
    · exact ⟨false, false, Or.inl rfl, Or.inr established, fun _ => rfl⟩
    · exact ⟨false, true, Or.inl rfl, Or.inl rfl, fun sameMembers => by
        rcases (sameMembers false).mp (Or.inl rfl) with equal | established
        · exact equal
        · exact False.elim (denied established)⟩

theorem uniform_coherence_iff_uniform_stability :
    (∀ p, CoherentSelections p) ↔ (∀ p, Stable p) := by
  constructor
  · intro coherent
    exact PriorMinusOne.universal_dne_iff_excluded_middle.mpr
      (fun p => (coherent_selections_iff_excluded_middle p).mp (coherent p))
  · intro stable p
    exact (coherent_selections_iff_excluded_middle p).mpr
      (PriorMinusOne.universal_dne_iff_excluded_middle.mp stable p)

theorem matching_members_do_not_force_arbitrary_witnesses_to_agree :
    ¬ (∀ p first second, Left p first → Right p second →
      SameMembers p → first = second) := by
  intro claim
  have sameMembers : SameMembers True :=
    fun _ => ⟨fun _ => Or.inr True.intro, fun _ => Or.inr True.intro⟩
  exact Bool.noConfusion (claim True false true (Or.inl rfl) (Or.inl rfl) sameMembers)

abbrev Selection := ∀ s : Bool → Prop, (∃ x, s x) → {x : Bool // s x}

abbrev PredicateExtensionality :=
  ∀ {s t : Bool → Prop}, (∀ x, s x ↔ t x) → s = t

/-- One selector on all inhabited predicates of the two-element type. -/
structure ExtensionalBoolSelector where
  select : Selection
  agrees : ∀ (s t : Bool → Prop) (hs : ∃ x, s x) (ht : ∃ x, t x),
    (∀ x, s x ↔ t x) → (select s hs).val = (select t ht).val

def pickBool (s : Bool → Prop) (hs : ∃ x, s x) :
    Decidable (s false) → {x : Bool // s x}
  | .isTrue member => ⟨false, member⟩
  | .isFalse absent => ⟨true, by
      obtain ⟨x, member⟩ := hs
      cases x with
      | false => exact False.elim (absent member)
      | true => exact member⟩

theorem pickBool_agrees {s t : Bool → Prop} (hs : ∃ x, s x) (ht : ∃ x, t x)
    (ds : Decidable (s false)) (dt : Decidable (t false)) (same : s false ↔ t false) :
    (pickBool s hs ds).val = (pickBool t ht dt).val := by
  cases ds with
  | isTrue left =>
    cases dt with
    | isTrue _ => rfl
    | isFalse denied => exact False.elim (denied (same.mp left))
  | isFalse denied =>
    cases dt with
    | isTrue right => exact False.elim (denied (same.mpr right))
    | isFalse _ => rfl

def selectorFromDecisions (decisions : ∀ p : Prop, Decidable p) :
    ExtensionalBoolSelector where
  select s hs := pickBool s hs (decisions (s false))
  agrees s t hs ht same := pickBool_agrees hs ht (decisions (s false)) (decisions (t false)) (same false)

def decisionsFromSelector (selector : ExtensionalBoolSelector) (p : Prop) : Decidable p :=
  let left := selector.select (Left p) ⟨false, Or.inl rfl⟩
  let right := selector.select (Right p) ⟨true, Or.inl rfl⟩
  if equal : left.val = right.val then
    .isTrue (by
      have member : Right p left.val := equal.symm ▸ right.property
      rcases left.property with atFalse | established
      · rcases member with atTrue | established
        · exact Bool.noConfusion (atFalse.symm.trans atTrue)
        · exact established
      · exact established)
  else
    .isFalse (fun established => equal (selector.agrees _ _ _ _
      (fun _ => ⟨fun _ => Or.inr established, fun _ => Or.inr established⟩)))

#print axioms pickBool_agrees
#print axioms selectorFromDecisions
#print axioms decisionsFromSelector

private theorem selected_values_agree (select : Selection) {s t : Bool → Prop}
    (hs : ∃ x, s x) (ht : ∃ x, t x) (equal : s = t) :
    (select s hs).val = (select t ht).val := by
  cases equal
  rfl

theorem selection_and_extensionality_supply_coherence
    (select : Selection) (ext : PredicateExtensionality) (p : Prop) :
    CoherentSelections p := by
  let hs : ∃ x, Left p x := ⟨false, Or.inl rfl⟩
  let ht : ∃ x, Right p x := ⟨true, Or.inl rfl⟩
  let first := select (Left p) hs
  let second := select (Right p) ht
  exact ⟨first.val, second.val, first.property, second.property,
    fun sameMembers => selected_values_agree select hs ht (ext sameMembers)⟩

theorem q2_from_coherent_selections (coherent : ∀ p, CoherentSelections p)
    {Resource : Type u} (domain predicate : Resource → Prop)
    (noFailure : ¬ ∃ x, domain x ∧ ¬ predicate x) :
    ∀ x, domain x → predicate x :=
  PreliminariesMinusOneDraft.Q2FromScratch.decisive_failure_exclusion_implies_necessity
    (fun p => (coherent_selections_iff_excluded_middle p).mp (coherent p))
    domain predicate noFailure

#print axioms coherent_selections_iff_excluded_middle
#print axioms uniform_coherence_iff_uniform_stability
#print axioms matching_members_do_not_force_arbitrary_witnesses_to_agree
#print axioms selection_and_extensionality_supply_coherence
#print axioms q2_from_coherent_selections

end WaslFasl.PreliminariesMinusOneAudit.Diaconescu

namespace WaslFasl.PriorMinusOneModels.TerminalVerification

def Extends (current later : Bool) : Prop := current = false ∨ later = true

def NegatedAt (p : Bool → Prop) (state : Bool) : Prop :=
  ∀ later, Extends state later → ¬ p later

theorem terminal_reachable (state : Bool) : Extends state true := Or.inr rfl

theorem terminal_has_no_further_state {later : Bool} (extension : Extends true later) :
    later = true := by
  rcases extension with impossible | same
  · exact Bool.noConfusion impossible
  · exact same

/-- With monotone verification and a decided terminal verdict, one can settle
    whether a proposition is decisively denied or double-negated at any state. -/
theorem terminal_decision_gives_weak_excluded_middle (p : Bool → Prop)
    (persists : ∀ current later, Extends current later → p current → p later)
    (terminalDecision : p true ∨ ¬ p true) (state : Bool) :
    NegatedAt p state ∨ NegatedAt (NegatedAt p) state := by
  rcases terminalDecision with established | denied
  · exact Or.inr (fun later _ negative => negative true (terminal_reachable later) established)
  · exact Or.inl (fun later _ positive =>
      denied (persists later true (terminal_reachable later) positive))

theorem terminal_decisions_give_double_negation_shift {Resource : Type}
    (predicate : Resource → Bool → Prop)
    (terminalDecisions : ∀ resource, predicate resource true ∨ ¬ predicate resource true)
    (state : Bool)
    (pointwise : ∀ resource, NegatedAt (NegatedAt (predicate resource)) state) :
    NegatedAt (NegatedAt (fun later => ∀ resource, predicate resource later)) state := by
  have terminalProof (resource : Resource) : predicate resource true := by
    rcases terminalDecisions resource with established | denied
    · exact established
    · have deniedAtTerminal : NegatedAt (predicate resource) true := by
        intro future extension positive
        exact denied ((terminal_has_no_further_state extension) ▸ positive)
      exact False.elim (pointwise resource true (terminal_reachable state) deniedAtTerminal)
  intro later _ deniedUniversal
  exact deniedUniversal true (terminal_reachable later) terminalProof

def Verified (state : Bool) : Prop := state = true

theorem decidable_verification_can_fail_to_reflect :
    (∀ state, Verified state ∨ ¬ Verified state) ∧
    (∀ earlier later, Extends earlier later → Verified earlier → Verified later) ∧
    ¬ (∀ later, Extends false later → Verified later → Verified false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro state
    cases state
    · exact .inr (fun impossible => Bool.noConfusion impossible)
    · exact .inl rfl
  · intro earlier later path positive
    rcases path with earlierFalse | laterTrue
    · exact False.elim (Bool.noConfusion (earlierFalse.symm.trans positive))
    · exact laterTrue
  · intro reflect
    exact Bool.noConfusion (reflect true (terminal_reachable false) rfl)

def NecessityAt (state : Bool) : Prop :=
  ∀ later, Extends state later → ∀ _ : Unit, Verified later

theorem terminal_settlement_leaves_a_singleton_q2_instance_unverified :
    NegatedAt (fun state => ∃ _ : Unit, NegatedAt Verified state) false ∧
    NegatedAt (NegatedAt NecessityAt) false ∧
    NecessityAt true ∧ ¬ NecessityAt false := by
  have terminalNecessity : NecessityAt true :=
    fun _ extension _ => terminal_has_no_further_state extension
  refine ⟨?_, ?_, terminalNecessity, ?_⟩
  · rintro later _ ⟨_, denied⟩
    exact denied true (terminal_reachable later) rfl
  · intro later _ denied
    exact denied true (terminal_reachable later) terminalNecessity
  · intro necessary
    exact Bool.noConfusion (necessary false (Or.inl rfl) ())

#print axioms terminal_decision_gives_weak_excluded_middle
#print axioms terminal_decisions_give_double_negation_shift
#print axioms terminal_settlement_leaves_a_singleton_q2_instance_unverified
#print axioms decidable_verification_can_fail_to_reflect

end WaslFasl.PriorMinusOneModels.TerminalVerification

namespace WaslFasl.PreliminariesMinusOneAudit.SignedOpposition

def Holds (p : Prop) : Bool → Prop
  | true => p
  | false => ¬ p

theorem reversing_the_report_twice_preserves_sign (sign : Bool) :
    !(!sign) = sign := by
  cases sign <;> rfl

theorem opposite_truth_excludes_the_truth_of_the_report (p : Prop) (sign : Bool) :
    Holds p (!sign) → ¬ Holds p sign := by
  cases sign
  · exact fun positive negative => negative positive
  · exact fun negative positive => negative positive

theorem reversing_an_object_language_report_is_complete_iff_stability (p : Prop) :
    (∀ sign, ¬ Holds p sign → Holds p (!sign)) ↔ Stable p := by
  constructor
  · intro complete
    exact complete false
  · intro stable sign
    cases sign
    · exact stable
    · exact id

open PriorMinusOneModels.TerminalVerification (Extends NegatedAt Verified terminal_reachable)

def HoldsAt (sign : Bool) (state : Bool) : Prop :=
  match sign with
  | true => Verified state
  | false => NegatedAt Verified state

theorem reversed_sign_and_exclusion_leave_positive_truth_open :
    (∀ sign : Bool, !(!sign) = sign) ∧
    (∀ sign state, ¬ (HoldsAt sign state ∧ HoldsAt (!sign) state)) ∧
    (∀ state, HoldsAt false state ↔ NegatedAt (HoldsAt true) state) ∧
    NegatedAt (HoldsAt false) false ∧ ¬ HoldsAt true false := by
  refine ⟨reversing_the_report_twice_preserves_sign, ?_, fun _ => Iff.rfl, ?_, ?_⟩
  · intro sign state both
    have reflexive : Extends state state := by
      cases state
      · exact Or.inl rfl
      · exact Or.inr rfl
    cases sign
    · exact both.1 state reflexive both.2
    · exact both.2 state reflexive both.1
  · intro later _ denied
    exact denied true (terminal_reachable later) rfl
  · intro positive
    exact Bool.noConfusion positive

#print axioms reversing_the_report_twice_preserves_sign
#print axioms opposite_truth_excludes_the_truth_of_the_report
#print axioms reversing_an_object_language_report_is_complete_iff_stability
#print axioms reversed_sign_and_exclusion_leave_positive_truth_open

end WaslFasl.PreliminariesMinusOneAudit.SignedOpposition

namespace WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes

namespace ThreeValue

inductive Value where
  | bottom | middle | top

open Value

def rank : Value → Nat
  | bottom => 0
  | middle => 1
  | top => 2

def meet (a b : Value) : Value := if rank a ≤ rank b then a else b
def join (a b : Value) : Value := if rank a ≤ rank b then b else a

def implies (antecedent consequent : Value) : Value :=
  if rank antecedent ≤ rank consequent then top else consequent

def neg (value : Value) : Value := implies value bottom

theorem meet_distributes_over_join (a b c : Value) :
    meet a (join b c) = join (meet a b) (meet a c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The implication is the relative pseudocomplement for this meet. -/
theorem implication_residuates (a b c : Value) :
    rank (meet a b) ≤ rank c ↔ rank b ≤ rank (implies a c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem noncontradiction (a : Value) :
    meet a (neg a) = bottom ∧ neg (meet a (neg a)) = top := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem middle_bounds : neg middle = bottom ∧ neg bottom = top ∧
    join middle (neg middle) = middle ∧ middle ≠ top :=
  ⟨rfl, rfl, rfl, fun h => nomatch h⟩

/-- On one fully admitted resource both quantifiers reduce to their one instance. -/
theorem singleton_q2_fails :
    let noFailure := neg (meet top (neg middle))
    let necessary := implies top middle
    noFailure = top ∧ necessary = middle ∧
      implies noFailure necessary = middle ∧ implies noFailure necessary ≠ top :=
  ⟨rfl, rfl, rfl, fun h => nomatch h⟩

#print axioms meet_distributes_over_join
#print axioms implication_residuates
#print axioms noncontradiction
#print axioms middle_bounds
#print axioms singleton_q2_fails

end ThreeValue

theorem bilateral_double_negation (assertion rejection : F → Prop) (neg : F → F)
    (assertNeg : ∀ p, assertion (neg p) ↔ rejection p)
    (rejectNeg : ∀ p, rejection (neg p) ↔ assertion p) (p : F) :
    assertion (neg (neg p)) ↔ assertion p :=
  (assertNeg (neg p)).trans (rejectNeg p)

theorem eliminate_decided_disjunct {p q : Prop} (split : p ∨ q) (deny : ¬ p) : q :=
  split.elim (fun h => (deny h).elim) id

/-- A root with three terminal extensions, forcing A, B and C respectively. -/
inductive ForkWorld where
  | root | a | b | c

private abbrev ForkImp (p q : ForkWorld → Prop) (w : ForkWorld) :=
  ∀ v, (w = .root ∨ w = v) → p v → q v

private abbrev ForkNotA := ForkImp (· = .a) (fun _ => False)

theorem harrop_internalization_fails_at_root :
    ForkImp ForkNotA (fun w => w = .b ∨ w = .c) .root ∧
    ¬ (ForkImp ForkNotA (· = .b) .root ∨ ForkImp ForkNotA (· = .c) .root) := by
  constructor
  · intro w _ denied
    cases w with
    | root => exact (denied .a (.inl rfl) rfl).elim
    | a => exact (denied .a (.inr rfl) rfl).elim
    | b => exact .inl rfl
    | c => exact .inr rfl
  · have atLeaf {w : ForkWorld} (terminal : w ≠ .root) (other : w ≠ .a) :
        ForkNotA w := by
      intro v reached atA
      exact reached.elim terminal (fun same => other (same.trans atA))
    intro split
    rcases split with left | right
    · have bad := left .c (.inl rfl) (atLeaf (by intro h; cases h) (by intro h; cases h))
      cases bad
    · have bad := right .b (.inl rfl) (atLeaf (by intro h; cases h) (by intro h; cases h))
      cases bad

/-- Instantiate admissibility with the substitution of truth constants. -/
theorem admissible_rule_preserves_boolean_truth {F Subst Val : Type}
    (provable : F → Prop) (subst : Subst → F → F) (truth : Val → F → Prop)
    (constants : Val → Subst)
    (ground : ∀ v f, provable (subst (constants v) f) ↔ truth v f)
    (premises : List F) (conclusion : F)
    (admissible : ∀ s, (∀ f ∈ premises, provable (subst s f)) → provable (subst s conclusion))
    (v : Val) (truePremises : ∀ f ∈ premises, truth v f) : truth v conclusion :=
  (ground v conclusion).mp
    (admissible (constants v) (fun f member => (ground v f).mpr (truePremises f member)))

/-- Finite uses of excluded middle, regarded as extra assumptions. -/
def SplitAssumptions : List Prop → Prop
  | [] => True
  | p :: rest => (p ∨ ¬ p) ∧ SplitAssumptions rest

theorem finite_splits_yield_double_negation (ps : List Prop) (p : Prop)
    (derive : SplitAssumptions ps → p) : ¬ ¬ p := by
  have dense : ¬ ¬ SplitAssumptions ps := by
    clear derive
    induction ps with
    | nil => exact fun denied => denied True.intro
    | cons a rest ih =>
      intro denied
      apply ih
      intro tail
      exact exhaustive_disjunction_cannot_be_refuted a (fun split => denied ⟨split, tail⟩)
  exact fun denied => dense (fun assumptions => denied (derive assumptions))

theorem finite_splits_reflect_absurdity (ps : List Prop) (derive : SplitAssumptions ps → False) :
    False := finite_splits_yield_double_negation ps False derive id

#print axioms harrop_internalization_fails_at_root
#print axioms admissible_rule_preserves_boolean_truth
#print axioms lk_split
#print axioms bilateral_double_negation
#print axioms eliminate_decided_disjunct
#print axioms finite_splits_yield_double_negation
#print axioms finite_splits_reflect_absurdity

end WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes

namespace WaslFasl.PriorMinusOne.Completion

open T3

-- ق٥. The input context consists of premises whose origin is left open.
-- All three certificates are produced with the same context and conclusion.
theorem q5_transform_without_foundational_judgment {Γ : List Formula} {p : Formula}
    (proof : Derivation Γ p) :
    ∃ converted : Derivation Γ p,
      converted = .t3 proof (extended_contradiction proof) ∧
      erase_t3 converted = erase_t3 proof :=
  ⟨preservation_transform proof, rfl, erasing_the_transform_recovers_original proof⟩

theorem denying_conversion_conflicts_with_existing_certificate {Γ : List Formula} {p : Formula}
    (proof : Derivation Γ p)
    (denial : ¬ ∃ converted : Derivation Γ p,
      converted = .t3 proof (extended_contradiction proof) ∧
      erase_t3 converted = erase_t3 proof) : False :=
  denial (q5_transform_without_foundational_judgment proof)

theorem completion_of_proof_compatible_with_endless_sources :
    (∃ proof : Derivation [Formula.atom 0] (Formula.atom 0),
      ∃ converted : Derivation [Formula.atom 0] (Formula.atom 0),
        converted = .t3 proof (extended_contradiction proof) ∧
        erase_t3 converted = erase_t3 proof) ∧
    (∀ n : Nat, ∃ previous, PriorTwo.regressEdge previous n) :=
  ⟨⟨.premise List.mem_cons_self, q5_transform_without_foundational_judgment
      (.premise List.mem_cons_self)⟩, fun n => ⟨n + 1, rfl⟩⟩

section Dependency

variable {Node : Type} (dependency : Node → Node → Prop) (conversion conclusion : Node)

private abbrev Path {Node : Type} (edge : Node → Node → Prop) := PriorTwo.TransferPath edge

private def addedUse (first last : Node) : Prop :=
  dependency first last ∨ (first = conversion ∧ last = conclusion)

private def reaches (first last : Node) : Prop :=
  first = last ∨ Path dependency first last

private theorem appendPath {first middle last : Node}
    (prefixPath : Path dependency first middle) (suffixPath : Path dependency middle last) :
    Path dependency first last := by
  induction suffixPath with
  | edge edge => exact .extend prefixPath edge
  | extend _ edge ih => exact .extend ih edge

private theorem reachesTrans {first middle last : Node}
    (firstLeg : reaches dependency first middle) (secondLeg : reaches dependency middle last) :
    reaches dependency first last := by
  rcases firstLeg with same | firstLeg
  · cases same
    exact secondLeg
  · rcases secondLeg with same | secondLeg
    · cases same
      exact Or.inr firstLeg
    · exact Or.inr (appendPath dependency firstLeg secondLeg)

private theorem classifyPath {first last : Node}
    (travel : Path (addedUse dependency conversion conclusion) first last) :
    Path dependency first last ∨
      reaches dependency first conversion ∧ reaches dependency conclusion last := by
  induction travel with
  | edge step =>
    rcases step with old | ⟨fromConversion, toConclusion⟩
    · exact Or.inl (.edge old)
    · exact Or.inr ⟨Or.inl fromConversion, Or.inl toConclusion.symm⟩
  | extend _ step ih =>
    rcases step with old | ⟨fromConversion, toConclusion⟩
    · rcases ih with oldPath | ⟨approach, departure⟩
      · exact Or.inl (.extend oldPath old)
      · exact Or.inr ⟨approach, reachesTrans dependency departure (Or.inr (.edge old))⟩
    · rcases ih with oldPath | ⟨approach, _⟩
      · cases fromConversion
        exact Or.inr ⟨Or.inr oldPath, Or.inl toConclusion.symm⟩
      · exact Or.inr ⟨approach, Or.inl toConclusion.symm⟩

/-- Any additional cycle uses the added edge and contains a return path through
    the old dependencies, even if the use is traversed several times. -/
theorem q6_new_cycle_requires_old_return {node : Node}
    (loop : Path (addedUse dependency conversion conclusion) node node)
    (oldNoLoop : ¬ Path dependency node node) :
    conclusion = conversion ∨ Path dependency conclusion conversion := by
  rcases classifyPath dependency conversion conclusion loop with old | ⟨approach, departure⟩
  · exact (oldNoLoop old).elim
  · exact reachesTrans dependency departure approach

theorem q6_added_use_preserves_acyclicity_iff
    (oldAcyclic : ∀ node, ¬ Path dependency node node) :
    (∀ node, ¬ Path (addedUse dependency conversion conclusion) node node) ↔
      (conversion ≠ conclusion ∧ ¬ Path dependency conclusion conversion) := by
  constructor
  · intro newAcyclic
    have added : addedUse dependency conversion conclusion conversion conclusion :=
      Or.inr ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · intro same
      exact newAcyclic conversion (.edge (same ▸ added))
    · intro back
      have liftPath {first last : Node} (path : Path dependency first last) :
          Path (addedUse dependency conversion conclusion) first last := by
        induction path with
        | edge edge => exact .edge (.inl edge)
        | extend _ edge ih => exact .extend ih (.inl edge)
      exact newAcyclic conclusion (.extend (liftPath back) added)
  · rintro ⟨distinct, noReturn⟩ node loop
    exact (q6_new_cycle_requires_old_return dependency conversion conclusion loop
      (oldAcyclic node)).elim (fun same => distinct same.symm) noReturn

end Dependency

/-- A conversion certificate can be used in an argument with a different
    conclusion. A dependency through a third node can still produce a cycle. -/
theorem absence_of_direct_return_does_not_rule_out_cycle :
    let dependency := fun first last : Nat =>
      (first = 2 ∧ last = 1) ∨ (first = 1 ∧ last = 0)
    (∀ node, ¬ Path dependency node node) ∧
      ¬ dependency 2 0 ∧ Path (addedUse dependency 0 2) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro node loop
    have decreases {first last : Nat}
        (path : Path (fun a b : Nat => (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) first last) :
        last < first := by
      have down {a b : Nat} (edge : (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) : b < a := by
        exact edge.elim
          (fun ends => ends.1.symm ▸ ends.2.symm ▸ Nat.lt_succ_self 1)
          (fun ends => ends.1.symm ▸ ends.2.symm ▸ Nat.lt_succ_self 0)
      induction path with
      | edge edge => exact down edge
      | extend _ edge ih => exact Nat.lt_trans (down edge) ih
    exact Nat.lt_irrefl node (decreases loop)
  · intro edge
    exact edge.elim (fun ends => Nat.ne_of_lt (Nat.lt_succ_self 0) ends.2)
      (fun ends => Nat.ne_of_gt (Nat.lt_succ_self 1) ends.1)
  · exact .extend (.extend (.edge (.inr ⟨rfl, rfl⟩)) (.inl (.inl ⟨rfl, rfl⟩)))
      (.inl (.inr ⟨rfl, rfl⟩))

/-- A separately certified rule is added as a source with no incoming
    premises in the graph of applications. Existing cycles are preserved
    as existing cycles, and use of this source introduces none. -/
theorem certified_conversion_introduces_no_new_cycle {Node : Type}
    (dependency : Node → Node → Prop) (conclusion : Node) :
    let before : Option Node → Option Node → Prop := fun first last =>
      match first, last with
      | some a, some b => dependency a b
      | _, _ => False
    ∀ node, Path (addedUse before none (some conclusion)) node node → Path before node node := by
  intro before node loop
  rcases classifyPath before none (some conclusion) loop with old | ⟨approach, departure⟩
  · exact old
  · have reachesConversion := reachesTrans before departure approach
    rcases reachesConversion with impossible | back
    · exact nomatch impossible
    · have noIncoming (source : Option Node) : ¬ before source none := by
        cases source <;> exact id
      cases back with
      | edge impossible => exact (noIncoming (some conclusion) impossible).elim
      | extend path impossible =>
        rename_i middle
        exact (noIncoming middle impossible).elim

theorem failure_witness_at_given_member {Resource : Type}
    (domain predicate : Resource → Prop) {r : Resource}
    (member : domain r) (opposite : ¬ predicate r) :
    DecisiveFailure domain predicate :=
  ⟨r, member, opposite⟩

theorem failure_witness_material_is_exact {Resource : Type}
    (domain predicate : Resource → Prop) :
    DecisiveFailure domain predicate ↔ ∃ r, domain r ∧ ¬ predicate r := Iff.rfl

theorem defeating_added_hypothesis_does_not_remove_original
    {Result Hypothesis : Prop} (original : Result) (clash : Result → Hypothesis → False) :
    ¬ Hypothesis ∧ Result :=
  ⟨clash original, original⟩

-- Annex أي 119–125. The antecedent is designation of the same contradiction
-- as the target of the resolution, not numerical identity of all correlates
-- before and after the resolution.
theorem identified_resolution_retains_its_referent {Referent : Type}
    {source designated : Referent} (resolvesSource : designated = source)
    (deniesRetainedTarget : designated ≠ source) : False :=
  deniesRetainedTarget resolvesSource

theorem identity_of_target_does_not_fix_stage :
    ∃ initial resolved : Unit × Bool, initial.1 = resolved.1 ∧ initial.2 ≠ resolved.2 :=
  ⟨((), false), ((), true), rfl, fun impossible => nomatch impossible⟩

#print axioms q5_transform_without_foundational_judgment
#print axioms denying_conversion_conflicts_with_existing_certificate
#print axioms completion_of_proof_compatible_with_endless_sources
#print axioms q6_new_cycle_requires_old_return
#print axioms q6_added_use_preserves_acyclicity_iff
#print axioms absence_of_direct_return_does_not_rule_out_cycle
#print axioms certified_conversion_introduces_no_new_cycle
#print axioms failure_witness_at_given_member
#print axioms failure_witness_material_is_exact
#print axioms defeating_added_hypothesis_does_not_remove_original
#print axioms identified_resolution_retains_its_referent
#print axioms identity_of_target_does_not_fix_stage

end WaslFasl.PriorMinusOne.Completion

namespace WaslFasl.PreliminariesMinusOneAudit.Context

open ChapterOneFoundations

/-- A use can have a given content, subject, and respect through an
    interpretation that depends on its occasion. -/
theorem interpreted_use_has_coordinates {Occasion S C R : Type}
    (meaning : Occasion → Option (Judgment S C R)) {occasion : Occasion}
    {report : Judgment S C R} (applied : meaning occasion = some report) :
    ∃ subject content respect,
      ∃ actual : Judgment S C R, meaning occasion = some actual ∧
        actual.subject = subject ∧ actual.content = content ∧ actual.respect = respect :=
  ⟨report.subject, report.content, report.respect, report, applied, rfl, rfl, rfl⟩

/-- Identical verbal form or identical absence of voice under two conventions
    is compatible with opposition between the determinate readings. -/
theorem one_surface_form_can_have_two_polarities :
    ∃ (voice : Bool → Option Unit) (meaning : Bool → Judgment Unit Unit Unit),
      voice false = voice true ∧
      (meaning false).subject = (meaning true).subject ∧
      (meaning false).content = (meaning true).content ∧
      (meaning false).respect = (meaning true).respect ∧
      (meaning false).polarity ≠ (meaning true).polarity :=
  ⟨fun _ => none, fun occasion =>
    ⟨(), (), (), if occasion then .negation else .affirmation⟩,
    rfl, rfl, rfl, rfl, fun impossible => nomatch impossible⟩

theorem absent_interpretation_precludes_specific_objection {Occasion S C R : Type}
    (meaning : Occasion → Option (Judgment S C R)) {occasion : Occasion}
    (silence : meaning occasion = none) :
    ¬ ∃ report, meaning occasion = some report ∧ report.polarity = .negation := by
  rintro ⟨report, occurs, _⟩
  exact nomatch silence.symm.trans occurs

theorem report_change_does_not_supply_same_respect_opposition {S C R : Type}
    (first second : Judgment S C R)
    (changedRespect : first.respect ≠ second.respect) :
    ¬ (first.subject = second.subject ∧ first.content = second.content ∧
      first.respect = second.respect ∧ first.polarity ≠ second.polarity) :=
  fun opposition => changedRespect opposition.2.2.1

#print axioms interpreted_use_has_coordinates
#print axioms one_surface_form_can_have_two_polarities
#print axioms absent_interpretation_precludes_specific_objection
#print axioms report_change_does_not_supply_same_respect_opposition

end WaslFasl.PreliminariesMinusOneAudit.Context

namespace WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

inductive Proposition where
  | atom : Nat → Proposition
  | bottom : Proposition
  | both : Proposition → Proposition → Proposition
  | either : Proposition → Proposition → Proposition
  | implies : Proposition → Proposition → Proposition

abbrev Proposition.neg (a : Proposition) := Proposition.implies a .bottom

structure Model (World : Type) where
  accesses : World → World → Prop
  reflexive : ∀ w, accesses w w
  transitive : ∀ {first middle last}, accesses first middle → accesses middle last → accesses first last
  holdsAtom : World → Nat → Prop
  atomPersists : ∀ {first last n}, accesses first last → holdsAtom first n → holdsAtom last n

def forces {World : Type} (m : Model World) (w : World) : Proposition → Prop
  | .atom n => m.holdsAtom w n
  | .bottom => False
  | .both a b => forces m w a ∧ forces m w b
  | .either a b => forces m w a ∨ forces m w b
  | .implies a b => ∀ later, m.accesses w later → forces m later a → forces m later b

theorem persists {World : Type} (m : Model World) {first last : World}
    (access : m.accesses first last) (p : Proposition) : forces m first p → forces m last p := by
  induction p with
  | atom _ => exact m.atomPersists access
  | bottom => exact id
  | both _ _ ihA ihB => exact fun pair => ⟨ihA pair.1, ihB pair.2⟩
  | either _ _ ihA ihB => exact fun split => split.elim (fun a => .inl (ihA a)) (fun b => .inr (ihB b))
  | implies _ _ _ _ => exact fun rule later follow => rule later (m.transitive access follow)

/-- A shared new root, with the internal accessibility of the two models
    preserved by disjoint branches. -/
def fork {L R : Type} (left : Model L) (right : Model R) : Model (Option (Sum L R)) where
  accesses first last := match first, last with
    | none, _ => True
    | some (.inl a), some (.inl b) => left.accesses a b
    | some (.inr a), some (.inr b) => right.accesses a b
    | _, _ => False
  reflexive := by
    intro world
    cases world with
    | none => exact True.intro
    | some branch => cases branch with
      | inl a => exact left.reflexive a
      | inr a => exact right.reflexive a
  transitive := by
    intro first middle last fm ml
    cases first with
    | none => exact True.intro
    | some first =>
      cases middle with
      | none => cases first <;> exact fm.elim
      | some middle =>
        cases last with
        | none => cases middle <;> exact ml.elim
        | some last =>
          cases first <;> cases middle <;> cases last
          all_goals first | exact fm.elim | exact ml.elim | exact left.transitive fm ml |
            exact right.transitive fm ml
  holdsAtom world n := match world with
    | none => False
    | some (.inl a) => left.holdsAtom a n
    | some (.inr b) => right.holdsAtom b n
  atomPersists := by
    intro first last n reachable actual
    cases first with
    | none => exact actual.elim
    | some first =>
      cases last with
      | none => cases first <;> exact reachable.elim
      | some last =>
        cases first <;> cases last
        all_goals first | exact reachable.elim | exact left.atomPersists reachable actual |
          exact right.atomPersists reachable actual

/-- Forward accessibility and exact lifting of extensions preserve forcing. -/
private theorem forces_along {W X : Type} (source : Model W) (target : Model X)
    (map : W → X)
    (atoms : ∀ w n, target.holdsAtom (map w) n ↔ source.holdsAtom w n)
    (forward : ∀ x y, source.accesses x y → target.accesses (map x) (map y))
    (lift : ∀ x y, target.accesses (map x) y → ∃ z, source.accesses x z ∧ map z = y)
    (p : Proposition) (world : W) :
    forces target (map world) p ↔ forces source world p := by
  induction p generalizing world with
  | atom n => exact atoms world n
  | bottom => exact Iff.rfl
  | both _ _ ihA ihB =>
    exact ⟨fun pair => ⟨(ihA world).mp pair.1, (ihB world).mp pair.2⟩,
      fun pair => ⟨(ihA world).mpr pair.1, (ihB world).mpr pair.2⟩⟩
  | either _ _ ihA ihB =>
    exact ⟨fun split => split.elim (fun a => .inl ((ihA world).mp a)) (fun b => .inr ((ihB world).mp b)),
      fun split => split.elim (fun a => .inl ((ihA world).mpr a)) (fun b => .inr ((ihB world).mpr b))⟩
  | implies _ _ ihA ihB =>
    constructor
    · intro atTarget later access a
      exact (ihB later).mp (atTarget (map later) (forward world later access) ((ihA later).mpr a))
    · intro atSource later access a
      obtain ⟨lifted, followed, rfl⟩ := lift world later access
      exact (ihB lifted).mpr (atSource lifted followed ((ihA lifted).mp a))

theorem forces_at_left {L R : Type} (left : Model L) (right : Model R) (p : Proposition) (world : L) :
    forces (fork left right) (some (.inl world)) p ↔ forces left world p := by
  apply forces_along left (fork left right) (fun w => some (.inl w)) (fun _ _ => Iff.rfl)
    (fun _ _ h => h) _ p world
  intro _ later access
  cases later with
  | none => exact access.elim
  | some branch => cases branch with
    | inl later => exact ⟨later, access, rfl⟩
    | inr later => exact access.elim

theorem forces_at_right {L R : Type} (left : Model L) (right : Model R) (p : Proposition) (world : R) :
    forces (fork left right) (some (.inr world)) p ↔ forces right world p := by
  apply forces_along right (fork left right) (fun w => some (.inr w)) (fun _ _ => Iff.rfl)
    (fun _ _ h => h) _ p world
  intro _ later access
  cases later with
  | none => exact access.elim
  | some branch => cases branch with
    | inl later => exact access.elim
    | inr later => exact ⟨later, access, rfl⟩

/-- Restrict the branch models to extensions of the counterexample worlds
    before amalgamation. Every world of a restricted branch inherits ¬A. -/
def over {W : Type} (m : Model W) (root : W) : Model {w // m.accesses root w} where
  accesses first last := m.accesses first.val last.val
  reflexive w := m.reflexive w.val
  transitive fm ml := m.transitive fm ml
  holdsAtom world n := m.holdsAtom world.val n
  atomPersists access truth := m.atomPersists access truth

theorem forces_over {W : Type} (m : Model W) (root : W) (p : Proposition)
    (w : {w // m.accesses root w}) : forces (over m root) w p ↔ forces m w.val p := by
  exact (forces_along (over m root) m (fun x => x.val) (fun _ _ => Iff.rfl)
    (fun _ _ h => h)
    (fun first last access => ⟨⟨last, m.transitive first.property access⟩, access, rfl⟩)
    p w).symm

theorem harrop_countermodels_amalgamate {L R : Type} (left : Model L) (right : Model R)
    (l : L) (r : R) {a b c : Proposition}
    (leftNotA : forces left l a.neg) (rightNotA : forces right r a.neg)
    (leftFails : ¬ forces left l b) (rightFails : ¬ forces right r c) :
    ¬ forces (fork (over left l) (over right r)) none (.implies a.neg (.either b c)) := by
  let leftAbove := over left l
  let rightAbove := over right r
  let merged := fork leftAbove rightAbove
  let leftStart : {w // left.accesses l w} := ⟨l, left.reflexive l⟩
  let rightStart : {w // right.accesses r w} := ⟨r, right.reflexive r⟩
  have notAAtLeft (world : {w // left.accesses l w}) :
      forces merged (some (.inl world)) a → False :=
    fun actual => leftNotA world.val world.property
      ((forces_over left l a world).mp ((forces_at_left leftAbove rightAbove a world).mp actual))
  have negAtRoot : forces merged none a.neg := by
    intro world _ actual
    cases world with
    | none =>
      exact notAAtLeft leftStart
        (persists merged (first := none) (last := some (.inl leftStart)) True.intro a actual)
    | some branch => cases branch with
      | inl world => exact notAAtLeft world actual
      | inr world =>
        exact rightNotA world.val world.property
          ((forces_over right r a world).mp ((forces_at_right leftAbove rightAbove a world).mp actual))
  intro premiseAtRoot
  rcases premiseAtRoot none True.intro negAtRoot with found | found
  · exact leftFails ((forces_over left l b leftStart).mp
      ((forces_at_left leftAbove rightAbove b leftStart).mp
        (persists merged (first := none) (last := some (.inl leftStart)) True.intro b found)))
  · exact rightFails ((forces_over right r c rightStart).mp
      ((forces_at_right leftAbove rightAbove c rightStart).mp
        (persists merged (first := none) (last := some (.inr rightStart)) True.intro c found)))

#print axioms harrop_countermodels_amalgamate

end WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

namespace WaslFasl.PriorMinusOne.Completion

open T3

/-- The context and conclusion of the converted proof are fixed in its
    type. The final rule must close a branch under the negative hypothesis. -/
def IsReductio {Γ : List Formula} {result : Formula}
    (candidate : Derivation Γ result) : Prop :=
  ∃ retained : Derivation Γ result,
    ∃ branch : Derivation (.neg result :: Γ) .bottom, candidate = .t3 retained branch

theorem converted_proof_meets_t6 {Γ : List Formula} {result : Formula}
    (original : Derivation Γ result) : IsReductio (preservation_transform original) :=
  ⟨original, extended_contradiction original, rfl⟩

theorem denying_t6_after_construction_is_impossible {Γ : List Formula} {result : Formula}
    (original : Derivation Γ result) (denial : ¬ ∃ copy : Derivation Γ result, IsReductio copy) : False :=
  denial ⟨preservation_transform original, converted_proof_meets_t6 original⟩

theorem keeping_the_sequent_does_not_supply_t6 {Γ : List Formula} {result : Formula}
    (member : result ∈ Γ) : ¬ IsReductio (Derivation.premise member) := by
  rintro ⟨_, _, incompatible⟩
  exact nomatch incompatible

#print axioms converted_proof_meets_t6
#print axioms denying_t6_after_construction_is_impossible
#print axioms keeping_the_sequent_does_not_supply_t6

end WaslFasl.PriorMinusOne.Completion

namespace WaslFasl.PriorMinusOne.Completion

open PriorTwo (TransferPath)

/-- A ranking of the displayed dependencies orders every step along an
    actual chain of citations. It does not supply their semantic validity. -/
theorem displayed_rank_orders_every_dependency {Item : Type} (before : Item → Item → Prop)
    (rank : Item → Nat) (decreases : ∀ a b, before a b → rank a < rank b)
    {a b : Item} (path : TransferPath before a b) : rank a < rank b := by
  induction path with
  | edge edge => exact decreases _ _ edge
  | extend _ edge earlier => exact Nat.lt_trans earlier (decreases _ _ edge)

theorem displayed_rank_precludes_unending_descent {Item : Type} (rank : Item → Nat)
    (chain : Nat → Item) (descends : ∀ n, rank (chain (n + 1)) < rank (chain n)) : False := by
  have bounded (n : Nat) : rank (chain n) + n ≤ rank (chain 0) := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ next prior =>
      have bound := Nat.add_le_add_right (descends next) next
      exact Nat.le_trans (by simpa only [Nat.succ_add, Nat.add_succ] using bound) prior
  have tooLong := bounded (rank (chain 0) + 1)
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_left _ _) tooLong)

theorem withdrawing_the_added_premise_restores_the_context {Proposition : Type}
    (added : Proposition) (context : List Proposition) : (added :: context).tail = context :=
  rfl

/-- A paired report and its refutation in one respect are jointly asserted
    before the clause interpreting an actual refutation gives absurdity. -/
theorem application_of_refutation_requires_opposite_in_same_case
    {Case : Type} (holds : Case → Prop) {case : Case}
    (both : holds case ∧ ¬ holds case) : False :=
  both.2 both.1

#print axioms displayed_rank_orders_every_dependency
#print axioms displayed_rank_precludes_unending_descent
#print axioms withdrawing_the_added_premise_restores_the_context
#print axioms application_of_refutation_requires_opposite_in_same_case

end WaslFasl.PriorMinusOne.Completion

namespace WaslFasl.PreliminariesMinusOneAudit.BookStatements

open ChapterOneFoundations

def reverseReport {S C R : Type} (report : Judgment S C R) : Judgment S C R :=
  { report with polarity := match report.polarity with
      | .affirmation => .negation
      | .negation => .affirmation }

theorem reversal_preserves_coordinates {S C R : Type} (report : Judgment S C R) :
    (reverseReport report).subject = report.subject ∧
    (reverseReport report).content = report.content ∧
    (reverseReport report).respect = report.respect :=
  ⟨rfl, rfl, rfl⟩

theorem reversal_is_involutive {S C R : Type} (report : Judgment S C R) :
    reverseReport (reverseReport report) = report := by
  cases report with
  | mk subject content respect polarity => cases polarity <;> rfl

def SameCoordinates {S C R : Type} (first second : Judgment S C R) : Prop :=
  first.subject = second.subject ∧ first.content = second.content ∧ first.respect = second.respect

def Opposes {S C R : Type} (first second : Judgment S C R) : Prop :=
  SameCoordinates first second ∧ first.polarity ≠ second.polarity

theorem reversal_gives_opposition {S C R : Type} (report : Judgment S C R) :
    Opposes report (reverseReport report) := by
  refine ⟨⟨rfl, rfl, rfl⟩, ?_⟩
  cases report with
  | mk subject content respect polarity =>
    cases polarity <;> exact fun different => nomatch different

theorem coordinates_mismatch_precludes_opposition {S C R : Type}
    (first second : Judgment S C R) (doesNotMatch : ¬ SameCoordinates first second) :
    ¬ Opposes first second :=
  fun opposed => doesNotMatch opposed.1

theorem opposition_presupposes_matching_coordinates {S C R : Type}
    (first second : Judgment S C R) :
    Opposes first second → SameCoordinates first second := And.left

def Sustained {S C R : Type} (warrant : S → C → R → Prop) (report : Judgment S C R) : Prop :=
  match report.polarity with
  | .affirmation => warrant report.subject report.content report.respect
  | .negation => ¬ warrant report.subject report.content report.respect

/-- Acceptance of two opposed reports cannot be transported as a joint
    warrant at the shared coordinates when negation is refutation. -/
theorem opposed_warrants_do_not_survive_together {S C R : Type}
    (warrant : S → C → R → Prop) {first second : Judgment S C R}
    (opposed : Opposes first second) (left : Sustained warrant first)
    (right : Sustained warrant second) : False := by
  cases first with
  | mk firstSubject firstContent firstRespect firstSign =>
    cases second with
    | mk secondSubject secondContent secondRespect secondSign =>
      obtain ⟨⟨sameSubject, sameContent, sameRespect⟩, differentSign⟩ := opposed
      cases sameSubject
      cases sameContent
      cases sameRespect
      cases firstSign <;> cases secondSign
      · exact differentSign rfl
      · exact right left
      · exact left right
      · exact differentSign rfl

theorem accepted_premise_acts_in_its_reported_respect {S C R : Type}
    (warrant : S → C → R → Prop) (context : List (Judgment S C R))
    {report : Judgment S C R} (inContext : report ∈ context)
    (acceptsContext : ∀ p ∈ context, Sustained warrant p) :
    Sustained warrant report :=
  acceptsContext report inContext

theorem positivity_at_included_member_survives_refutation_attempt {Case : Type}
    (domain predicate : Case → Prop)
    (proof : ∀ case, domain case → predicate case) {case : Case} (member : domain case) :
    predicate case ∧ (¬ predicate case → False) :=
  ⟨proof case member, fun denied => denied (proof case member)⟩

end WaslFasl.PreliminariesMinusOneAudit.BookStatements

namespace WaslFasl.PreliminariesMinusOneAudit.Annex
open ChapterOneFoundations
open BookStatements

/-- A comparison names readings in both contexts. Consequently a reported
    change has two determinate readings, even when context supplies them. -/
def ChangesReading {Occasion S C R : Type} (read : Occasion → Option (Judgment S C R))
    (first second : Occasion) : Prop :=
  ∃ a b, read first = some a ∧ read second = some b ∧ ¬ SameCoordinates a b

theorem changed_reading_identifies_both_reports {O S C R : Type}
    (read : O → Option (Judgment S C R)) {first second : O}
    (change : ChangesReading read first second) :
    (∃ a, read first = some a) ∧ ∃ b, read second = some b := by
  obtain ⟨a, b, firstReading, secondReading, _⟩ := change
  exact ⟨⟨a, firstReading⟩, ⟨b, secondReading⟩⟩

theorem contextual_change_consistent_with_determination :
    ∃ read : Bool → Option (Judgment Unit Bool Unit), ChangesReading read false true :=
  ⟨fun occasion => some ⟨(), occasion, (), .affirmation⟩,
    ⟨(), false, (), .affirmation⟩, ⟨(), true, (), .affirmation⟩,
    rfl, rfl, fun same => nomatch same.2.1⟩

/-- Suspension can have a definite object without asserting or directly
    refuting its content. Its role is a separate piece of the interpretation. -/
inductive ResponseKind where
  | assent
  | refutation
  | abstention
  | suspension

structure Response (Target Matter Respect : Type) where
  target : Target
  matter : Matter
  respect : Respect
  kind : ResponseKind

def expresses {Occasion T M R : Type} (read : Occasion → Option (Response T M R))
    (occasion : Occasion) (target : T) (kind : ResponseKind) : Prop :=
  ∃ response, read occasion = some response ∧ response.target = target ∧ response.kind = kind

theorem expressed_response_supplies_coordinates {O T M R : Type}
    (read : O → Option (Response T M R)) {occasion : O} {target : T} {kind : ResponseKind}
    (actual : expresses read occasion target kind) :
    ∃ matter respect, read occasion = some ⟨target, matter, respect, kind⟩ := by
  obtain ⟨⟨what, matter, respect, how⟩, reading, sameTarget, sameKind⟩ := actual
  cases sameTarget
  cases sameKind
  exact ⟨matter, respect, reading⟩

theorem blank_response_supplies_no_targeted_role {O T M R : Type}
    (read : O → Option (Response T M R)) {occasion : O}
    (undetermined : read occasion = none) (target : T) (kind : ResponseKind) :
    ¬ expresses read occasion target kind := by
  rintro ⟨response, determined, _⟩
  exact nomatch undetermined.symm.trans determined

theorem one_silence_can_express_distinct_roles :
    ∃ (spoken : Bool → Prop) (read : Bool → Option (Response Unit Unit Unit)),
      (∀ occasion, ¬ spoken occasion) ∧
      expresses read false () .suspension ∧ expresses read true () .refutation :=
  ⟨fun _ => False,
    fun occasion => some ⟨(), (), (), if occasion then .refutation else .suspension⟩,
    fun _ => id, ⟨⟨(), (), (), .suspension⟩, rfl, rfl, rfl⟩,
    ⟨⟨(), (), (), .refutation⟩, rfl, rfl, rfl⟩⟩

/-- A universally eliminating account of differences contradicts even one
    relation witnessed on the same referent with different determinations. -/
theorem difference_in_respect_keeps_same_judgment_subject :
    ∃ first second : Judgment Unit Unit Bool,
      first.subject = second.subject ∧ first.respect ≠ second.respect ∧
        first.polarity ≠ second.polarity ∧ ¬ Opposes first second := by
  let first : Judgment Unit Unit Bool := ⟨(), (), false, .affirmation⟩
  let second : Judgment Unit Unit Bool := ⟨(), (), true, .negation⟩
  have changed : first.respect ≠ second.respect := fun noChange => nomatch noChange
  exact ⟨first, second, rfl, changed,
    (fun samePolarity => nomatch samePolarity),
    coordinates_mismatch_precludes_opposition first second (fun same => changed same.2.2)⟩

theorem same_retained_reference_does_not_decide_every_determination :
    ¬ ∀ before after : Unit × Bool, before.1 = after.1 → before.2 = after.2 := by
  intro fixesAll
  obtain ⟨before, after, saved, changed⟩ := PriorMinusOne.Completion.identity_of_target_does_not_fix_stage
  exact changed (fixesAll before after saved)

theorem same_subject_carries_both_states
    {Referent State : Type} (taking : Referent → State → Prop)
    {prior later : Referent} {first last : State}
    (belongs : taking prior first ∧ taking later last)
    (sameSubject : prior = later) :
    taking prior first ∧ taking prior last :=
  ⟨belongs.1, sameSubject.symm ▸ belongs.2⟩

theorem unity_of_motion_coordinates_requires_time_match {S C Place Time R : Type}
    {first second : Judgment S C (Place × Time × R)}
    (opposed : Opposes first second) :
    first.respect.2.1 = second.respect.2.1 :=
  congrArg (fun measurement => measurement.2.1) opposed.1.2.2

/-- Occurrence in two argument positions does not make their referents
    unequal. Replacing a referent with itself retains either occurrence. -/
theorem a_relation_can_hold_between_a_referent_and_itself :
    ∃ (linked : Unit → Unit → Prop) (left right : Unit), linked left right ∧ left = right :=
  ⟨Eq, (), (), rfl, rfl⟩

theorem separate_respects_can_sustain_opposite_signs :
    ∃ (affirmative negative : Judgment Unit Unit Bool) (warrant : Unit → Unit → Bool → Prop),
      affirmative.subject = negative.subject ∧ affirmative.respect ≠ negative.respect ∧
      Sustained warrant affirmative ∧ Sustained warrant negative ∧ ¬ Opposes affirmative negative := by
  let affirmative : Judgment Unit Unit Bool := ⟨(), (), true, .affirmation⟩
  let negative : Judgment Unit Unit Bool := ⟨(), (), false, .negation⟩
  have different : affirmative.respect ≠ negative.respect := fun same => nomatch same
  exact ⟨affirmative, negative, (fun _ _ respect => respect = true),
    rfl, different, rfl, (fun same => nomatch same),
    coordinates_mismatch_precludes_opposition affirmative negative
      (fun same => different same.2.2)⟩

end WaslFasl.PreliminariesMinusOneAudit.Annex

namespace WaslFasl.PreliminariesMinusOneAudit.BookStatements

open Derivability (Formula Forces Derivation)

def SemanticallyEntails (context : List Formula) (result : Formula) : Prop :=
  ∀ state, (∀ item ∈ context, Forces item state) → Forces result state

theorem syntactic_derivation_entails_in_the_model {context : List Formula} {result : Formula}
    (proof : Derivation context result) : SemanticallyEntails context result :=
  fun _ hypothesis => Derivability.derivation_preserves_forcing proof hypothesis

theorem implication_internalizes_a_discharged_premise
    (context : List Formula) (first last : Formula) :
    Derivation context (.implies first last) ↔ Derivation (first :: context) last :=
  ⟨fun implication => .impliesElim (.weaken implication) (.given List.mem_cons_self), .impliesIntro⟩

/-- Adding a criterion for inputs restricts applications of the universal
    conversion. The criterion is not needed by the conversion itself. -/
theorem a_later_criterion_preserves_earlier_conversion
    {Criterion : Prop} {context : List PriorMinusOne.T3.Formula}
    {result : PriorMinusOne.T3.Formula} :
    ∀ original : PriorMinusOne.T3.Derivation context result,
      Criterion →
      ∃ converted : PriorMinusOne.T3.Derivation context result,
        PriorMinusOne.Completion.IsReductio converted ∧
        PriorMinusOne.T3.erase_t3 converted = PriorMinusOne.T3.erase_t3 original :=
  fun original _ => ⟨PriorMinusOne.T3.preservation_transform original,
    PriorMinusOne.Completion.converted_proof_meets_t6 original,
    PriorMinusOne.T3.erasing_the_transform_recovers_original original⟩

#print axioms syntactic_derivation_entails_in_the_model
#print axioms implication_internalizes_a_discharged_premise
#print axioms reversal_preserves_coordinates
#print axioms reversal_gives_opposition
#print axioms opposed_warrants_do_not_survive_together
#print axioms a_later_criterion_preserves_earlier_conversion

end WaslFasl.PreliminariesMinusOneAudit.BookStatements

namespace WaslFasl.PreliminariesMinusOneAudit.BookStatements

/-- Both readings of a subject-matter hypothesis are compatible with the
    same proof certificate for a result whose premises omit that hypothesis. -/
theorem omitted_subject_matter_hypothesis_remains_open :
    ∃ (hypothesis : Bool → Prop) (result : Derivability.Formula),
      Derivability.Derivation [] result ∧ hypothesis true ∧ ¬ hypothesis false :=
  ⟨(· = true), .implies .bottom .bottom,
    .impliesIntro (.given List.mem_cons_self), rfl, fun no => nomatch no⟩

theorem omitted_subject_matter_is_not_its_refutation
    {H Claim : Prop} (certificate : Claim) :
    (H → Claim) ∧ (¬ H → Claim) :=
  ⟨fun _ => certificate, fun _ => certificate⟩

/-- Logical transport from a closed judgment uses the inference rule and
    the previously checked tree. Printing the sequent is not an extra premise. -/
theorem a_closed_proof_requires_no_contextual_fact
    {result : Derivability.Formula} (proof : Derivability.Derivation [] result) :
    ∀ state, Derivability.Forces result state := by
  intro state
  exact syntactic_derivation_entails_in_the_model proof state (fun _ member => nomatch member)

#print axioms omitted_subject_matter_hypothesis_remains_open
#print axioms omitted_subject_matter_is_not_its_refutation
#print axioms a_closed_proof_requires_no_contextual_fact

end WaslFasl.PreliminariesMinusOneAudit.BookStatements

namespace WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

inductive Deduces : List Proposition → Proposition → Prop where
  | given {Γ a} : a ∈ Γ → Deduces Γ a
  | absurd {Γ a} : Deduces Γ .bottom → Deduces Γ a
  | impliesIntro {Γ a b} : Deduces (a :: Γ) b → Deduces Γ (.implies a b)
  | impliesElim {Γ a b} : Deduces Γ (.implies a b) → Deduces Γ a → Deduces Γ b
  | bothIntro {Γ a b} : Deduces Γ a → Deduces Γ b → Deduces Γ (.both a b)
  | bothLeft {Γ a b} : Deduces Γ (.both a b) → Deduces Γ a
  | bothRight {Γ a b} : Deduces Γ (.both a b) → Deduces Γ b
  | eitherLeft {Γ a b} : Deduces Γ a → Deduces Γ (.either a b)
  | eitherRight {Γ a b} : Deduces Γ b → Deduces Γ (.either a b)
  | eitherElim {Γ a b c} : Deduces Γ (.either a b) → Deduces (a :: Γ) c →
      Deduces (b :: Γ) c → Deduces Γ c

private theorem below_head {A : Type _} {holds : A → Prop} {a : A} {Γ : List A}
    (head : holds a) (tail : ∀ p ∈ Γ, holds p) : ∀ p ∈ (a :: Γ), holds p := by
  intro p member
  cases member with
  | head => exact head
  | tail _ earlier => exact tail p earlier

theorem weakening {Γ Δ : List Proposition} {a : Proposition}
    (derivation : Deduces Γ a) (included : ∀ p ∈ Γ, p ∈ Δ) : Deduces Δ a := by
  induction derivation generalizing Δ with
  | given member => exact .given (included _ member)
  | absurd _ ih => exact .absurd (ih included)
  | impliesIntro _ ih =>
    exact .impliesIntro (ih (below_head (.head _) (fun p mem => .tail _ (included p mem))))
  | impliesElim _ _ major minor => exact .impliesElim (major included) (minor included)
  | bothIntro _ _ left right => exact .bothIntro (left included) (right included)
  | bothLeft _ ih => exact .bothLeft (ih included)
  | bothRight _ ih => exact .bothRight (ih included)
  | eitherLeft _ ih => exact .eitherLeft (ih included)
  | eitherRight _ ih => exact .eitherRight (ih included)
  | eitherElim _ _ _ divided left right =>
    exact .eitherElim (divided included)
      (left (below_head (.head _) (fun p mem => .tail _ (included p mem))))
      (right (below_head (.head _) (fun p mem => .tail _ (included p mem))))

theorem substitution_of_proofs {Γ Δ : List Proposition} {a : Proposition}
    (derivation : Deduces Γ a) (provided : ∀ p ∈ Γ, Deduces Δ p) : Deduces Δ a := by
  induction derivation generalizing Δ with
  | given member => exact provided _ member
  | absurd _ ih => exact .absurd (ih provided)
  | impliesIntro _ ih =>
    exact .impliesIntro (ih (below_head (.given (.head _))
      (fun p mem => weakening (provided p mem) (fun _ included => .tail _ included))))
  | impliesElim _ _ major minor => exact .impliesElim (major provided) (minor provided)
  | bothIntro _ _ left right => exact .bothIntro (left provided) (right provided)
  | bothLeft _ ih => exact .bothLeft (ih provided)
  | bothRight _ ih => exact .bothRight (ih provided)
  | eitherLeft _ ih => exact .eitherLeft (ih provided)
  | eitherRight _ ih => exact .eitherRight (ih provided)
  | eitherElim _ _ _ divided left right =>
    exact .eitherElim (divided provided)
      (left (below_head (.given (.head _))
        (fun p mem => weakening (provided p mem) (fun _ included => .tail _ included))))
      (right (below_head (.given (.head _))
        (fun p mem => weakening (provided p mem) (fun _ included => .tail _ included))))

theorem propositional_soundness {Γ : List Proposition} {a : Proposition}
    (proof : Deduces Γ a) {W : Type} (model : Model W) (world : W)
    (inputs : ∀ p ∈ Γ, forces model world p) : forces model world a := by
  induction proof generalizing world with
  | given member => exact inputs _ member
  | absurd _ ih => exact (ih world inputs).elim
  | impliesIntro _ ih =>
    intro later accessible first
    exact ih later (below_head first (fun p mem => persists model accessible p (inputs p mem)))
  | impliesElim _ _ major minor =>
    exact major world inputs world (model.reflexive world) (minor world inputs)
  | bothIntro _ _ left right => exact ⟨left world inputs, right world inputs⟩
  | bothLeft _ ih => exact (ih world inputs).1
  | bothRight _ ih => exact (ih world inputs).2
  | eitherLeft _ ih => exact .inl (ih world inputs)
  | eitherRight _ ih => exact .inr (ih world inputs)
  | eitherElim _ _ _ divided left right =>
    exact (divided world inputs).elim
      (fun first => left world (below_head first inputs))
      (fun second => right world (below_head second inputs))

private def extendsContext (Γ Δ : List Proposition) : Prop :=
  ∀ p ∈ Γ, Deduces Δ p

private theorem preserved_when_head_is_added {Γ Δ : List Proposition} (b : Proposition)
    (included : extendsContext Γ Δ) : extendsContext (b :: Γ) (b :: Δ) :=
  below_head (.given (.head _))
    (fun p mem => weakening (included p mem) (fun _ old => .tail _ old))

/-- A finite maximal extension relative to a forbidden conclusion. Each
    formula on the list is either derivable or would cause the conclusion
    to become derivable if it were added as a premise. -/
theorem extend_avoiding
    (split : ∀ p : Prop, p ∨ ¬ p) (support Γ : List Proposition) (avoid : Proposition)
    (failure : ¬ Deduces Γ avoid) :
    ∃ Δ, extendsContext Γ Δ ∧ ¬ Deduces Δ avoid ∧
      (∀ p ∈ support, Deduces Δ p ∨ Deduces (p :: Δ) avoid) := by
  induction support generalizing Γ with
  | nil =>
    exact ⟨Γ, fun _ h => .given h, failure, fun _ h => nomatch h⟩
  | cons a rest ih =>
    cases split (Deduces (a :: Γ) avoid) with
    | inl blocked =>
      obtain ⟨Δ, included, safe, maximal⟩ := ih Γ failure
      exact ⟨Δ, included, safe, below_head
        (.inr (substitution_of_proofs blocked (preserved_when_head_is_added a included))) maximal⟩
    | inr safeToAdd =>
      obtain ⟨Δ, included, safe, maximal⟩ := ih (a :: Γ) safeToAdd
      exact ⟨Δ, fun p mem => included p (.tail _ mem), safe,
        below_head (.inl (included a (.head _))) maximal⟩

structure CanonicalWorld (support : List Proposition) where
  context : List Proposition
  consistent : ¬ Deduces context .bottom
  prime : ∀ a b, a ∈ support → b ∈ support → Deduces context (.either a b) →
    Deduces context a ∨ Deduces context b

def canonicalModel (support : List Proposition) : Model (CanonicalWorld support) where
  accesses first last := extendsContext first.context last.context
  reflexive _ _ membership := .given membership
  transitive firstToMiddle middleToLast _ membership :=
    substitution_of_proofs (firstToMiddle _ membership) middleToLast
  holdsAtom world n := Deduces world.context (.atom n)
  atomPersists access forced := substitution_of_proofs forced access

theorem canonical_extension (split : ∀ p : Prop, p ∨ ¬ p)
    (support Γ : List Proposition) (avoid : Proposition) (failure : ¬ Deduces Γ avoid) :
    ∃ w : CanonicalWorld support, extendsContext Γ w.context ∧ ¬ Deduces w.context avoid := by
  obtain ⟨context, includes, safe, maximal⟩ := extend_avoiding split support Γ avoid failure
  have consistent : ¬ Deduces context .bottom := fun bottom => safe (.absurd bottom)
  have prime : ∀ a b, a ∈ support → b ∈ support →
      Deduces context (.either a b) → Deduces context a ∨ Deduces context b := by
    intro a b aMem bMem division
    cases maximal a aMem with
    | inl first => exact .inl first
    | inr firstBranch =>
      cases maximal b bMem with
      | inl second => exact .inr second
      | inr secondBranch => exact (safe (.eitherElim division firstBranch secondBranch)).elim
  exact ⟨⟨context, consistent, prime⟩, includes, safe⟩

def subformulas : Proposition → List Proposition
  | .atom n => [.atom n]
  | .bottom => [.bottom]
  | .both a b => .both a b :: subformulas a ++ subformulas b
  | .either a b => .either a b :: subformulas a ++ subformulas b
  | .implies a b => .implies a b :: subformulas a ++ subformulas b

theorem self_in_subformulas (a : Proposition) : a ∈ subformulas a := by
  cases a <;> exact .head _

theorem truth_lemma (split : ∀ p : Prop, p ∨ ¬ p) (support : List Proposition)
    (a : Proposition) (covered : ∀ item ∈ subformulas a, item ∈ support)
    (world : CanonicalWorld support) :
    forces (canonicalModel support) world a ↔ Deduces world.context a := by
  induction a generalizing world with
  | atom => exact Iff.rfl
  | bottom => exact ⟨False.elim, world.consistent⟩
  | both a b left right =>
    have ha := left (fun p mem => covered p (.tail _ (List.mem_append_left _ mem))) world
    have hb := right (fun p mem => covered p (.tail _ (List.mem_append_right _ mem))) world
    exact ⟨fun pair => .bothIntro (ha.mp pair.1) (hb.mp pair.2),
      fun proof => ⟨ha.mpr (.bothLeft proof), hb.mpr (.bothRight proof)⟩⟩
  | either a b left right =>
    have coversA := fun p mem => covered p (.tail _ (List.mem_append_left _ mem))
    have coversB := fun p mem => covered p (.tail _ (List.mem_append_right _ mem))
    have ha := left coversA world
    have hb := right coversB world
    exact ⟨fun disj => disj.elim (fun first => .eitherLeft (ha.mp first)) (fun second => .eitherRight (hb.mp second)),
      fun proof => (world.prime a b (coversA a (self_in_subformulas a))
        (coversB b (self_in_subformulas b)) proof).elim
          (fun first => .inl (ha.mpr first)) (fun second => .inr (hb.mpr second))⟩
  | implies a b left right =>
    have ha := left (fun p mem => covered p (.tail _ (List.mem_append_left _ mem)))
    have hb := right (fun p mem => covered p (.tail _ (List.mem_append_right _ mem)))
    constructor
    · intro forced
      cases split (Deduces world.context (.implies a b)) with
      | inl proof => exact proof
      | inr denied =>
        obtain ⟨extension, includes, refutes⟩ := canonical_extension split support
          (a :: world.context) b (fun proof => denied (.impliesIntro proof))
        have accessible : (canonicalModel support).accesses world extension :=
          fun p mem => includes p (.tail _ mem)
        have atExtension : Deduces extension.context a := includes a (.head _)
        exact (refutes ((hb extension).mp
          (forced extension accessible ((ha extension).mpr atExtension)))).elim
    · intro proof later access first
      exact (hb later).mpr (.impliesElim (substitution_of_proofs proof access) ((ha later).mp first))

private theorem flatMap_contains {A B : Type _} (f : A → List B)
    {items : List A} {a : A} {b : B} (inItems : a ∈ items) (inEntry : b ∈ f a) :
    b ∈ items.flatMap f := by
  induction inItems with
  | head => exact List.mem_append_left _ inEntry
  | tail a _ ih => exact List.mem_append_right (f a) ih

theorem countermodel_of_unprovable (split : ∀ p : Prop, p ∨ ¬ p)
    (Γ : List Proposition) (a : Proposition) (failure : ¬ Deduces Γ a) :
    ∃ (W : Type) (model : Model W) (world : W),
      (∀ p ∈ Γ, forces model world p) ∧ ¬ forces model world a := by
  let support := subformulas a ++ Γ.flatMap subformulas
  obtain ⟨world, includes, avoids⟩ := canonical_extension split support Γ a failure
  refine ⟨CanonicalWorld support, canonicalModel support, world, ?_, ?_⟩
  · intro p member
    apply (truth_lemma split support p ?_ world).mpr (includes p member)
    intro item sub
    exact List.mem_append_right _
      (flatMap_contains subformulas member sub)
  · intro forced
    exact avoids ((truth_lemma split support a
      (fun p mem => List.mem_append_left _ mem) world).mp forced)

theorem propositional_kripke_completeness (split : ∀ p : Prop, p ∨ ¬ p)
    {Γ : List Proposition} {a : Proposition}
    (valid : ∀ (W : Type) (model : Model W) (world : W),
      (∀ p ∈ Γ, forces model world p) → forces model world a) :
    Deduces Γ a := by
  cases split (Deduces Γ a) with
  | inl proof => exact proof
  | inr failure =>
    obtain ⟨_, model, world, inputs, fails⟩ := countermodel_of_unprovable split Γ a failure
    exact (fails (valid _ model world inputs)).elim

theorem harrop_rule_is_admissible (split : ∀ p : Prop, p ∨ ¬ p) {a b c : Proposition}
    (premise : Deduces [] (.implies a.neg (.either b c))) :
    Deduces [] (.either (.implies a.neg b) (.implies a.neg c)) := by
  cases split (Deduces [] (.implies a.neg b)) with
  | inl first => exact .eitherLeft first
  | inr firstNot =>
    cases split (Deduces [] (.implies a.neg c)) with
    | inl second => exact .eitherRight second
    | inr secondNot =>
      obtain ⟨_, left, l, leftHolds, leftFails⟩ := countermodel_of_unprovable split
        [a.neg] b (fun proof => firstNot (.impliesIntro proof))
      obtain ⟨_, right, r, rightHolds, rightFails⟩ := countermodel_of_unprovable split
        [a.neg] c (fun proof => secondNot (.impliesIntro proof))
      have fails := harrop_countermodels_amalgamate left right l r
        (leftHolds a.neg (.head _)) (rightHolds a.neg (.head _)) leftFails rightFails
      exact (fails (propositional_soundness premise _ none (fun _ member => nomatch member))).elim

#print axioms extend_avoiding
#print axioms truth_lemma
#print axioms propositional_kripke_completeness
#print axioms harrop_rule_is_admissible

end WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

namespace WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.NegativeTranslation

universe symbolUniverse predicateUniverse variableUniverse

private def assign {V : Type variableUniverse} {A : Type _} (head : A) (tail : V → A) :
    Option V → A
  | none => head
  | some index => tail index

inductive Term (Functions : Nat → Type symbolUniverse) (n : Type variableUniverse) where
  | variable : n → Term Functions n
  | call {arity : Nat} : Functions arity → (Fin arity → Term Functions n) → Term Functions n

def Term.substitute {Functions : Nat → Type symbolUniverse} {n m : Type variableUniverse}
    (mapping : n → Term Functions m) : Term Functions n → Term Functions m
  | .variable index => mapping index
  | .call name args => .call name (fun index => (args index).substitute mapping)

inductive Formula (Functions : Nat → Type symbolUniverse) (Predicates : Nat → Type predicateUniverse) : Type variableUniverse → Type (max symbolUniverse predicateUniverse (variableUniverse+1)) where
  | atom {n : Type variableUniverse} {arity : Nat} :
      Predicates arity → (Fin arity → Term Functions n) → Formula Functions Predicates n
  | identity {n : Type variableUniverse} : Term Functions n → Term Functions n → Formula Functions Predicates n
  | bottom {n : Type variableUniverse} : Formula Functions Predicates n
  | implies {n : Type variableUniverse} : Formula Functions Predicates n → Formula Functions Predicates n →
      Formula Functions Predicates n
  | both {n : Type variableUniverse} : Formula Functions Predicates n → Formula Functions Predicates n →
      Formula Functions Predicates n
  | either {n : Type variableUniverse} : Formula Functions Predicates n → Formula Functions Predicates n →
      Formula Functions Predicates n
  | all {n : Type variableUniverse} : Formula Functions Predicates (Option n) → Formula Functions Predicates n
  | exists_ {n : Type variableUniverse} : Formula Functions Predicates (Option n) → Formula Functions Predicates n

variable {F : Nat → Type symbolUniverse} {P : Nat → Type predicateUniverse}

abbrev Formula.neg {n : Type variableUniverse} (a : Formula F P n) := Formula.implies a .bottom

def Formula.substitute {n m : Type variableUniverse} (mapping : n → Term F m) :
    Formula F P n → Formula F P m
  | .atom name args => .atom name (fun index => (args index).substitute mapping)
  | .identity a b => .identity (a.substitute mapping) (b.substitute mapping)
  | .bottom => .bottom
  | .implies a b => .implies (a.substitute mapping) (b.substitute mapping)
  | .both a b => .both (a.substitute mapping) (b.substitute mapping)
  | .either a b => .either (a.substitute mapping) (b.substitute mapping)
  | .all body => .all (body.substitute (assign (.variable none)
        (fun i => (mapping i).substitute (fun j => .variable (some j)))))
  | .exists_ body => .exists_ (body.substitute (assign (.variable none)
        (fun i => (mapping i).substitute (fun j => .variable (some j)))))

abbrev Formula.lift {n : Type variableUniverse} (a : Formula F P n) := a.substitute (fun i => .variable (some i))

abbrev Formula.instantiate {n : Type variableUniverse} (body : Formula F P (Option n)) (term : Term F n) :=
  body.substitute (assign term .variable)

abbrev liftContext {n : Type variableUniverse} (Γ : List (Formula F P n)) := Γ.map Formula.lift

/-- Natural deduction with the eigenvariable conditions enforced by the
    indices: an introduced variable is absent from the lifted context. -/
inductive Derives (classical : Bool) : {n : Type variableUniverse} → List (Formula F P n) → Formula F P n → Prop where
  | given {n Γ} {a : Formula F P n} : a ∈ Γ → Derives classical Γ a
  | structural {n Γ Δ} {a : Formula F P n} :
      (∀ q ∈ Γ, q ∈ Δ) → Derives classical Γ a → Derives classical Δ a
  | impliesIntro {n Γ} {a b : Formula F P n} :
      Derives classical (a :: Γ) b → Derives classical Γ (.implies a b)
  | impliesElim {n Γ} {a b : Formula F P n} :
      Derives classical Γ (.implies a b) → Derives classical Γ a → Derives classical Γ b
  | absurd {n Γ} {a : Formula F P n} : Derives classical Γ (.bottom : Formula F P n) → Derives classical Γ a
  | bothIntro {n Γ} {a b : Formula F P n} :
      Derives classical Γ a → Derives classical Γ b → Derives classical Γ (.both a b)
  | bothLeft {n Γ} {a b : Formula F P n} : Derives classical Γ (.both a b) → Derives classical Γ a
  | bothRight {n Γ} {a b : Formula F P n} : Derives classical Γ (.both a b) → Derives classical Γ b
  | eitherLeft {n Γ} {a b : Formula F P n} : Derives classical Γ a → Derives classical Γ (.either a b)
  | eitherRight {n Γ} {a b : Formula F P n} : Derives classical Γ b → Derives classical Γ (.either a b)
  | eitherElim {n Γ} {a b c : Formula F P n} :
      Derives classical Γ (.either a b) → Derives classical (a :: Γ) c →
      Derives classical (b :: Γ) c → Derives classical Γ c
  | allIntro {n Γ} {body : Formula F P (Option n)} :
      Derives classical (liftContext Γ) body → Derives classical (n := n) Γ (.all body)
  | allElim {n Γ} {body : Formula F P (Option n)} (term : Term F n) :
      Derives classical Γ (.all body) → Derives classical Γ (body.instantiate term)
  | existsIntro {n Γ} {body : Formula F P (Option n)} (term : Term F n) :
      Derives classical Γ (body.instantiate term) → Derives classical Γ (.exists_ body)
  | existsElim {n Γ} {body : Formula F P (Option n)} {a : Formula F P n} :
      Derives classical Γ (.exists_ body) → Derives classical (body :: liftContext Γ) a.lift →
      Derives classical Γ a
  | parameterExtension {n Γ} {a : Formula F P n} :
      Derives classical Γ a → Derives classical (liftContext Γ) a.lift
  | allElimAtFresh {n Γ} {body : Formula F P (Option n)} :
      Derives classical Γ (Formula.all body).lift → Derives classical Γ body
  | identityIntro {n Γ} (term : Term F n) : Derives classical Γ ((Formula.identity term term : Formula F P n))
  | identityElim {n Γ} {left right : Term F n} {body : Formula F P (Option n)} :
      Derives classical Γ (.identity left right) → Derives classical Γ (body.instantiate left) →
      Derives classical Γ (body.instantiate right)
  | doubleNegation {n Γ} {a : Formula F P n} : classical = true →
      Derives classical Γ a.neg.neg → Derives classical Γ a

def translate {n : Type variableUniverse} : Formula F P n → Formula F P n
  | .atom predicate arguments => (Formula.atom predicate arguments).neg.neg
  | .identity a b => (Formula.identity a b).neg.neg
  | .bottom => .bottom
  | .implies a b => .implies (translate a) (translate b)
  | .both a b => .both (translate a) (translate b)
  | .either a b => (Formula.either (translate a) (translate b)).neg.neg
  | .all body => .all (translate body)
  | .exists_ body => (Formula.exists_ (translate body)).neg.neg

private theorem congrTwo {A B C : Type _} (f : A → B → C)
    {a a' : A} {b b' : B} (first : a = a') (second : b = b') : f a b = f a' b' :=
  first ▸ second ▸ rfl

theorem translation_commutes_with_substitution {n : Type variableUniverse} (a : Formula F P n)
    {m : Type variableUniverse} (mapping : n → Term F m) :
    translate (a.substitute mapping) = (translate a).substitute mapping := by
  induction a generalizing m with
  | atom => rfl
  | identity => rfl
  | bottom => rfl
  | implies _ _ ha hb => exact congrTwo Formula.implies (ha mapping) (hb mapping)
  | both _ _ ha hb => exact congrTwo Formula.both (ha mapping) (hb mapping)
  | either _ _ ha hb =>
    exact congrArg (fun (p : Formula F P _) => p.neg.neg) (congrTwo Formula.either (ha mapping) (hb mapping))
  | all _ h => exact congrArg Formula.all (h _)
  | exists_ _ h => exact congrArg (fun p => (Formula.exists_ p).neg.neg) (h _)

private theorem map_membership {A B : Type _} (f : A → B) {a : A} {xs : List A}
    (h : a ∈ xs) : f a ∈ xs.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem translated_context_lifts {n : Type variableUniverse} (Γ : List (Formula F P n)) :
    (liftContext Γ).map translate = liftContext (Γ.map translate) := by
  induction Γ with
  | nil => rfl
  | cons a rest ih =>
    exact congrTwo List.cons (translation_commutes_with_substitution a _) ih

private abbrev Proof {n : Type variableUniverse} (Γ : List (Formula F P n)) (a : Formula F P n) :=
  Derives false Γ a

private theorem weaken {n Γ} {a b : Formula F P n} (proof : Proof Γ a) : Proof (b :: Γ) a :=
  .structural (fun _ member => .tail _ member) proof

private theorem weaken_below_head {n Γ} {a b c : Formula F P n} (proof : Proof (b :: Γ) a) :
    Proof (b :: c :: Γ) a :=
  .structural (fun _ member => by
    cases member with
    | head => exact .head _
    | tail _ tail => exact .tail _ (.tail _ tail)) proof

private theorem assume {n Γ} (a : Formula F P n) : Proof (a :: Γ) a := .given List.mem_cons_self

private theorem introduce_double {n Γ} {a : Formula F P n} (proof : Proof Γ a) : Proof Γ a.neg.neg :=
  .impliesIntro (.impliesElim (assume a.neg) (weaken proof))

private theorem apply_under_double {n Γ} {a b : Formula F P n}
    (double : Proof Γ a.neg.neg) (continuation : Proof (a :: Γ) b) : Proof Γ b.neg.neg := by
  apply Derives.impliesIntro
  apply Derives.impliesElim (weaken double)
  apply Derives.impliesIntro
  exact .impliesElim (.given (.tail _ (.head _))) (weaken_below_head continuation)

private theorem stable_double {n Γ} {a : Formula F P n} :
    Proof Γ a.neg.neg.neg.neg → Proof Γ a.neg.neg := by
  intro proof
  apply Derives.impliesIntro
  exact .impliesElim (weaken proof)
    (.impliesIntro (.impliesElim (assume a.neg.neg) (.given (.tail _ (.head _)))))

private theorem stable_bottom {n : Type variableUniverse} {Γ : List (Formula F P n)} :
    Proof Γ ((Formula.bottom : Formula F P n).neg.neg) → Proof Γ (.bottom : Formula F P n) :=
  fun proof => .impliesElim proof (.impliesIntro (assume _))

private theorem stable_conjunction {n Γ} {a b : Formula F P n}
    (left : Proof Γ a.neg.neg → Proof Γ a) (right : Proof Γ b.neg.neg → Proof Γ b)
    (double : Proof Γ (Formula.both a b).neg.neg) : Proof Γ (.both a b) :=
  .bothIntro (left (apply_under_double double (.bothLeft (assume _))))
    (right (apply_under_double double (.bothRight (assume _))))

private theorem stable_implication {n Γ} {a b : Formula F P n}
    (stable : Proof (a :: Γ) b.neg.neg → Proof (a :: Γ) b)
    (double : Proof Γ (Formula.implies a b).neg.neg) : Proof Γ (.implies a b) :=
  .impliesIntro (stable (apply_under_double (weaken double)
    (.impliesElim (assume _) (.given (.tail _ (.head _))))))

private theorem stable_universal {n Γ} {body : Formula F P (Option n)}
    (stable : Proof (liftContext Γ) body.neg.neg → Proof (liftContext Γ) body)
    (double : Proof Γ (Formula.all body).neg.neg) :
    Proof Γ (.all body) :=
  .allIntro (stable (apply_under_double (.parameterExtension double)
    (.allElimAtFresh (assume _))))

theorem translated_formulas_are_stable {n : Type variableUniverse} (a : Formula F P n)
    (Γ : List (Formula F P n)) :
    Proof Γ (translate a).neg.neg → Proof Γ (translate a) := by
  induction a with
  | atom => exact stable_double
  | identity => exact stable_double
  | bottom => exact stable_bottom
  | implies _ _ _ stableConsequent => exact stable_implication (stableConsequent _)
  | both _ _ stableLeft stableRight =>
    exact stable_conjunction (stableLeft _) (stableRight _)
  | either => exact stable_double
  | all _ stableBody => exact stable_universal (stableBody _)
  | exists_ => exact stable_double

private theorem mapped_membership_elim {A B : Type _} (f : A → B) {q : B} {xs : List A}
    (h : q ∈ xs.map f) : ∃ a, a ∈ xs ∧ f a = q := by
  induction xs with
  | nil => exact nomatch h
  | cons a xs ih =>
    cases h with
    | head => exact ⟨a, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨entry, mem, same⟩ := ih h
      exact ⟨entry, .tail _ mem, same⟩

theorem classical_derivation_translates {n Γ} {a : Formula F P n}
    (derivation : Derives true Γ a) : Proof (Γ.map translate) (translate a) := by
  induction derivation with
  | given mem => exact .given (map_membership translate mem)
  | structural includes _ ih =>
    apply Derives.structural _ ih
    intro q mem
    obtain ⟨entry, original, rfl⟩ := mapped_membership_elim translate mem
    exact map_membership translate (includes entry original)
  | impliesIntro _ ih => exact .impliesIntro ih
  | impliesElim _ _ first second => exact .impliesElim first second
  | absurd _ ih => exact .absurd ih
  | bothIntro _ _ left right => exact .bothIntro left right
  | bothLeft _ ih => exact .bothLeft ih
  | bothRight _ ih => exact .bothRight ih
  | eitherLeft _ ih => exact introduce_double (.eitherLeft ih)
  | eitherRight _ ih => exact introduce_double (.eitherRight ih)
  | eitherElim _ _ _ ih left right =>
    exact translated_formulas_are_stable _ _ (apply_under_double ih
      (.eitherElim (assume _) (weaken_below_head left) (weaken_below_head right)))
  | allIntro _ ih =>
    exact .allIntro (translated_context_lifts _ ▸ ih)
  | allElim term _ ih =>
    exact (translation_commutes_with_substitution _ _).symm ▸ Derives.allElim term ih
  | @existsIntro _ _ body term _ ih =>
    have instanceProof : Proof _ ((translate body).instantiate term) :=
      (translation_commutes_with_substitution body (assign term Term.variable)) ▸ ih
    exact introduce_double (.existsIntro term instanceProof)
  | @existsElim _ context body result _ _ ih branch =>
    have convContext := congrArg (List.cons (translate body)) (translated_context_lifts context)
    have convResult := translation_commutes_with_substitution result (fun i => .variable (some i))
    have branch' : Proof (translate body :: liftContext (context.map translate)) (translate result).lift :=
      Eq.mp (congrTwo (fun Γ conclusion => Proof Γ conclusion) convContext convResult) branch
    exact translated_formulas_are_stable _ _ (apply_under_double ih
      (.existsElim (assume _) (weaken_below_head branch')))
  | parameterExtension _ ih =>
    exact (translated_context_lifts _).symm ▸ (translation_commutes_with_substitution _ _).symm ▸
      Derives.parameterExtension ih
  | @allElimAtFresh _ _ body _ ih =>
    have lifted : Proof _ (Formula.all (translate body)).lift :=
      (translation_commutes_with_substitution (Formula.all body) (fun i => .variable (some i))) ▸ ih
    exact .allElimAtFresh lifted
  | identityIntro term => exact introduce_double (.identityIntro term)
  | @identityElim _ context left right body _ _ eqProof leftProof =>
    have substitutedLeft : Proof _ ((translate body).instantiate left) :=
      translation_commutes_with_substitution body (assign left .variable) ▸ leftProof
    have translatedRight := translated_formulas_are_stable (body.instantiate right) (context.map translate)
    have raw := apply_under_double eqProof
      (Derives.identityElim (body := translate body) (assume _) (weaken substitutedLeft))
    exact translatedRight
      (Eq.mp (congrArg (fun p => Proof _ p.neg.neg)
        (translation_commutes_with_substitution body (assign right .variable)).symm) raw)
  | doubleNegation _ _ ih => exact translated_formulas_are_stable _ _ ih

theorem predicate_translation_preserves_absurdity {n : Type variableUniverse}
    (proof : Derives true [] (.bottom : Formula F P n)) :
    Derives false [] (.bottom : Formula F P n) :=
  classical_derivation_translates proof

theorem admit_classical_rule {n Γ} {a : Formula F P n}
    (proof : Derives false Γ a) : Derives true Γ a := by
  induction proof with
  | given mem => exact .given mem
  | structural included _ ih => exact .structural included ih
  | impliesIntro _ ih => exact .impliesIntro ih
  | impliesElim _ _ major minor => exact .impliesElim major minor
  | absurd _ ih => exact .absurd ih
  | bothIntro _ _ first second => exact .bothIntro first second
  | bothLeft _ ih => exact .bothLeft ih
  | bothRight _ ih => exact .bothRight ih
  | eitherLeft _ ih => exact .eitherLeft ih
  | eitherRight _ ih => exact .eitherRight ih
  | eitherElim _ _ _ split first second => exact .eitherElim split first second
  | allIntro _ ih => exact .allIntro ih
  | allElim term _ ih => exact .allElim term ih
  | existsIntro term _ ih => exact .existsIntro term ih
  | existsElim _ _ existence instanceCase => exact .existsElim existence instanceCase
  | parameterExtension _ ih => exact .parameterExtension ih
  | allElimAtFresh _ ih => exact .allElimAtFresh ih
  | identityIntro term => exact .identityIntro term
  | identityElim _ _ identical fromLeft => exact .identityElim identical fromLeft
  | doubleNegation impossible _ _ => exact nomatch impossible

theorem predicate_calculi_have_equivalent_consistency {n : Type variableUniverse} :
    (¬ Derives true [] (.bottom : Formula F P n)) ↔
      ¬ Derives false [] (.bottom : Formula F P n) :=
  ⟨fun classicalConsistent intuitionistic => classicalConsistent (admit_classical_rule intuitionistic),
    fun intuitionisticConsistent classical =>
      intuitionisticConsistent (predicate_translation_preserves_absurdity classical)⟩

#print axioms translation_commutes_with_substitution
#print axioms translated_formulas_are_stable
#print axioms classical_derivation_translates
#print axioms predicate_translation_preserves_absurdity
#print axioms predicate_calculi_have_equivalent_consistency

end WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.NegativeTranslation

namespace WaslFasl.PriorMinusTwo

open PreliminariesMinusOneAudit.DefenceRoutes.Harrop

/-- The logical form of noncontradiction follows from conjunction
    projections and application of the negative hypothesis. -/
theorem noncontradiction_before_any_subject_matter (a : Proposition) :
    Deduces [] (Proposition.both a a.neg).neg :=
  .impliesIntro (.impliesElim (.bothRight (.given List.mem_cons_self))
    (.bothLeft (.given List.mem_cons_self)))

/-- A presentation justifying the result carries the evidence to which
    its purported decisive refutation would have to apply. -/
theorem a_ground_survives_no_decisive_refutation {Judgment : Type u}
    (warrant : Judgment → Prop) {judgment : Judgment} {Presentation : Type v}
    (delivers : Presentation → warrant judgment) (presented : Presentation) :
    ¬ (warrant judgment → False) :=
  fun refute => Core.apply_decisive_rejection (delivers presented) refute

/-- Evidence from whichever foundation a presentation uses is subject to
    the same constraint. The deduction uses neither existence, uniqueness
    nor the well-foundedness of any system of foundations. -/
theorem prior_to_each_foundation {Foundation Presentation Judgment : Type _}
    (warrant : Judgment → Prop) (delivers : Foundation → Presentation → Judgment → Prop)
    (sound : ∀ origin presentation claim, delivers origin presentation claim → warrant claim) :
    ∀ origin presentation claim,
      ¬ (delivers origin presentation claim ∧ (warrant claim → False)) := by
  rintro origin presentation claim ⟨established, refute⟩
  exact Core.apply_decisive_rejection (sound origin presentation claim established) refute

open PreliminariesMinusOneAudit.SplitSemantics in
theorem joint_designation_remains_possible_in_lp :
    ¬ ∀ a : TruthStatus, Designated a → ¬ Designated (negate a) :=
  fun universal => universal ⟨true, true⟩ rfl rfl

/-- Noncontradiction's proof does not validate the positive converse from
    refuting the opposite. The latter fails already at a singleton. -/
theorem the_prior_law_does_not_validate_q2_in_every_intuitionistic_state :
    (∀ p : PreliminariesMinusOneAudit.Derivability.Formula,
      PreliminariesMinusOneAudit.Derivability.Derivation []
        (PreliminariesMinusOneAudit.Derivability.Formula.both p p.negation).negation) ∧
      ¬ PreliminariesMinusOneAudit.Derivability.Derivation []
        (.implies PreliminariesMinusOneAudit.Derivability.noDecisiveFailure
          PreliminariesMinusOneAudit.Derivability.necessary) :=
  ⟨PreliminariesMinusOneAudit.Derivability.noncontradiction_in_context [],
    PreliminariesMinusOneAudit.Derivability.q2_instance_is_not_derivable⟩

#print axioms noncontradiction_before_any_subject_matter
#print axioms a_ground_survives_no_decisive_refutation
#print axioms prior_to_each_foundation
#print axioms joint_designation_remains_possible_in_lp
#print axioms the_prior_law_does_not_validate_q2_in_every_intuitionistic_state

end WaslFasl.PriorMinusTwo

namespace WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

def threeBranchModel : Model ForkWorld where
  accesses first last := first = .root ∨ first = last
  reflexive _ := .inr rfl
  transitive first middle := first.elim Or.inl (fun same =>
    middle.elim (fun root => .inl (same.trans root)) (fun last => .inr (same.trans last)))
  holdsAtom world index := match world with
    | .root => False
    | .a => index = 0
    | .b => index = 1
    | .c => index = 2
  atomPersists := by
    intro first last index reachable actual
    rcases reachable with root | same
    · cases root
      exact actual.elim
    · cases same
      exact actual

theorem harrop_internal_implication_is_not_derivable :
    let a := Proposition.atom 0
    let b := Proposition.atom 1
    let c := Proposition.atom 2
    ¬ Deduces [] (.implies (.implies a.neg (.either b c))
      (.either (.implies a.neg b) (.implies a.neg c))) := by
  intro a b c proof
  have atLeaf {w : ForkWorld} (notRoot : w ≠ .root)
      (untrue : ¬ forces threeBranchModel w a) :
      forces threeBranchModel w a.neg := by
    intro later access atomHolds
    rcases access with root | same
    · exact notRoot root
    · exact untrue (same.symm ▸ atomHolds)
  have premise : forces threeBranchModel .root (.implies a.neg (.either b c)) := by
    intro later _ negA
    cases later with
    | root => exact (negA .a (.inl rfl) rfl).elim
    | a => exact (negA .a (.inr rfl) rfl).elim
    | b => exact .inl rfl
    | c => exact .inr rfl
  have outcome := propositional_soundness proof threeBranchModel .root
    (fun _ empty => nomatch empty) .root (.inr rfl) premise
  cases outcome with
  | inl first =>
    have refuted := first .c (.inl rfl)
      (atLeaf (fun impossible => nomatch impossible) (fun bad => nomatch bad))
    exact Nat.ne_of_lt (Nat.lt_succ_self 1) refuted
  | inr second =>
    have refuted := second .b (.inl rfl)
      (atLeaf (fun impossible => nomatch impossible) (fun bad => nomatch bad))
    exact Nat.ne_of_gt (Nat.lt_succ_self 1) refuted

#print axioms harrop_internal_implication_is_not_derivable

end WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

namespace WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

def evaluates (val : Nat → Bool) : Proposition → Bool
  | .atom index => val index
  | .bottom => false
  | .implies a b => !(evaluates val a) || evaluates val b
  | .both a b => evaluates val a && evaluates val b
  | .either a b => evaluates val a || evaluates val b

def substituteAtoms (newAtom : Nat → Proposition) : Proposition → Proposition
  | .atom index => newAtom index
  | .bottom => .bottom
  | .implies a b => .implies (substituteAtoms newAtom a) (substituteAtoms newAtom b)
  | .both a b => .both (substituteAtoms newAtom a) (substituteAtoms newAtom b)
  | .either a b => .either (substituteAtoms newAtom a) (substituteAtoms newAtom b)

abbrev substituteConstants (val : Nat → Bool) :=
  substituteAtoms (fun index => if val index then .implies .bottom .bottom else .bottom)

private theorem and_bool {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

private theorem or_bool {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> decide

private theorem implication_bool {a b : Bool} : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem constant_substitution_has_same_value {World : Type} (model : Model World)
    (world : World) (val : Nat → Bool) (formula : Proposition) :
    forces model world (substituteConstants val formula) ↔ evaluates val formula = true := by
  induction formula generalizing world with
  | atom index =>
    change forces model world (if val index then .implies .bottom .bottom else .bottom) ↔
      val index = true
    cases verdict : val index with
    | false =>
      exact ⟨False.elim, fun impossible => nomatch impossible⟩
    | true =>
      exact ⟨fun _ => rfl, fun _ _ _ bottom => bottom⟩
  | bottom => exact ⟨False.elim, fun impossible => nomatch impossible⟩
  | implies a b left right =>
    exact ⟨fun code => implication_bool.mpr (fun ea =>
      (right world).mp (code world (model.reflexive world) ((left world).mpr ea))),
      fun verdict later _ input => (right later).mpr (implication_bool.mp verdict ((left later).mp input))⟩
  | both a b left right =>
    exact ⟨fun pair => and_bool.mpr ⟨(left world).mp pair.1, (right world).mp pair.2⟩,
      fun verdict => ⟨(left world).mpr (and_bool.mp verdict).1, (right world).mpr (and_bool.mp verdict).2⟩⟩
  | either a b left right =>
    exact ⟨fun regions => or_bool.mpr (regions.elim
      (fun first => .inl ((left world).mp first)) (fun second => .inr ((right world).mp second))),
      fun verdict => (or_bool.mp verdict).elim
        (fun first => .inl ((left world).mpr first)) (fun second => .inr ((right world).mpr second))⟩

private def oneWorld : Model Unit where
  accesses _ _ := True
  reflexive _ := True.intro
  transitive _ _ := True.intro
  holdsAtom _ _ := False
  atomPersists _ v := v

theorem closed_substitution_is_derivable_iff_true (split : ∀ p : Prop, p ∨ ¬ p)
    (val : Nat → Bool) (formula : Proposition) :
    Deduces [] (substituteConstants val formula) ↔ evaluates val formula = true := by
  constructor
  · intro derivation
    exact (constant_substitution_has_same_value oneWorld () val formula).mp
      (propositional_soundness derivation oneWorld () (fun _ inEmpty => nomatch inEmpty))
  · intro verdict
    exact propositional_kripke_completeness split
      (fun _ model world _ => (constant_substitution_has_same_value model world val formula).mpr verdict)

def variableIndices : Proposition → List Nat
  | .atom index => [index]
  | .bottom => []
  | .implies a b | .both a b | .either a b => variableIndices a ++ variableIndices b

def excludedAtom (index : Nat) : Proposition :=
  .either (.atom index) ((.atom index : Proposition).neg)

/-- Agreement at the root about the relevant atoms forces each extension to
    compute the same Boolean truth values for all subformulas. -/
theorem decided_atoms_give_boolean_forcing {World : Type} (model : Model World)
    (root : World) (val : Nat → Bool) (formula : Proposition)
    (atomic : ∀ i ∈ variableIndices formula, ∀ w, model.accesses root w →
      (forces model w (.atom i) ↔ val i = true)) :
    ∀ w, model.accesses root w → (forces model w formula ↔ evaluates val formula = true) := by
  induction formula with
  | atom index => exact atomic index (.head _)
  | bottom => exact fun _ _ => ⟨False.elim, fun impossible => nomatch impossible⟩
  | both _ _ ihA ihB =>
    intro w accessible
    have left := ihA (fun i mem => atomic i (List.mem_append_left _ mem)) w accessible
    have right := ihB (fun i mem => atomic i (List.mem_append_right _ mem)) w accessible
    exact ⟨fun both => and_bool.mpr ⟨left.mp both.1, right.mp both.2⟩,
      fun truth => ⟨left.mpr (and_bool.mp truth).1, right.mpr (and_bool.mp truth).2⟩⟩
  | either _ _ ihA ihB =>
    intro w accessible
    have left := ihA (fun i mem => atomic i (List.mem_append_left _ mem)) w accessible
    have right := ihB (fun i mem => atomic i (List.mem_append_right _ mem)) w accessible
    exact ⟨fun divided => or_bool.mpr (divided.elim
      (fun hit => .inl (left.mp hit)) (fun hit => .inr (right.mp hit))),
      fun truth => (or_bool.mp truth).elim (fun hit => .inl (left.mpr hit))
        (fun hit => .inr (right.mpr hit))⟩
  | implies _ _ ihA ihB =>
    intro w accessible
    have left := ihA (fun i mem => atomic i (List.mem_append_left _ mem))
    have right := ihB (fun i mem => atomic i (List.mem_append_right _ mem))
    exact ⟨fun descent => implication_bool.mpr (fun a =>
      (right w accessible).mp (descent w (model.reflexive w) ((left w accessible).mpr a))),
      fun verdict later laterAccess premise =>
        let fromRoot := model.transitive accessible laterAccess
        (right later fromRoot).mpr (implication_bool.mp verdict ((left later fromRoot).mp premise))⟩

theorem boolean_validity_derives_with_finite_classical_inputs
    (decideMeta : ∀ p : Prop, Decidable p) (formula : Proposition)
    (valid : ∀ val, evaluates val formula = true) :
    Deduces ((variableIndices formula).map excludedAtom) formula := by
  have split : ∀ p : Prop, p ∨ ¬ p := fun p =>
    match decideMeta p with
    | .isTrue pos => .inl pos
    | .isFalse denied => .inr denied
  apply propositional_kripke_completeness split
  intro World model root premises
  let val : Nat → Bool := fun index =>
    match decideMeta (forces model root (.atom index)) with
    | .isTrue _ => true
    | .isFalse _ => false
  have mem_map {i : Nat} {xs : List Nat} (mem : i ∈ xs) : excludedAtom i ∈ xs.map excludedAtom := by
    induction mem with
    | head => exact .head _
    | tail _ _ ih => exact .tail _ ih
  have atomic : ∀ i ∈ variableIndices formula, ∀ w, model.accesses root w →
      (forces model w (.atom i) ↔ val i = true) := by
    intro i member w access
    have casesAtRoot := premises (excludedAtom i) (mem_map member)
    unfold val
    cases decideMeta (forces model root (.atom i)) with
    | isTrue forced =>
      exact ⟨fun _ => rfl, fun _ => model.atomPersists access forced⟩
    | isFalse fails =>
      exact ⟨fun atW => casesAtRoot.elim (fun yes => (fails yes).elim)
        (fun no => (no w access atW).elim), fun impossible => nomatch impossible⟩
  exact (decided_atoms_give_boolean_forcing model root val formula atomic root (model.reflexive root)).mpr
    (valid val)

def curried : List Proposition → Proposition → Proposition
  | [], result => result
  | first :: rest, result => .implies first (curried rest result)

theorem curried_boolean (val : Nat → Bool) (premises : List Proposition) (result : Proposition) :
    evaluates val (curried premises result) = true ↔
      ((∀ premise ∈ premises, evaluates val premise = true) → evaluates val result = true) := by
  induction premises with
  | nil => exact ⟨fun h _ => h, fun h => h (fun _ member => nomatch member)⟩
  | cons first rest ih =>
    exact ⟨fun h all => ih.mp (implication_bool.mp h (all _ (.head _)))
        (fun p mem => all p (.tail _ mem)),
      fun use => implication_bool.mpr (fun given => ih.mpr
        (fun others => use (below_head given others)))⟩

/-- A finite intuitionistically admissible rule is a classical consequence.
    The only extra premises are the finitely many atomic instances of excluded
    middle occurring in the curried implication. -/
theorem admissible_intuitionistic_rule_is_classically_derivable
    (decideMeta : ∀ p : Prop, Decidable p) (premises : List Proposition) (result : Proposition)
    (admissible : ∀ substitution : Nat → Proposition,
      (∀ p ∈ premises, Deduces [] (substituteAtoms substitution p)) →
      Deduces [] (substituteAtoms substitution result)) :
    Deduces ((variableIndices (curried premises result)).map excludedAtom)
      (curried premises result) := by
  have split : ∀ p : Prop, p ∨ ¬ p := fun p =>
    match decideMeta p with
    | .isTrue pos => .inl pos
    | .isFalse denied => .inr denied
  apply boolean_validity_derives_with_finite_classical_inputs decideMeta
  intro val
  apply (curried_boolean val premises result).mpr
  intro inputs
  exact (closed_substitution_is_derivable_iff_true split val result).mp
    (admissible _ (fun p mem =>
      (closed_substitution_is_derivable_iff_true split val p).mpr (inputs p mem)))

def ClassicallyProvable (formula : Proposition) : Prop :=
  Deduces ((variableIndices formula).map excludedAtom) formula

private theorem classical_proof_has_boolean_value (formula : Proposition)
    (proof : ClassicallyProvable formula) (val : Nat → Bool) :
    evaluates val formula = true := by
  let model : Model Unit := { oneWorld with
    holdsAtom := fun _ i => val i = true
    atomPersists := fun _ verdict => verdict }
  have atomic : ∀ i ∈ variableIndices formula, ∀ w, model.accesses () w →
      (forces model w (.atom i) ↔ val i = true) := fun _ _ _ _ => Iff.rfl
  have premises : ∀ f ∈ (variableIndices formula).map excludedAtom, forces model () f := by
    intro f inContext
    have split : ∀ i, forces model () (excludedAtom i) := by
      intro i
      cases verdict : val i with
      | true => exact .inl verdict
      | false => exact .inr (fun _ _ forced => Bool.noConfusion (verdict.symm.trans forced))
    suffices ∀ {indices : List Nat}, f ∈ indices.map excludedAtom → forces model () f from
      this inContext
    intro indices present
    induction indices with
    | nil => exact nomatch present
    | cons i tail ih =>
      cases present with
      | head => exact split i
      | tail _ mem => exact ih mem
  exact (decided_atoms_give_boolean_forcing model () val formula atomic () True.intro).mp
    (propositional_soundness proof model () premises)

theorem classical_propositional_structural_completeness
    (decideMeta : ∀ q : Prop, Decidable q) (premises : List Proposition) (result : Proposition)
    (admissible : ∀ substitution : Nat → Proposition,
      (∀ p ∈ premises, ClassicallyProvable (substituteAtoms substitution p)) →
      ClassicallyProvable (substituteAtoms substitution result)) :
    ClassicallyProvable (curried premises result) := by
  have split : ∀ q : Prop, q ∨ ¬ q := fun q =>
    match decideMeta q with
    | .isTrue pos => .inl pos
    | .isFalse denied => .inr denied
  apply boolean_validity_derives_with_finite_classical_inputs decideMeta
  intro val
  apply (curried_boolean val premises result).mpr
  intro values
  have derivation : ClassicallyProvable (substituteConstants val result) :=
    admissible _ (fun p mem => weakening
      ((closed_substitution_is_derivable_iff_true split val p).mpr (values p mem))
      (fun _ empty => nomatch empty))
  exact (constant_substitution_has_same_value oneWorld () val result).mp
    (have boolValue := classical_proof_has_boolean_value _ derivation (fun _ => false)
     have evaluationForEmpty : ∀ f, forces oneWorld () f ↔ evaluates (fun _ => false) f = true :=
       fun f => decided_atoms_give_boolean_forcing oneWorld () (fun _ => false) f
         (fun _ _ _ _ => ⟨False.elim, fun no => Bool.noConfusion no⟩) () True.intro
     (evaluationForEmpty _).mpr boolValue)

#print axioms constant_substitution_has_same_value
#print axioms closed_substitution_is_derivable_iff_true
#print axioms boolean_validity_derives_with_finite_classical_inputs
#print axioms admissible_intuitionistic_rule_is_classically_derivable
#print axioms classical_propositional_structural_completeness

end WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.Harrop

namespace WaslFasl.PreliminariesMinusOneAudit.StartingPoint

/-- A test of uptake responsive to a judgment's force factors through the
    distinction relevant to that test, regardless of how it was produced. -/
theorem different_assessment_distinguishes_use {Reading Use Result : Type}
    (use : Reading → Use) (assess : Use → Result) {first second : Reading}
    (difference : assess (use first) ≠ assess (use second)) :
    use first ≠ use second :=
  fun same => difference (congrArg assess same)

/-- An unresolved reading can still support any consequence common to
    its eligible resolutions. No canonical resolution is selected. -/
theorem common_consequence_of_eligible_readings {Reading : Type}
    (eligible : Reading → Prop) {consequence : Prop} {reading : Reading}
    (admitted : eligible reading) (supported : ∀ candidate, eligible candidate → consequence) :
    consequence :=
  supported reading admitted

/-- Even a nonconstant profile of assessment does not determine a unique
    split of the readings into subject, content, and respect. -/
theorem discriminating_assessment_allows_different_decompositions :
    ∃ (first second : Bool → Bool × Bool × Bool) (assess : Bool × Bool × Bool → Bool),
      (∀ input, assess (first input) = assess (second input)) ∧
      assess (first true) ≠ assess (first false) ∧
      (first true).1 ≠ (second true).1 ∧
      (first true).2.1 ≠ (second true).2.1 ∧
      (first true).2.2 ≠ (second true).2.2 :=
  ⟨fun value => (value, false, false), fun value => (false, value, true),
    fun coordinates => coordinates.1 || coordinates.2.1,
    fun value => by cases value <;> rfl, by decide, by decide, by decide, by decide⟩

open WaslFasl.PreliminariesMinusOneAudit.SplitSemantics

/-- With both support bits independent, an assessment can be completely
    specified while exclusion and coverage each fail in the same semantics. -/
theorem determinate_pairs_allow_gaps_and_overlap :
    (∃ gap : TruthStatus, ¬ Designated (join gap (negate gap))) ∧
    (∃ overlap : TruthStatus, Designated overlap ∧ Designated (negate overlap)) := by
  exact ⟨⟨⟨false, false⟩, kleene_gap_leaves_split_and_its_negation_undesignated.1⟩,
    ⟨⟨true, true⟩, rfl, rfl⟩⟩

/-- A strict rejection excludes the target from the same trial. The
    exclusion is entirely local and grants no rule about other judgments. -/
theorem strict_rejection_excludes_same_admission {Judgment : Type}
    (admits : Judgment → Prop) {target : Judgment}
    (rejectsTarget : admits target → False) : ¬ admits target :=
  rejectsTarget

#print axioms different_assessment_distinguishes_use
#print axioms common_consequence_of_eligible_readings
#print axioms discriminating_assessment_allows_different_decompositions
#print axioms determinate_pairs_allow_gaps_and_overlap
#print axioms strict_rejection_excludes_same_admission

end WaslFasl.PreliminariesMinusOneAudit.StartingPoint

namespace WaslFasl.PreliminariesMinusOneAudit.PragmaticUse

/-- The context filter is supplied by evidence about the occasion.
The claim tested against it concerns the attributed effect. -/
def Warranted {Reading : Type} (eligible effect : Reading → Prop) : Prop :=
  (∃ reading, eligible reading) ∧ ∀ reading, eligible reading → effect reading

theorem warranted_composes_without_resolving_the_reading {Reading : Type}
    {eligible first second : Reading → Prop} (warrant : Warranted eligible first)
    (transfer : ∀ reading, eligible reading → first reading → second reading) :
    Warranted eligible second :=
  ⟨warrant.1, fun reading admitted => transfer reading admitted (warrant.2 reading admitted)⟩

theorem one_eligible_defeater_blocks_the_specific_attribution {Reading : Type}
    {eligible effect : Reading → Prop} {reading : Reading}
    (admitted : eligible reading) (defeater : ¬ effect reading) :
    ¬ Warranted eligible effect :=
  fun warrant => defeater (warrant.2 reading admitted)

theorem no_eligible_reading_precludes_warrant {Reading : Type}
    {eligible effect : Reading → Prop} (absent : ¬ ∃ reading, eligible reading) :
    ¬ Warranted eligible effect :=
  fun warrant => absent warrant.1

/-- A warranted attribution survives restriction of its live readings
as long as at least one reading remains. -/
theorem warranted_survives_nonempty_restriction {Reading : Type}
    {earlier later effect : Reading → Prop} (warrant : Warranted earlier effect)
    (retained : ∃ reading, later reading)
    (restriction : ∀ reading, later reading → earlier reading) :
    Warranted later effect :=
  ⟨retained, fun reading admitted => warrant.2 reading (restriction reading admitted)⟩

inductive Force where
  | rejects
  | suspends
  deriving DecidableEq

structure SilenceReading where
  voiced : Bool
  target : Unit
  force : Force
  updatesProcedure : Bool

def readings (choice : Bool) : SilenceReading :=
  ⟨false, (), if choice then .rejects else .suspends, true⟩

/-- A shared procedural effect survives ambiguity about uptake.
Each competing positive attribution of force has a live defeater. -/
theorem silence_can_warrant_an_effect_without_warranting_a_force :
    (∀ choice, (readings choice).voiced = false ∧ (readings choice).target = ()) ∧
    Warranted (fun _ : Bool => True) (fun choice => (readings choice).updatesProcedure = true) ∧
    (∀ choice, (readings choice).force = .rejects ∨ (readings choice).force = .suspends) ∧
    (¬ Warranted (fun _ : Bool => True) (fun choice => (readings choice).force = .rejects)) ∧
    (¬ Warranted (fun _ : Bool => True) (fun choice => (readings choice).force = .suspends)) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ⟨⟨false, True.intro⟩, fun _ _ => rfl⟩, ?_, ?_, ?_⟩
  · intro choice
    cases choice
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact one_eligible_defeater_blocks_the_specific_attribution (reading := false)
      True.intro (by decide)
  · exact one_eligible_defeater_blocks_the_specific_attribution (reading := true)
      True.intro (by decide)

#print axioms warranted_composes_without_resolving_the_reading
#print axioms one_eligible_defeater_blocks_the_specific_attribution
#print axioms no_eligible_reading_precludes_warrant
#print axioms warranted_survives_nonempty_restriction
#print axioms silence_can_warrant_an_effect_without_warranting_a_force

end WaslFasl.PreliminariesMinusOneAudit.PragmaticUse

namespace WaslFasl.PreliminariesMinusOneAudit.PragmaticUse

/-- Rival analyses can agree on every verdict in the observed context
and disagree once an extra context is included. -/
theorem local_agreement_does_not_license_context_transfer :
    ∃ fixed enriched : Bool → Bool,
      fixed false = enriched false ∧ fixed true ≠ enriched true ∧
      Warranted (fun context => context = false) (fun context => enriched context = true) ∧
      ¬ Warranted (fun _ : Bool => True) (fun context => enriched context = true) := by
  refine ⟨fun _ => true, fun context => !context, rfl, by decide, ?_, ?_⟩
  · exact ⟨⟨false, rfl⟩, fun _ equal => equal ▸ rfl⟩
  · exact one_eligible_defeater_blocks_the_specific_attribution (reading := true)
      True.intro (by decide)

/-- An institutional rule can constitute a change of procedure on silence.
The participant's actual assent can vary while the rule and its input stay fixed. -/
theorem procedural_default_does_not_establish_assent :
    ∃ (silence assent : Bool → Bool) (procedure : Bool → Bool),
      (∀ report, silence report = true) ∧
      (∀ report, procedure (silence report) = true) ∧
      assent false ≠ assent true ∧
      ¬ Warranted (fun _ : Bool => True) (fun report => assent report = true) :=
  ⟨fun _ => true, id, id, fun _ => rfl, fun _ => rfl, by decide,
    one_eligible_defeater_blocks_the_specific_attribution (reading := false)
      True.intro (by decide)⟩

/-- Joint warrant requires each admissible whole reading to support both
claims. Separate reports on nonempty filters need not have a shared reading. -/
theorem jointly_warranted_on_compatible_readings {Reading : Type}
    {firstContext secondContext first second : Reading → Prop}
    (firstWarrant : Warranted firstContext first)
    (secondWarrant : Warranted secondContext second)
    (overlap : ∃ reading, firstContext reading ∧ secondContext reading) :
    Warranted (fun reading => firstContext reading ∧ secondContext reading)
              (fun reading => first reading ∧ second reading) :=
  ⟨overlap, fun reading ⟨left, right⟩ =>
    ⟨firstWarrant.2 reading left, secondWarrant.2 reading right⟩⟩

/-- Independent warrant can be based on mutually exclusive contextual
presuppositions. In that case neither conjunction nor opposition is licensed
by simply retaining both reports' distinct presuppositions. -/
theorem separate_warrants_can_lack_a_joint_reading :
    Warranted (fun reading : Bool => reading = true) (fun reading => reading = true) ∧
    Warranted (fun reading : Bool => reading = false) (fun reading => reading = false) ∧
    ¬ (∃ reading : Bool, reading = true ∧ reading = false) := by
  refine ⟨⟨⟨true, rfl⟩, fun _ source => source⟩,
    ⟨⟨false, rfl⟩, fun _ source => source⟩, ?_⟩
  rintro ⟨_, affirmed, denied⟩
  exact Bool.noConfusion (affirmed.symm.trans denied)

#print axioms local_agreement_does_not_license_context_transfer
#print axioms procedural_default_does_not_establish_assent
#print axioms jointly_warranted_on_compatible_readings
#print axioms separate_warrants_can_lack_a_joint_reading

end WaslFasl.PreliminariesMinusOneAudit.PragmaticUse

namespace WaslFasl.PreliminariesMinusOneAudit.PragmaticUse

/-- Uniform transfer on the relevant features is exactly containment of the
destination's feature image in the source's nonempty image. The reverse
direction tests the predicate of being in the source image itself. -/
theorem uniform_context_transfer_iff_coverage {First Second Feature : Type}
    (source : First → Feature) (target : Second → Feature)
    (sourcePresent : Nonempty First) :
    (∀ effect : Feature → Prop,
        Warranted (fun _ : First => True) (fun reading => effect (source reading)) →
        Warranted (fun _ : Second => True) (fun reading => effect (target reading))) ↔
      (Nonempty Second ∧ ∀ reading, ∃ original, source original = target reading) := by
  constructor
  · intro transfer
    obtain ⟨original⟩ := sourcePresent
    have inImage := transfer (fun value => ∃ reading, source reading = value)
      ⟨⟨original, True.intro⟩, fun reading _ => ⟨reading, rfl⟩⟩
    obtain ⟨reading, _⟩ := inImage.1
    exact ⟨⟨reading⟩, fun reading => inImage.2 reading True.intro⟩
  · rintro ⟨⟨reading⟩, coverage⟩ effect proved
    refine ⟨⟨reading, True.intro⟩, ?_⟩
    intro targetReading _
    obtain ⟨sourceReading, same⟩ := coverage targetReading
    rw [← same]
    exact proved.2 sourceReading True.intro

/-- Both analyses affirm in the first context. In the second, the
context-sensitive analysis supplies a live negative witness. -/
theorem agreement_in_first_context_with_defeater_in_second :
    let verdict := fun (secondContext contextualAnalysis : Bool) =>
      !(secondContext && contextualAnalysis)
    Warranted (fun _ : Bool => True) (fun analysis => verdict false analysis = true) ∧
    verdict true false = true ∧ verdict true true = false ∧
    ¬ Warranted (fun _ : Bool => True) (fun analysis => verdict true analysis = true) := by
  refine ⟨⟨⟨false, True.intro⟩, fun analysis _ => ?_⟩, rfl, rfl, ?_⟩
  · cases analysis <;> rfl
  · exact one_eligible_defeater_blocks_the_specific_attribution
      (reading := true) True.intro (by decide)

#print axioms uniform_context_transfer_iff_coverage
#print axioms agreement_in_first_context_with_defeater_in_second

end WaslFasl.PreliminariesMinusOneAudit.PragmaticUse

namespace WaslFasl.ChapterOneEarlyPropositions

-- ق١–ق٢: equality of the fixed designation and discrimination by evidence.
theorem same_designation_excludes_mismatch {Subject Designation : Type}
    (denote : Subject → Designation) (subject : Subject) :
    ¬ (denote subject ≠ denote subject) :=
  fun mismatch => mismatch rfl

theorem discriminating_test_exhibits_respect {Subject : Type}
    (test : Subject → Prop) {first second : Subject}
    (present : test first) (absent : ¬ test second) :
    first ≠ second ∧ ∃ respect : Subject → Prop, respect first ∧ ¬ respect second :=
  ⟨fun equality => absent (equality ▸ present), ⟨test, present, absent⟩⟩

-- ق٢٫٥: prior content of an object and the later production of a report
-- concern two typed events, even when they concern the very same item.
theorem prior_data_can_precede_a_distinct_act :
    ∃ (given learned : Bool → Prop),
      given false ∧ ¬ learned false ∧ learned true :=
  ⟨fun _ => True, fun stage => stage = true, True.intro, by decide, rfl⟩

-- ق٣: an identified intentional object need not have an external token.
theorem determinate_target_does_not_imply_external_instance :
    ∃ (designate : Unit → Prop) (external : Unit → Prop),
      designate () ∧ ¬ (∃ object, external object ∧ designate object) :=
  ⟨fun _ => True, fun _ => False, True.intro, fun ⟨_, falsehood, _⟩ => falsehood⟩

-- ق٤: a predicate common to the subject and its comparator cannot, by
-- itself, be the predicate that distinguishes them in the same comparison.
theorem genus_and_difference_are_separated {Subject : Type}
    {genus difference : Subject → Prop} {species comparator : Subject}
    (shared : genus comparator) (distinguished : ¬ difference comparator)
    (complete : genus species ∧ difference species) :
    genus species ∧ difference species ∧ genus ≠ difference := by
  refine ⟨complete.1, complete.2, ?_⟩
  intro equality
  exact distinguished (equality ▸ shared)

-- ق٦–ق٧٫٤: changing truth without changing the report refutes sufficiency
-- of the bare act. An internal criterion can have that same discriminatory
-- power, so the test by itself does not establish ontological exteriority.
theorem fixed_report_can_have_internal_truth_determinant :
    ∃ (report value : Bool → Prop), (∀ situation, report situation) ∧
      value true ∧ ¬ value false ∧ ¬ (∀ situation, report situation → value situation) :=
  ⟨fun _ => True, fun situation => situation = true, fun _ => True.intro, rfl, by decide,
    fun derives => Bool.noConfusion (derives false True.intro)⟩

theorem criterion_partly_depends_on_judgment_without_being_fixed_by_it :
    ∃ holds : Bool → Bool → Prop, holds true true ∧ ¬ holds true false ∧ ¬ holds false true :=
  ⟨fun judgment independent => judgment = true ∧ independent = true,
    ⟨rfl, rfl⟩, fun impossible => Bool.noConfusion impossible.2,
    fun impossible => Bool.noConfusion impossible.1⟩

theorem actual_application_exhibits_external_instance {Subject : Type}
    {external predicate : Subject → Prop} {subject : Subject}
    (actual : external subject) (correct : predicate subject) :
    ∃ object, external object ∧ predicate object :=
  ⟨subject, actual, correct⟩

-- ق٧٫٥–ق٧٫٦: the bearer reached by a chain is not necessarily its
-- first item. A shown derivation retains each role separately.
inductive SupportPath {Object : Type} (supports : Object → Object → Prop) :
    Object → Object → Prop where
  | direct {item bearer} : supports item bearer → SupportPath supports item bearer
  | extend {item next bearer} :
      supports item next → SupportPath supports next bearer → SupportPath supports item bearer

theorem terminal_bearer_does_not_replace_direct_subject {Object : Type}
    {supports : Object → Object → Prop} {quality subject bearer : Object}
    (direct : supports quality subject) (later : SupportPath supports subject bearer) :
    supports quality subject ∧ SupportPath supports quality bearer :=
  ⟨direct, .extend direct later⟩

-- ق٨: mental presence and truthful negative bearing need not supply
-- an external instance of the concept that is negated.
theorem true_external_denial_without_positive_instance :
    ∃ (present : Prop) (external predicates : Bool → Prop),
      present ∧ (∃ object, external object) ∧
      (∀ object, external object → ¬ predicates object) ∧
      ¬ ∃ object, external object ∧ predicates object :=
  ⟨True, fun _ => True, fun _ => False, True.intro, ⟨true, True.intro⟩,
    fun _ _ impossible => impossible, fun ⟨_, _, impossible⟩ => impossible⟩

-- ق٨٫٥–ق٨٫٨: form of predication, application, and warrant.
theorem common_instance_does_not_identify_predicates :
    ∃ (first second : Bool → Prop), (first true ↔ second true) ∧ first false ∧ ¬ second false :=
  ⟨fun _ => True, fun value => value = true, ⟨fun _ => rfl, fun _ => True.intro⟩,
    True.intro, by decide⟩

theorem application_uses_a_predicate_without_replacing_it_by_its_instance {Subject : Type}
    (predicate : Subject → Prop) (subject : Subject) (applies : predicate subject) :
    ∃ instanceOfPredicate, instanceOfPredicate = subject ∧ predicate instanceOfPredicate :=
  ⟨subject, rfl, applies⟩

theorem constitutive_identity_is_compatible_with_distinct_evidence :
    ∃ (content : Bool) (grounds : Bool → Prop), content = content ∧
      grounds true ∧ ¬ grounds false :=
  ⟨true, fun reason => reason = true, rfl, rfl, by decide⟩

theorem conceptual_content_can_be_fixed_with_or_without_application :
    ∃ (content : Bool → Unit) (applies : Bool → Prop),
      content true = content false ∧ applies true ∧ ¬ applies false :=
  ⟨fun _ => (), fun condition => condition = true, rfl, rfl, by decide⟩

-- ق٩: actuality excludes impossibility. The separate negation of
-- necessity then yields the precise double exclusion used in the text.
theorem actuality_and_nonnecessity_yield_possibility {State : Type} {holds : State → Prop}
    {actual : State} (obtains : holds actual) (notNecessary : ¬ ∀ state, holds state) :
    (¬ ∀ state, holds state) ∧ (¬ ∀ state, ¬ holds state) :=
  ⟨notNecessary, fun impossible => impossible actual obtains⟩

theorem an_omitted_condition_can_still_hold_in_every_state :
    ∃ (occursInDefinition : Prop) (holds : Bool → Prop),
      ¬ occursInDefinition ∧ ∀ state, holds state :=
  ⟨False, fun _ => True, id, fun _ => True.intro⟩

-- ق١٠: the three operative uses of a single constraint and the
-- separate deliberative suspension of any decision about its use.
inductive ConstraintUse where
  | unconditioned
  | withConstraint
  | withoutConstraint
  deriving DecidableEq

theorem operative_considerations_are_exhaustive (choice : ConstraintUse) :
    choice = .unconditioned ∨ choice = .withConstraint ∨ choice = .withoutConstraint := by
  cases choice
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem suspension_is_distinct_from_an_unconditioned_use :
    (none : Option ConstraintUse) ≠ some .unconditioned :=
  fun impossible => nomatch impossible

/-- Once the two operative conditions have been specified and their
joint imposition is excluded, their profile has exactly the three forms. -/
theorem constraint_profile_has_three_forms (requiresPresence requiresAbsence : Bool)
    (consistent : ¬ (requiresPresence = true ∧ requiresAbsence = true)) :
    (requiresPresence = false ∧ requiresAbsence = false) ∨
    (requiresPresence = true ∧ requiresAbsence = false) ∨
    (requiresPresence = false ∧ requiresAbsence = true) := by
  cases requiresPresence <;> cases requiresAbsence
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact False.elim (consistent ⟨rfl, rfl⟩)

#print axioms same_designation_excludes_mismatch
#print axioms discriminating_test_exhibits_respect
#print axioms prior_data_can_precede_a_distinct_act
#print axioms determinate_target_does_not_imply_external_instance
#print axioms genus_and_difference_are_separated
#print axioms fixed_report_can_have_internal_truth_determinant
#print axioms criterion_partly_depends_on_judgment_without_being_fixed_by_it
#print axioms actual_application_exhibits_external_instance
#print axioms terminal_bearer_does_not_replace_direct_subject
#print axioms true_external_denial_without_positive_instance
#print axioms common_instance_does_not_identify_predicates
#print axioms application_uses_a_predicate_without_replacing_it_by_its_instance
#print axioms constitutive_identity_is_compatible_with_distinct_evidence
#print axioms conceptual_content_can_be_fixed_with_or_without_application
#print axioms actuality_and_nonnecessity_yield_possibility
#print axioms an_omitted_condition_can_still_hold_in_every_state
#print axioms operative_considerations_are_exhaustive
#print axioms constraint_profile_has_three_forms
#print axioms suspension_is_distinct_from_an_unconditioned_use

end WaslFasl.ChapterOneEarlyPropositions

namespace WaslFasl.ChapterOneEarlyPropositions

/-- Content read from an input and a new act that receives it can coincide
in content while remaining distinct in occurrence. -/
theorem preexisting_content_can_be_received_by_a_new_act :
    ∃ (input report : Bool → Option Bool) (content : Bool),
      input false = some content ∧ report false = none ∧ report true = some content :=
  ⟨fun _ => some true, fun later => if later then some true else none, true, rfl, rfl, rfl⟩

/-- Proofs of grounding build an actual chain to a base. Each application
supplies its own immediate subject and a grounding proof for that subject. -/
inductive Grounded {Object : Type} (basis : Object → Prop) (supports : Object → Object → Prop) :
    Object → Prop where
  | base {item} : basis item → Grounded basis supports item
  | step {item subject} : supports item subject → Grounded basis supports subject →
      Grounded basis supports item

theorem grounded_item_is_a_basis_or_reaches_one {Object : Type}
    {basis : Object → Prop} {supports : Object → Object → Prop} {item : Object}
    (derivation : Grounded basis supports item) :
    basis item ∨ ∃ bearer, basis bearer ∧ SupportPath supports item bearer := by
  induction derivation with
  | base independent => exact Or.inl independent
  | step direct _ preceding =>
    rcases preceding with immediate | ⟨bearer, independent, path⟩
    · exact Or.inr ⟨_, immediate, .direct direct⟩
    · exact Or.inr ⟨bearer, independent, .extend direct path⟩

theorem grounded_attribute_has_immediate_and_final_bearer {Object : Type}
    {basis : Object → Prop} {supports : Object → Object → Prop} {item : Object}
    (notIndependent : ¬ basis item) (derivation : Grounded basis supports item) :
    ∃ subject bearer, supports item subject ∧ basis bearer ∧ SupportPath supports item bearer := by
  cases derivation with
  | base independent => exact False.elim (notIndependent independent)
  | step direct preceding =>
    rcases grounded_item_is_a_basis_or_reaches_one preceding with immediate |
      ⟨bearer, independent, path⟩
    · exact ⟨_, _, direct, immediate, .direct direct⟩
    · exact ⟨_, bearer, direct, independent, .extend direct path⟩

def ascendingSupport (item subject : Nat) : Prop := subject = item + 1

/-- The same local law admits two assignments. In the all-actual assignment
every giver inherits the relevant state from a distinct earlier source,
and the graph has no terminal subject. -/
theorem strictly_ordered_support_admits_actuality_without_basis :
    ∃ (actual absent : Nat → Prop),
      actual 0 ∧ ¬ absent 0 ∧
      (∀ item subject, ascendingSupport item subject →
        (actual item ↔ actual subject) ∧ (absent item ↔ absent subject)) ∧
      (∀ {item subject}, SupportPath ascendingSupport item subject → item < subject) ∧
      (∀ item, ¬ ∀ subject, ¬ ascendingSupport item subject) := by
  refine ⟨fun _ => True, fun _ => False, True.intro, id, fun _ _ _ => ⟨Iff.rfl, Iff.rfl⟩,
    ?_, fun item noSubject => noSubject (item + 1) rfl⟩
  intro item subject path
  induction path with
  | direct edge => exact edge ▸ Nat.lt_succ_self _
  | extend edge _ later => exact Nat.lt_trans (edge ▸ Nat.lt_succ_self _) later

/-- Keeping the report and the appearance fixed leaves room for different
external assignments, even if the internal constraints give one verdict. -/
theorem the_same_internal_profile_can_leave_external_truth_open :
    ∃ (report appearance internal exteriorYes exteriorNo : Bool → Bool),
      (∀ input, report input = true ∧ appearance input = true) ∧
      internal true = true ∧ internal false = false ∧
      exteriorYes true = true ∧ exteriorNo true = false :=
  ⟨fun _ => true, fun _ => true, id, id, fun _ => false,
    fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem calibrated_actual_application_exhibits_external_condition
    {Object : Type} {independent verified applies : Object → Prop} {object : Object}
    (witness : verified object) (calibration : ∀ candidate, verified candidate →
      independent candidate ∧ applies candidate) :
    ∃ candidate, independent candidate ∧ applies candidate :=
  ⟨object, calibration object witness⟩

/-- A numerically single relational item can be shared by distinct
subjects without becoming two numerically distinct copies of itself. -/
theorem one_relational_term_can_be_shared_by_distinct_subjects :
    ∃ (participates : Bool → Unit → Prop),
      true ≠ false ∧ participates true () ∧ participates false () ∧
      ¬ (∃ first second : Unit, first ≠ second) :=
  ⟨fun _ _ => True, by decide, True.intro, True.intro,
    fun ⟨first, second, different⟩ => different (Subsingleton.elim first second)⟩

/-- Externally represented modal grounds are not excluded by the existence
of actual but nonnecessary states in the stipulated modal range. -/
theorem actual_contingency_can_have_a_distinct_external_ground :
    ∃ (externalCondition holds : Bool → Prop),
      (∀ state, holds state ↔ externalCondition state) ∧
      externalCondition true ∧ ¬ externalCondition false ∧
      holds true ∧ (¬ ∀ state, holds state) ∧ (¬ ∀ state, ¬ holds state) :=
  ⟨fun state => state = true, fun state => state = true, fun _ => Iff.rfl,
    rfl, by decide, rfl, fun necessary => Bool.noConfusion (necessary false),
    fun impossible => impossible true rfl⟩

#print axioms preexisting_content_can_be_received_by_a_new_act
#print axioms grounded_item_is_a_basis_or_reaches_one
#print axioms grounded_attribute_has_immediate_and_final_bearer
#print axioms strictly_ordered_support_admits_actuality_without_basis
#print axioms the_same_internal_profile_can_leave_external_truth_open
#print axioms calibrated_actual_application_exhibits_external_condition
#print axioms one_relational_term_can_be_shared_by_distinct_subjects
#print axioms actual_contingency_can_have_a_distinct_external_ground

end WaslFasl.ChapterOneEarlyPropositions

namespace WaslFasl.ChapterOneEarlyPropositions

private def removeVisited {Object : Type} [DecidableEq Object] (visited : Object) :
    List Object → List Object
  | [] => []
  | first :: rest => if first = visited then rest else first :: removeVisited visited rest

private theorem removeVisited_has_fewer_candidates {Object : Type} [DecidableEq Object]
    {visited : Object} {pool : List Object} (present : visited ∈ pool) :
    (removeVisited visited pool).length < pool.length := by
  induction pool with
  | nil => cases present
  | cons first rest previous =>
    by_cases equal : first = visited
    · rw [removeVisited, if_pos equal]
      exact Nat.lt_succ_self _
    · rw [removeVisited, if_neg equal]
      cases present with
      | head => exact False.elim (equal rfl)
      | tail _ tail => exact Nat.succ_lt_succ (previous tail)

private theorem removeVisited_keeps_other_candidates {Object : Type} [DecidableEq Object]
    {visited subject : Object} {pool : List Object} (different : subject ≠ visited)
    (present : subject ∈ pool) : subject ∈ removeVisited visited pool := by
  induction pool with
  | nil => cases present
  | cons first rest previous =>
    by_cases equal : first = visited
    · rw [removeVisited, if_pos equal]
      cases present with
      | head => exact False.elim (different equal)
      | tail _ tail => exact tail
    · rw [removeVisited, if_neg equal]
      cases present with
      | head => exact List.Mem.head _
      | tail _ tail => exact List.Mem.tail _ (previous tail)

/-- Exhausting a finite list of reachable subjects supplies an actual basis
without assuming a rank on the graph. Erasure decreases the search size. -/
theorem finite_acyclic_actual_support_reaches_basis {Object : Type} [DecidableEq Object]
    (sources : Object → List Object) (actual : Object → Prop)
    (acyclic : ∀ object, ¬ SupportPath (fun item subject => subject ∈ sources item) object object)
    (sourceActual : ∀ item subject, subject ∈ sources item → actual item → actual subject)
    (pool : List Object) {item : Object}
    (coverage : ∀ subject, (item = subject ∨
      SupportPath (fun first later => later ∈ sources first) item subject) → subject ∈ pool)
    (existsNow : actual item) :
    ∃ basis, actual basis ∧ sources basis = [] ∧
      (item = basis ∨ SupportPath (fun first later => later ∈ sources first) item basis) := by
  suffices finite : ∀ budget (remaining : List Object) (current : Object),
      remaining.length = budget →
      (∀ subject, (current = subject ∨
        SupportPath (fun first later => later ∈ sources first) current subject) →
        subject ∈ remaining) →
      actual current →
      ∃ basis, actual basis ∧ sources basis = [] ∧
        (current = basis ∨ SupportPath (fun first later => later ∈ sources first) current basis) by
    exact finite pool.length pool item rfl coverage existsNow
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget smaller =>
    intro remaining current size includes actualCurrent
    cases listing : sources current with
    | nil => exact ⟨current, actualCurrent, listing, Or.inl rfl⟩
    | cons first rest =>
      have edge : first ∈ sources current := by
        rw [listing]
        exact List.mem_cons_self
      have currentPresent := includes current (Or.inl rfl)
      have shorter : (removeVisited current remaining).length < budget := by
        exact size ▸ removeVisited_has_fewer_candidates currentPresent
      have preserves : ∀ subject, (first = subject ∨
          SupportPath (fun first later => later ∈ sources first) first subject) →
          subject ∈ removeVisited current remaining := by
        intro subject reachable
        have path : SupportPath (fun first later => later ∈ sources first) current subject := by
          rcases reachable with same | through
          · subst subject
            exact .direct edge
          · exact .extend edge through
        have different : subject ≠ current := by
          intro same
          subst subject
          exact acyclic current path
        exact removeVisited_keeps_other_candidates different (includes subject (Or.inr path))
      obtain ⟨basis, actualBasis, firstSources, reaches⟩ :=
        smaller _ shorter _ first rfl preserves (sourceActual current first edge actualCurrent)
      refine ⟨basis, actualBasis, firstSources, Or.inr ?_⟩
      rcases reaches with same | through
      · subst basis
        exact .direct edge
      · exact .extend edge through

/-- An external attribution can be recovered from the chosen reading data
exactly when its truth is invariant under changes that preserve those data. -/
theorem recoverable_from_data_iff_invariant {State Data : Type}
    (observe : State → Data) (holds : State → Prop) :
    (∃ verdict : Data → Prop, ∀ state, verdict (observe state) ↔ holds state) ↔
      (∀ first second, observe first = observe second → (holds first ↔ holds second)) := by
  constructor
  · rintro ⟨verdict, fit⟩ first second same
    exact (fit first).symm.trans ((same ▸ Iff.rfl :
      verdict (observe first) ↔ verdict (observe second)).trans (fit second))
  · intro invariant
    refine ⟨fun data => ∃ state, observe state = data ∧ holds state, fun state => ⟨?_, ?_⟩⟩
    · rintro ⟨other, same, truth⟩
      exact (invariant other state same).mp truth
    · intro truth
      exact ⟨state, rfl, truth⟩

-- ق١١
theorem existence_excluded_when_the_chosen_constraint_is_existence {actual constraint : Prop}
    (sameRespect : actual → constraint) (excluding : ¬ constraint) :
    ¬ actual :=
  fun obtains => excluding (sameRespect obtains)

theorem excluding_another_constraint_can_preserve_actual_existence :
    ∃ (actual constraint : Prop), actual ∧ ¬ constraint :=
  ⟨True, False, True.intro, id⟩

theorem act_of_abstraction_does_not_decide_external_existence :
    ∃ (considered : Bool → Prop) (existsExternally : Bool → Prop),
      (∀ state, considered state) ∧ existsExternally true ∧ ¬ existsExternally false :=
  ⟨fun _ => True, fun state => state = true, fun _ => True.intro, rfl, by decide⟩

#print axioms finite_acyclic_actual_support_reaches_basis
#print axioms recoverable_from_data_iff_invariant
#print axioms existence_excluded_when_the_chosen_constraint_is_existence
#print axioms excluding_another_constraint_can_preserve_actual_existence
#print axioms act_of_abstraction_does_not_decide_external_existence

end WaslFasl.ChapterOneEarlyPropositions
namespace WaslFasl.ChapterOneLaterPropositions

-- ق١٢
theorem actual_qualified_subject_has_a_respect {Subject Respect : Type}
    (qualifies manifests : Subject → Respect → Prop) (subject : Subject)
    (actualWithQualification : ∃ respect, qualifies subject respect ∧ manifests subject respect)
    (denial : ∀ respect, qualifies subject respect → ¬ manifests subject respect) : False := by
  obtain ⟨respect, qualification, actual⟩ := actualWithQualification
  exact denial respect qualification actual

theorem obtaining_of_a_relation_does_not_make_its_source_dependent_on_its_term :
    ∃ source term obtains : Bool → Prop,
      (∀ state, obtains state ↔ source state ∧ term state) ∧
      (∀ state, term state → source state) ∧
      (∃ state, source state ∧ ¬ term state) := by
  refine ⟨fun _ => True, fun state => state = true, fun state => state = true, ?_, ?_, ?_⟩
  · exact fun _ => ⟨fun term => ⟨True.intro, term⟩, And.right⟩
  · exact fun _ _ => True.intro
  · exact ⟨false, True.intro, Bool.noConfusion⟩

-- ق١٣
theorem conception_can_depend_on_content_while_truth_is_invariant :
    ∃ content formed actual : Bool → Prop,
      (∀ state, formed state → content state) ∧
      (∀ state, actual state) ∧ formed true ∧ ¬ content false := by
  exact ⟨fun b => b = true, fun b => b = true, fun _ => True,
    fun _ => id, fun _ => True.intro, rfl, Bool.noConfusion⟩

-- ق١٤
theorem absolute_absence_has_neither_a_bearer_nor_a_power
    {Respect : Type} {holds : Respect → Prop} {bearer power : Prop}
    (absolute : ∀ respect, ¬ holds respect)
    (bearerNeeds : bearer → ∃ respect, holds respect)
    (powerNeeds : power → ∃ respect, holds respect) : ¬ bearer ∧ ¬ power := by
  constructor
  · intro b
    obtain ⟨r, h⟩ := bearerNeeds b
    exact absolute r h
  · intro p
    obtain ⟨r, h⟩ := powerNeeds p
    exact absolute r h

theorem privation_and_a_positive_feature_can_hold_of_the_same_subject :
    ∃ (subject : Bool) (absentFeature presentFeature : Bool → Prop),
      ¬ absentFeature subject ∧ presentFeature subject :=
  ⟨true, fun _ => False, fun _ => True, id, True.intro⟩

-- ق١٥
theorem inherence_supplies_its_own_bearer {Subject : Type}
    {inheres : Subject → Prop} (asAccident : ∃ subject, inheres subject)
    (withoutBearer : ∀ subject, ¬ inheres subject) : False := by
  obtain ⟨subject, actual⟩ := asAccident
  exact withoutBearer subject actual

theorem truth_of_predication_does_not_entail_inherence :
    ∃ (holds inheres : Unit → Prop), holds () ∧ ¬ (∃ subject, inheres subject) :=
  ⟨fun _ => True, fun _ => False, True.intro, fun ⟨_, impossible⟩ => impossible⟩

-- ق١٦
theorem appearance_for_another_presupposes_a_link
    {Appearance Manifestation Link : Type} (relates : Link → Appearance → Manifestation → Prop)
    {appearance : Appearance} {manifestation : Manifestation}
    (directed : ∃ link, relates link appearance manifestation)
    (noRelation : ∀ link, ¬ relates link appearance manifestation) : False := by
  obtain ⟨link, obtains⟩ := directed
  exact noRelation link obtains

theorem a_setting_can_connect_disjoint_kinds :
    ∃ link sharedKind : Bool → Bool → Prop,
      link false true ∧ ¬ sharedKind false true :=
  ⟨fun first second => first = false ∧ second = true, Eq, ⟨rfl, rfl⟩, Bool.noConfusion⟩

-- ق١٧
theorem a_contradictory_pair_has_the_same_content
    {Content : Type} (positive negative : Content → Prop)
    (pair : ∃ content, positive content ∧ negative content)
    (noCommonContent : ∀ content, positive content → ¬ negative content) : False := by
  obtain ⟨content, affirmed, denied⟩ := pair
  exact noCommonContent content affirmed denied

theorem fixed_content_alone_provides_neither_exclusivity_nor_exhaustivity :
    (∃ positive negative : Bool → Prop, positive true ∧ negative true) ∧
    (∃ positive negative : Bool → Prop, ¬ positive true ∧ ¬ negative true) :=
  ⟨⟨fun _ => True, fun _ => True, True.intro, True.intro⟩,
   ⟨fun _ => False, fun _ => False, id, id⟩⟩

-- ق١٨
theorem denial_of_both_poles_is_impossible {p : Prop} : ¬ ((¬ p) ∧ (¬ ¬ p)) :=
  fun ⟨negative, deniesNegative⟩ => deniesNegative negative

theorem repeal_of_the_negative_recovers_the_positive {p : Prop}
    (exhaustive : p ∨ ¬ p) (deniesNegative : ¬ ¬ p) : p :=
  exhaustive.elim id (fun negative => False.elim (deniesNegative negative))

theorem general_recovery_iff_general_exhaustivity :
    (∀ p : Prop, ¬ ¬ p → p) ↔ (∀ p : Prop, p ∨ ¬ p) := by
  constructor
  · intro recovery p
    exact recovery (p ∨ ¬ p) (fun excludes => excludes (Or.inr (fun p => excludes (Or.inl p))))
  · exact fun exhaustive p => repeal_of_the_negative_recovers_the_positive (exhaustive p)

open WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes.ThreeValue in
theorem same_content_and_noncontradiction_do_not_validate_recovery :
    let p := Value.middle
    (∀ value, meet value (neg value) = Value.bottom) ∧
      neg (neg p) = Value.top ∧
      join p (neg p) ≠ Value.top ∧
      implies (neg (neg p)) p ≠ Value.top :=
  by
    refine And.intro (fun value => (noncontradiction value).1) ?_
    refine And.intro rfl ?_
    exact And.intro (fun equality => nomatch equality) (fun equality => nomatch equality)

theorem lack_of_a_negative_proof_is_not_double_negation :
    ∃ negativeProof p : Prop, (negativeProof → ¬ p) ∧ ¬ negativeProof ∧ ¬ (¬ ¬ p) :=
  ⟨False, False, False.elim, id, fun deletes => deletes id⟩

-- ق١٩
theorem applies_condition_and_excludes_its_removal {condition conditioned : Prop}
    (dependence : conditioned → condition) (obtains : conditioned)
    (removed : ¬ condition) : False :=
  removed (dependence obtains)

theorem priority_by_dependence_allows_simultaneity :
    ∃ (condition conditioned : Nat → Prop) (instant : Nat),
      (∀ t, conditioned t → condition t) ∧
      conditioned instant ∧ condition instant ∧
      ¬ (∃ earlier, earlier < instant ∧ condition earlier) :=
  ⟨fun t => t = 0, fun t => t = 0, 0, fun _ => id, rfl, rfl,
    fun ⟨_, earlier, _⟩ => Nat.not_lt_zero _ earlier⟩

-- ق٢٠
theorem necessity_allows_both_strictness_and_equivalence :
    (∃ p q : Prop, (q → p) ∧ ¬ (p → q)) ∧
    (∃ p q : Prop, (q → p) ∧ (p → q) ∧ p) :=
  ⟨⟨True, False, False.elim, fun reverse => reverse True.intro⟩,
   ⟨True, True, id, id, True.intro⟩⟩

theorem restriction_of_a_relation_requires_its_bound_term {linked term : Prop}
    (linkRequiresTerm : linked → term) (removed : ¬ term) : ¬ linked :=
  fun linked => removed (linkRequiresTerm linked)

#print axioms actual_qualified_subject_has_a_respect
#print axioms obtaining_of_a_relation_does_not_make_its_source_dependent_on_its_term
#print axioms conception_can_depend_on_content_while_truth_is_invariant
#print axioms absolute_absence_has_neither_a_bearer_nor_a_power
#print axioms privation_and_a_positive_feature_can_hold_of_the_same_subject
#print axioms inherence_supplies_its_own_bearer
#print axioms truth_of_predication_does_not_entail_inherence
#print axioms appearance_for_another_presupposes_a_link
#print axioms a_setting_can_connect_disjoint_kinds
#print axioms a_contradictory_pair_has_the_same_content
#print axioms fixed_content_alone_provides_neither_exclusivity_nor_exhaustivity
#print axioms denial_of_both_poles_is_impossible
#print axioms repeal_of_the_negative_recovers_the_positive
#print axioms general_recovery_iff_general_exhaustivity
#print axioms same_content_and_noncontradiction_do_not_validate_recovery
#print axioms lack_of_a_negative_proof_is_not_double_negation
#print axioms applies_condition_and_excludes_its_removal
#print axioms priority_by_dependence_allows_simultaneity
#print axioms necessity_allows_both_strictness_and_equivalence
#print axioms restriction_of_a_relation_requires_its_bound_term

end WaslFasl.ChapterOneLaterPropositions

namespace WaslFasl.ChapterOneClosing

-- إعادة مقابلة التعريف ١٢ وق١٩ وق٢٠
theorem impossibility_of_separation_yields_double_negated_condition
    {condition conditioned : Prop}
    (noSeparation : ¬ (conditioned ∧ ¬ condition)) (occurs : conditioned) :
    ¬ ¬ condition :=
  fun removed => noSeparation ⟨occurs, removed⟩

theorem known_stability_recovers_condition_from_impossibility
    {condition conditioned : Prop}
    (stable : ¬ ¬ condition → condition)
    (noSeparation : ¬ (conditioned ∧ ¬ condition)) (occurs : conditioned) :
    condition :=
  stable (impossibility_of_separation_yields_double_negated_condition noSeparation occurs)

-- ق٢١
def MerelyPotential (ready actual : Prop) : Prop := ready ∧ ¬ actual

theorem actual_excludes_merely_potential_in_same_respect {ready actual : Prop}
    (occurs : actual) (onlyPotential : MerelyPotential ready actual) : False :=
  onlyPotential.2 occurs

theorem actual_agent_can_retain_capacity_for_a_distinct_act :
    ∃ ready actual : Bool → Prop,
      (∀ action, ready action) ∧ actual true ∧ MerelyPotential (ready false) (actual false) := by
  exact ⟨fun _ => True, fun act => act = true, fun _ => True.intro,
    rfl, True.intro, Bool.noConfusion⟩

theorem missing_necessary_part_excludes_total_occurrence {event part : Prop}
    (necessary : event → part) (missing : ¬ part) : ¬ event :=
  fun occurs => missing (necessary occurs)

-- ق٢٢ والقسم الأول من ق٢٣
theorem present_actuality_excludes_its_own_denial
    {World : Type} (actual : World → Prop) (world : World)
    (holds : actual world) (denied : ¬ actual world) : False :=
  denied holds

theorem reference_and_truth_of_negation_coexist_without_actuality :
    ∃ (represented actual : Bool → Prop),
      (∀ world, represented world) ∧ actual true ∧ ¬ actual false :=
  ⟨fun _ => True, fun world => world = true, fun _ => True.intro, rfl, Bool.noConfusion⟩

theorem reflexive_exclusion_does_not_entail_a_necessary_witness :
    ∃ (actual : Bool → Unit → Prop),
      (∀ w x, actual w x → ¬ (¬ actual w x)) ∧
      (∃ x, actual true x) ∧
      ¬ (∃ x, ∀ w, actual w x) := by
  refine ⟨fun w _ => w = true, fun _ _ truth denial => denial truth, ⟨(), rfl⟩, ?_⟩
  intro ⟨x, necessary⟩
  exact Bool.noConfusion (necessary false)

-- ق٢٣، القسم الثاني
theorem compose_a_rule_with_an_independently_obtained_subject {Subject : Type}
    {basis result : Subject → Prop}
    (witness : ∃ s, basis s) (bridge : ∀ s, basis s → result s) : ∃ s, result s := by
  obtain ⟨s, derived⟩ := witness
  exact ⟨s, bridge s derived⟩

theorem strictly_earlier_link_transmits_a_universal_fact
    {World Subject : Type} {available : World → Subject → Prop}
    {source : Subject → Subject → Prop}
    (transmits : ∀ w a b, source a b → available w a → available w b)
    (covers : ∃ a, (∀ w, available w a) ∧ ∃ b, source a b) :
    ∃ b, ∀ w, available w b := by
  obtain ⟨a, admitted, b, link⟩ := covers
  exact ⟨b, fun w => transmits w a b link (admitted w)⟩

-- ق٢٣، الأقسام الثالث إلى الخامس
inductive Subject where
  | foundation
  | dependent

def ExistsAt (world : Bool) : Subject → Prop
  | .foundation => True
  | .dependent => world = true

inductive StrictGround : Subject → Subject → Prop where
  | foundation_for_dependent : StrictGround .foundation .dependent

def ConcreteAct (item : Subject) : Subject := item

/-- Necessity over the fixed Bool resource domain together with absence of
    a represented constitutive ground. Relating this domain and relation to
    the full book semantics is a separate model-adequacy obligation. -/
def HoldsByItself (item : Subject) : Prop :=
  (∀ world, ExistsAt world item) ∧ ¬ (∃ cause, StrictGround cause item)

theorem distinct_descriptions_can_denote_one_subject :
    ∃ (denotes : Bool → Subject), false ≠ true ∧ denotes false = denotes true :=
  ⟨fun _ => .foundation, Bool.noConfusion, rfl⟩

theorem a_single_world_cannot_establish_necessity_or_grounding :
    ExistsAt true .dependent ∧ ¬ HoldsByItself .dependent := by
  constructor
  · rfl
  · intro intrinsic
    exact Bool.noConfusion (intrinsic.1 false)

theorem ranked_model_has_an_intrinsic_subject_and_concrete_identity :
    HoldsByItself .foundation ∧
    ConcreteAct .foundation = .foundation ∧
    StrictGround .foundation .dependent ∧
    (∀ a b, StrictGround a b → ¬ StrictGround b a) := by
  refine ⟨⟨fun _ => True.intro, ?_⟩, rfl, .foundation_for_dependent, ?_⟩
  · intro ⟨source, isSource⟩
    cases isSource
  · intro a b grounding reverse
    cases grounding
    cases reverse

private theorem strict_ground_has_designated_source {a b : Subject}
    (edge : StrictGround a b) : a = .foundation := by
  cases edge
  rfl

private theorem strict_ground_has_designated_target {a b : Subject}
    (edge : StrictGround a b) : b = .dependent := by
  cases edge
  rfl

theorem ranked_model_admits_no_infinite_chain_from_any_subject :
    ¬ (∃ chain : Nat → Subject, ∀ n, StrictGround (chain (n+1)) (chain n)) := by
  intro ⟨chain, each⟩
  have first : chain 1 = Subject.foundation := strict_ground_has_designated_source (each 0)
  have second : chain 1 = Subject.dependent := strict_ground_has_designated_target (each 1)
  exact Subject.noConfusion (first.symm.trans second)

theorem external_constitutive_dependence_refutes_intrinsic_status
    {item source : Subject} (intrinsic : HoldsByItself item)
    (external : StrictGround source item) : False :=
  intrinsic.2 ⟨source, external⟩

-- ق٢٤، برهان العنوان
theorem stable_conception_allows_variation_in_realization :
    ∃ (content : Bool → Unit) (instantiates : Bool → Prop),
      content false = content true ∧ instantiates true ∧ ¬ instantiates false :=
  ⟨fun _ => (), fun world => world = true, rfl, rfl, Bool.noConfusion⟩

theorem invariant_truth_follows_from_verdict_invariant_in_the_data
    {World Data : Type} (data : World → Data) (actual : World → Prop)
    (condition : ∀ w v, data w = data v → (actual w ↔ actual v))
    {w v : World} (equallyTaken : data w = data v) (holds : actual w) : actual v :=
  (condition w v equallyTaken).mp holds

theorem rigid_conception_and_constant_existence_are_compatible :
    ∃ (content : Bool → Unit) (actual : Bool → Prop),
      content false = content true ∧ (∀ world, actual world) :=
  ⟨fun _ => (), fun _ => True, rfl, fun _ => True.intro⟩

-- ق٢٤، الملحق
theorem reciprocal_constitution_violates_a_strict_rank
    {Subject : Type} (rank : Subject → Nat) {condition exercise : Subject}
    (exercisesCondition : rank condition < rank exercise)
    (makesCondition : rank exercise < rank condition) : False :=
  (Nat.lt_asymm exercisesCondition) makesCondition

theorem dependence_of_a_verdict_on_exercise_need_not_cycle :
    ∃ condition exercise verdict : Nat,
      condition < exercise ∧ exercise < verdict ∧ ¬ exercise < condition :=
  ⟨0, 1, 2, Nat.zero_lt_succ 0, Nat.succ_lt_succ (Nat.zero_lt_succ 0),
    Nat.not_lt_zero 1⟩

theorem mutual_evidence_is_compatible_with_different_constitutive_ranks :
    ∃ (evidence : Bool → Bool → Prop) (rank : Bool → Nat),
      evidence true false ∧ evidence false true ∧ rank false < rank true :=
  ⟨fun _ _ => True, fun bit => if bit then 1 else 0, True.intro, True.intro, Nat.zero_lt_succ 0⟩

#print axioms impossibility_of_separation_yields_double_negated_condition
#print axioms known_stability_recovers_condition_from_impossibility
#print axioms actual_excludes_merely_potential_in_same_respect
#print axioms actual_agent_can_retain_capacity_for_a_distinct_act
#print axioms missing_necessary_part_excludes_total_occurrence
#print axioms present_actuality_excludes_its_own_denial
#print axioms reference_and_truth_of_negation_coexist_without_actuality
#print axioms reflexive_exclusion_does_not_entail_a_necessary_witness
#print axioms compose_a_rule_with_an_independently_obtained_subject
#print axioms strictly_earlier_link_transmits_a_universal_fact
#print axioms distinct_descriptions_can_denote_one_subject
#print axioms a_single_world_cannot_establish_necessity_or_grounding
#print axioms ranked_model_has_an_intrinsic_subject_and_concrete_identity
#print axioms ranked_model_admits_no_infinite_chain_from_any_subject
#print axioms external_constitutive_dependence_refutes_intrinsic_status
#print axioms stable_conception_allows_variation_in_realization
#print axioms invariant_truth_follows_from_verdict_invariant_in_the_data
#print axioms rigid_conception_and_constant_existence_are_compatible
#print axioms reciprocal_constitution_violates_a_strict_rank
#print axioms dependence_of_a_verdict_on_exercise_need_not_cycle
#print axioms mutual_evidence_is_compatible_with_different_constitutive_ranks

end WaslFasl.ChapterOneClosing

namespace WaslFasl.PropositionTwentyThreeRepair

/-- Sufficiency is tested at each admissible world for the very same effect. -/
theorem contingent_effect_refutes_invariant_unqualified_sufficiency
    {World : Type} {cause effect : World → Prop} {missingWorld : World}
    (causeNecessary : ∀ world, cause world)
    (effectAbsent : ¬ effect missingWorld)
    (sameSufficiency : ∀ world, cause world → effect world) : False :=
  effectAbsent (sameSufficiency missingWorld (causeNecessary missingWorld))

/-- The failed effect identifies the loss of completeness of the given cause
    at that world, even when the cause's existence is preserved there. -/
theorem absent_effect_excludes_completeness_at_that_world
    {cause complete effect : Prop} (causePresent : cause)
    (requiresEffect : cause → complete → effect) (effectAbsent : ¬ effect) :
    ¬ complete :=
  fun completed => effectAbsent (requiresEffect causePresent completed)

open ChapterOneClosing in
theorem conditional_activation_preserves_intrinsic_foundation_and_contingent_effect :
    let ready : Bool → Prop := fun world => world = true
    HoldsByItself Subject.foundation ∧
      (∀ world, ExistsAt world Subject.dependent ↔
        ExistsAt world Subject.foundation ∧ ready world) ∧
      ExistsAt true Subject.dependent ∧ ¬ ExistsAt false Subject.dependent := by
  refine ⟨ranked_model_has_an_intrinsic_subject_and_concrete_identity.1, ?_, rfl,
    Bool.noConfusion⟩
  exact fun _ => ⟨fun h => ⟨True.intro, h⟩, And.right⟩

open ChapterOneClosing in
theorem contingent_effect_coexists_with_invariant_subject :
    (∀ world, ∃ item, ExistsAt world item) ∧
    (∃ item, HoldsByItself item ∧
      ∃ effect, StrictGround item effect ∧ ExistsAt true effect ∧ ¬ ExistsAt false effect) :=
  ⟨fun _ => ⟨.foundation, True.intro⟩, .foundation,
    ranked_model_has_an_intrinsic_subject_and_concrete_identity.1,
    .dependent, .foundation_for_dependent, rfl, Bool.noConfusion⟩

/-- Actuality in the designated world, even with global nonemptiness, does
    not force a constant bearer across those worlds. -/
theorem worldwise_nonemptiness_allows_no_necessary_individual :
    ∃ present : Bool → Bool → Prop,
      (∀ world, ∃ item, present world item) ∧
      (∀ item, ∃ world, ¬ present world item) := by
  refine ⟨Eq, fun world => ⟨world, rfl⟩, ?_⟩
  intro item
  cases item with
  | false => exact ⟨true, Bool.noConfusion⟩
  | true => exact ⟨false, Bool.noConfusion⟩

open ChapterOneClosing in
theorem truthmaker_of_a_fact_can_precede_recognition_of_that_fact :
    let recognizes : Bool → Prop := fun state => state = true
    (∀ state, recognizes state → HoldsByItself Subject.foundation) ∧
    (∃ state, HoldsByItself Subject.foundation ∧ ¬ recognizes state) := by
  let intrinsic := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  exact ⟨fun _ _ => intrinsic, false, intrinsic, Bool.noConfusion⟩

open PreliminariesTwoAudit in
theorem joint_effect_derivation_from_invariant_grounds_yields_invariant_effect
    {World Node Rule : Type} {actual : World → Node → Prop} {ground : Node → Prop}
    {source : Rule → Node → Prop} {target : Rule → Node} {effect : Node}
    (produced : JointDerivation ground source target effect)
    (invariantGround : ∀ node, ground node → ∀ world, actual world node)
    (sufficesAtEachWorld : ∀ world rule,
      (∀ input, source rule input → actual world input) → actual world (target rule)) :
    ∀ world, actual world effect := by
  intro world
  induction produced with
  | grounded basis => exact invariantGround _ basis world
  | transferred rule _ incoming => exact sufficesAtEachWorld world rule incoming

/-- A well-founded explanation by actual, jointly sufficient inputs
    cannot cover every difference between two worlds while allowing a difference. -/
theorem a_difference_refutes_exhaustive_well_founded_sufficient_explanation
    {Fact : Type} {earlier : Fact → Fact → Prop} (wellFounded : WellFounded earlier)
    {actual alternate : Fact → Prop} {effect : Fact}
    (decideAlternate : DecidablePred alternate)
    (actualEffect : actual effect) (absentEffect : ¬ alternate effect) :
    ¬ (∀ fact, actual fact → ¬ alternate fact →
      ∃ input : Fact → Prop,
        (∀ premise, input premise → earlier premise fact ∧ actual premise) ∧
        ((∀ premise, input premise → alternate premise) → alternate fact)) := by
  intro explains
  have noDifference : ∀ fact, actual fact → ¬ alternate fact → False := by
    intro fact
    induction fact using wellFounded.induction with
    | h fact earlierNoDifference =>
      intro present absent
      obtain ⟨input, earlierPresent, sufficient⟩ := explains fact present absent
      apply absent
      apply sufficient
      intro premise belongs
      obtain ⟨precedes, real⟩ := earlierPresent premise belongs
      cases decideAlternate premise with
      | isTrue holds => exact holds
      | isFalse missing => exact False.elim (earlierNoDifference premise precedes real missing)
  exact noDifference effect actualEffect absentEffect

open ChapterOneClosing in
theorem varying_exercise_needs_no_third_subject_of_grounding :
    ∃ exercises : Bool → Subject → Prop,
      HoldsByItself .foundation ∧
      (∀ world item, exercises world item → item = .foundation ∧ ExistsAt world item) ∧
      (∀ world, ExistsAt world .dependent ↔ exercises world .foundation) ∧
      (∀ world item, ExistsAt world item → item ≠ .foundation →
        StrictGround .foundation item) ∧
      exercises true .foundation ∧ ¬ exercises false .foundation := by
  refine ⟨fun world item => world = true ∧ item = .foundation,
    ranked_model_has_an_intrinsic_subject_and_concrete_identity.1, ?_, ?_, ?_,
    ⟨rfl, rfl⟩, fun inactive => Bool.noConfusion inactive.1⟩
  · intro world item h
    refine ⟨h.2, ?_⟩
    rw [h.2]
    exact True.intro
  · intro world
    exact ⟨fun occurs => ⟨occurs, rfl⟩, And.left⟩
  · intro world item _ other
    cases item with
    | foundation => exact False.elim (other rfl)
    | dependent => exact .foundation_for_dependent

theorem sufficient_exercise_must_vary_when_its_effect_varies
    {World : Type} {existsAsSource exercise effect : World → Prop}
    {first second : World} (sourceSecond : existsAsSource second)
    (law : ∀ world, effect world ↔ existsAsSource world ∧ exercise world)
    (occurs : effect first) (absent : ¬ effect second) :
    exercise first ∧ ¬ exercise second :=
  ⟨((law first).mp occurs).2, fun active => absent ((law second).mpr ⟨sourceSecond, active⟩)⟩

#print axioms varying_exercise_needs_no_third_subject_of_grounding
#print axioms sufficient_exercise_must_vary_when_its_effect_varies
#print axioms a_difference_refutes_exhaustive_well_founded_sufficient_explanation
/-- A single omission and closure under swapping individual realizers
    suffice to omit each individual in some admissible world. -/
theorem transposition_closure_propagates_one_omission
    {World Subject : Type} {present : World → Subject → Prop}
    (omission : ∃ world item, ¬ present world item)
    (canTranspose : ∀ world a b, ∃ swapped,
      (present swapped a ↔ present world b) ∧
      (present swapped b ↔ present world a)) :
    ∀ item, ∃ world, ¬ present world item := by
  obtain ⟨base, missing, absent⟩ := omission
  intro item
  obtain ⟨swapped, first, _⟩ := canTranspose base item missing
  exact ⟨swapped, fun occurs => absent (first.mp occurs)⟩

/-- Nonempty worlds and an omitted individual can coexist with a fixed bearer.
    In this model a transposition would have to omit the fixed bearer. -/
theorem nonemptiness_and_omission_do_not_force_transposition_closure :
    ∃ present : Bool → Bool → Prop,
      (∀ world, ∃ item, present world item) ∧
      (∃ world item, ¬ present world item) ∧
      (∃ item, ∀ world, present world item) ∧
      ¬ (∀ world a b, ∃ swapped,
        (present swapped a ↔ present world b) ∧
        (present swapped b ↔ present world a)) := by
  refine ⟨fun _ item => item = true, fun _ => ⟨true, rfl⟩,
    ⟨true, false, Bool.noConfusion⟩, ⟨true, fun _ => rfl⟩, ?_⟩
  intro closed
  obtain ⟨_, swapped, _⟩ := closed true true false
  exact Bool.noConfusion (swapped.mp rfl)

#print axioms transposition_closure_propagates_one_omission
#print axioms nonemptiness_and_omission_do_not_force_transposition_closure
#print axioms contingent_effect_refutes_invariant_unqualified_sufficiency
#print axioms absent_effect_excludes_completeness_at_that_world
#print axioms conditional_activation_preserves_intrinsic_foundation_and_contingent_effect
#print axioms contingent_effect_coexists_with_invariant_subject
#print axioms worldwise_nonemptiness_allows_no_necessary_individual
#print axioms truthmaker_of_a_fact_can_precede_recognition_of_that_fact
#print axioms joint_effect_derivation_from_invariant_grounds_yields_invariant_effect

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PreliminariesTwoAudit

/-- An induction over all relevant transfers reconstructs the complete joint
    derivation, including every input of a rule selected at a given node. -/
theorem well_founded_transfer_reconstructs_joint_derivation
    {Node Rule : Type} {right ground : Node → Prop} {source : Rule → Node → Prop}
    {target : Rule → Node} (ranked : WellFounded (JointLink source target))
    (explained : ∀ node, right node →
      ground node ∨ ∃ rule, target rule = node ∧ (∀ input, source rule input → right input))
    (node : Node) (actual : right node) : JointDerivation ground source target node := by
  induction node using ranked.induction with
  | h node earlier =>
    rcases explained node actual with basis | ⟨rule, arrives, allInputs⟩
    · exact .grounded basis
    · subst node
      exact .transferred rule (fun input supports =>
        earlier input ⟨rule, supports, rfl⟩ (allInputs input supports))

theorem well_founded_actual_right_has_reaching_nontransferred_right
    {Node Rule : Type} {right : Node → Prop} {source : Rule → Node → Prop}
    {target : Rule → Node} (ranked : WellFounded (JointLink source target))
    (explained : ∀ node, right node →
      (∀ input, ¬ JointLink source target input node) ∨
        ∃ rule, target rule = node ∧ (∀ input, source rule input → right input))
    (nonemptyRule : ∀ rule, ∃ input, source rule input)
    (node : Node) (actual : right node) :
    ∃ basis, NonTransferredRight (JointLink source target) right basis ∧
      Reaches (JointLink source target) basis node := by
  have proof : JointDerivation (NonTransferredRight (JointLink source target) right)
      source target node := by
    apply well_founded_transfer_reconstructs_joint_derivation ranked _ node actual
    intro item holds
    rcases explained item holds with independent | via
    · exact Or.inl ⟨holds, independent⟩
    · exact Or.inr via
  exact joint_consequence_has_reaching_ground nonemptyRule
    (joint_consequence_iff_derivation.mpr proof)

#print axioms well_founded_transfer_reconstructs_joint_derivation
#print axioms well_founded_actual_right_has_reaching_nontransferred_right

end WaslFasl.PreliminariesTwoAudit

namespace WaslFasl.LocalProofClosure

theorem a_refuted_branch_leaves_the_other {p q : Prop}
    (split : p ∨ q) (excluded : ¬ q) : p :=
  split.elim id (fun other => False.elim (excluded other))

theorem denying_any_declared_effect_does_not_supply_all_effects :
    ∃ factual legal transfer : Prop,
      ¬ (¬ factual ∧ ¬ legal ∧ ¬ transfer) ∧ ¬ (factual ∧ legal ∧ transfer) :=
  ⟨True, False, False, fun none => none.1 True.intro, fun all => all.2.1⟩

theorem a_named_instance_does_not_force_a_rule :
    ∃ p : Bool → Prop, p true ∧ ¬ (∀ item, p item) :=
  ⟨fun item => item = true, rfl, fun all => Bool.noConfusion (all false)⟩

theorem negated_sufficiency_is_certified_by_a_witness {State : Type}
    {basis result : State → Prop} {state : State}
    (basisHolds : basis state) (resultFails : ¬ result state) :
    ¬ (∀ test, basis test → result test) :=
  fun bridge => resultFails (bridge state basisHolds)

theorem retaining_part_of_an_input_can_lose_the_value :
    ∃ f : Bool × Bool → Bool,
      (true, true).1 = (true, false).1 ∧ f (true, true) ≠ f (true, false) :=
  ⟨Prod.snd, rfl, Bool.noConfusion⟩

theorem different_predicate_constraints_can_have_different_truth_values :
    ∃ base added : Bool → Prop,
      base true ∧ ¬ (base true ∧ added true) :=
  ⟨fun _ => True, fun _ => False, True.intro, fun stronger => stronger.2⟩

theorem absence_of_composition_and_external_ground_does_not_force_necessity :
    ∃ actual composed grounded : Bool → Prop,
      actual true ∧ (∀ world, ¬ composed world ∧ ¬ grounded world) ∧
      ¬ (∀ world, actual world) :=
  ⟨fun world => world = true, fun _ => False, fun _ => False,
    rfl, fun _ => ⟨id, id⟩, fun all => Bool.noConfusion (all false)⟩

#print axioms a_refuted_branch_leaves_the_other
#print axioms denying_any_declared_effect_does_not_supply_all_effects
#print axioms a_named_instance_does_not_force_a_rule
#print axioms negated_sufficiency_is_certified_by_a_witness
#print axioms retaining_part_of_an_input_can_lose_the_value
#print axioms different_predicate_constraints_can_have_different_truth_values
#print axioms absence_of_composition_and_external_ground_does_not_force_necessity

end WaslFasl.LocalProofClosure

namespace WaslFasl.EarlyConnections

-- The applicability of a condition and the license obtained on one occasion
-- may occupy different positions in the same order of dependence.
theorem actual_exercise_can_condition_the_judgment_without_conditioning_its_rule :
    ∃ rule exercise judgment : Nat,
      rule < exercise ∧ exercise < judgment ∧ ¬ exercise < rule :=
  ChapterOneClosing.dependence_of_a_verdict_on_exercise_need_not_cycle

theorem a_fixed_intuition_does_not_settle_an_extra_geometric_law :
    ∃ pureSpace parallelLaw : Bool → Prop,
      (∀ model, pureSpace model) ∧ parallelLaw true ∧ ¬ parallelLaw false :=
  ⟨fun _ => True, fun model => model = true, fun _ => True.intro, rfl, Bool.noConfusion⟩

theorem a_common_geometric_law_can_yield_a_fact_about_a_construction
    {Configuration : Type} {permitted property : Configuration → Prop}
    (law : ∀ construction, permitted construction → property construction)
    (specimen : ∃ construction, permitted construction) :
    ∃ construction, property construction := by
  obtain ⟨construction, legal⟩ := specimen
  exact ⟨construction, law construction legal⟩

-- A common role supplies individual determinations, with no requirement
-- that one token perform the role in every domain.
theorem each_domain_can_have_a_determinate_condition_without_sharing_one :
    ∃ determines : Bool → Bool → Prop,
      (∀ domain, ∃ condition, determines domain condition) ∧
      ¬ (∃ condition, ∀ domain, determines domain condition) := by
  refine ⟨Eq, fun domain => ⟨domain, rfl⟩, ?_⟩
  intro ⟨condition, universal⟩
  exact Bool.noConfusion ((universal false).trans (universal true).symm)

theorem an_exercised_determination_refutes_denial_of_every_determining_condition
    {Report Condition : Type} {determines : Report → Condition → Prop}
    {report : Report} (used : ∃ condition, determines report condition)
    (denial : ∀ (other : Report) (condition : Condition), ¬ determines other condition) :
    False := by
  obtain ⟨condition, works⟩ := used
  exact denial report condition works

theorem a_rule_and_its_exercise_can_be_jointly_present_with_distinct_roles :
    ∃ rank time : Bool → Nat,
      rank false < rank true ∧ time false = time true :=
  ⟨fun exercise => if exercise then 1 else 0, fun _ => 0, Nat.zero_lt_succ 0, rfl⟩

theorem changing_determinations_can_preserve_a_transition_rule :
    ∃ stage : Bool → Bool,
      stage false ≠ stage true ∧ stage true = !(stage false) :=
  ⟨id, Bool.noConfusion, rfl⟩

-- Occurrence of a cognitional act is distinguished from identity of its referent.
theorem identity_transports_the_very_constitutive_property
    {Subject : Type} {constituted : Subject → Prop} {content exterior : Subject}
    (cognitive : constituted content) (external : ¬ constituted exterior) :
    content ≠ exterior :=
  fun identical => external (identical ▸ cognitive)

theorem a_predicate_that_distinguishes_two_items_rules_out_identity
    {Appearance : Type} {first second : Appearance}
    (distinction : ∃ aspect : Appearance → Prop, aspect first ∧ ¬ aspect second) :
    first ≠ second := by
  obtain ⟨aspect, holds, fails⟩ := distinction
  exact fun equal => fails (equal ▸ holds)

theorem same_referent_can_be_taken_in_two_distinct_aspects :
    ∃ referent : Bool → Unit, false ≠ true ∧ referent false = referent true :=
  ⟨fun _ => (), Bool.noConfusion, rfl⟩

theorem a_reflexive_relation_does_not_supply_strict_constitutive_priority :
    ∃ knows : Unit → Unit → Prop,
      knows () () ∧ ¬ (∀ a b, knows a b → ¬ knows b a) :=
  ⟨fun _ _ => True, True.intro, fun strict => strict () () True.intro True.intro⟩

theorem a_true_judgment_can_take_its_criterion_from_a_nonexternal_object :
    ∃ basis external truth : Bool → Prop,
      (∀ world, truth world ↔ basis world) ∧ truth true ∧
      ¬ truth false ∧ (∀ world, ¬ external world) :=
  ⟨fun world => world = true, fun _ => False, fun world => world = true,
    fun _ => ⟨id, id⟩, rfl, Bool.noConfusion, fun _ => id⟩

theorem presentation_can_be_constant_while_external_attribution_varies :
    ∃ appears existsExternally : Bool → Prop,
      (∀ world, appears world) ∧ existsExternally true ∧ ¬ existsExternally false :=
  ChapterOneEarlyPropositions.act_of_abstraction_does_not_decide_external_existence

-- Stages of one act are specified as distinct observations, not inferred
-- from the propositional content of the act.
def OrderedChange {Stage : Type} (earlier : Stage → Stage → Prop)
    (holds : Stage → Prop) : Prop :=
  ∃ before after, earlier before after ∧ ¬ holds before ∧ holds after

theorem witnessed_stages_establish_ordered_change
    {Stage : Type} {earlier : Stage → Stage → Prop} {holds : Stage → Prop}
    {before after : Stage} (order : earlier before after)
    (absent : ¬ holds before) (present : holds after) :
    OrderedChange earlier holds :=
  ⟨before, after, order, absent, present⟩

theorem a_negative_judgment_does_not_imply_its_own_change :
    ∃ saysNo : Nat → Prop, (∀ stage, saysNo stage) ∧ ¬ OrderedChange Nat.lt saysNo := by
  refine ⟨fun _ => True, fun _ => True.intro, ?_⟩
  intro ⟨_, _, _, absent, _⟩
  exact absent True.intro

theorem a_judgment_can_change_while_its_referent_stays_the_same :
    ∃ judgment exterior : Nat → Prop,
      OrderedChange Nat.lt judgment ∧ (∀ stage, exterior stage) :=
  ⟨fun stage => stage = 1, fun _ => True,
    ⟨0, 1, Nat.zero_lt_succ 0, Nat.noConfusion, rfl⟩, fun _ => True.intro⟩

theorem ordered_stages_refute_a_universal_denial_of_change
    {Stage : Type} {earlier : Stage → Stage → Prop} {holds : Stage → Prop}
    {before after : Stage} (order : earlier before after)
    (absent : ¬ holds before) (present : holds after)
    (noChange : ∀ state : Stage → Prop, ¬ OrderedChange earlier state) : False :=
  noChange holds (witnessed_stages_establish_ordered_change order absent present)

-- Lastness applies to one attained stage and quantifies over all successors.
def LastIn {Stage : Type} (next : Stage → Stage → Prop) (stage : Stage) : Prop :=
  ∀ later, ¬ next stage later

theorem continuation_at_every_stage_excludes_each_last_stage
    {Stage : Type} {next : Stage → Stage → Prop}
    (continues : ∀ stage, ∃ later, next stage later) :
    ∀ stage, ¬ LastIn next stage := by
  intro stage last
  obtain ⟨later, step⟩ := continues stage
  exact last later step

theorem negating_universal_lastness_allows_a_last_stage :
    ∃ next : Bool → Bool → Prop, (¬ ∀ stage, LastIn next stage) ∧
      ∃ stage, LastIn next stage := by
  refine ⟨fun earlier later => earlier = false ∧ later = true, ?_, ?_⟩
  · intro allLast
    exact allLast false true ⟨rfl, rfl⟩
  · exact ⟨true, fun _ step => Bool.noConfusion step.1⟩

theorem every_finite_stage_can_extend :
    ∀ stage : Nat, ∃ later, stage < later :=
  fun stage => ⟨stage + 1, Nat.lt_succ_self stage⟩

theorem an_infinite_collection_does_not_supply_a_given_successor_relation :
    ∃ next : Nat → Nat → Prop,
      (∀ a b : Nat, Nat.succ a = Nat.succ b → a = b) ∧
      ¬ (∀ a : Nat, ∃ b : Nat, Nat.succ b = a) ∧
      (∀ stage, LastIn next stage) := by
  refine ⟨fun _ _ => False, ?_, ?_, fun _ _ => id⟩
  · exact fun _ _ h => Nat.succ.inj h
  · intro onto
    obtain ⟨_, atZero⟩ := onto 0
    exact Nat.noConfusion atZero

#print axioms actual_exercise_can_condition_the_judgment_without_conditioning_its_rule
#print axioms a_fixed_intuition_does_not_settle_an_extra_geometric_law
#print axioms a_common_geometric_law_can_yield_a_fact_about_a_construction
#print axioms each_domain_can_have_a_determinate_condition_without_sharing_one
#print axioms an_exercised_determination_refutes_denial_of_every_determining_condition
#print axioms a_rule_and_its_exercise_can_be_jointly_present_with_distinct_roles
#print axioms changing_determinations_can_preserve_a_transition_rule
#print axioms identity_transports_the_very_constitutive_property
#print axioms a_predicate_that_distinguishes_two_items_rules_out_identity
#print axioms same_referent_can_be_taken_in_two_distinct_aspects
#print axioms a_reflexive_relation_does_not_supply_strict_constitutive_priority
#print axioms a_true_judgment_can_take_its_criterion_from_a_nonexternal_object
#print axioms presentation_can_be_constant_while_external_attribution_varies
#print axioms witnessed_stages_establish_ordered_change
#print axioms a_negative_judgment_does_not_imply_its_own_change
#print axioms a_judgment_can_change_while_its_referent_stays_the_same
#print axioms ordered_stages_refute_a_universal_denial_of_change
#print axioms continuation_at_every_stage_excludes_each_last_stage
#print axioms negating_universal_lastness_allows_a_last_stage
#print axioms every_finite_stage_can_extend
#print axioms an_infinite_collection_does_not_supply_a_given_successor_relation

end WaslFasl.EarlyConnections

namespace WaslFasl.PropositionTwentyThreeRepair

inductive GroundingFormula where
  | present : Nat → GroundingFormula
  | grounds : Nat → Nat → GroundingFormula
  | same : Nat → Nat → GroundingFormula
  | neg : GroundingFormula → GroundingFormula
  | conj : GroundingFormula → GroundingFormula → GroundingFormula
  | impl : GroundingFormula → GroundingFormula → GroundingFormula
  | every : GroundingFormula → GroundingFormula
  | some : GroundingFormula → GroundingFormula

structure GroundingProfile (Subject : Type) where
  present : Subject → Prop
  grounds : Subject → Subject → Prop

private def extendAssignment {Subject : Type}
    (item : Subject) (assignment : Nat → Subject) : Nat → Subject
  | 0 => item
  | n + 1 => assignment n

def GroundingFormula.holds {Subject : Type} (profile : GroundingProfile Subject)
    (assignment : Nat → Subject) : GroundingFormula → Prop
  | .present i => profile.present (assignment i)
  | .grounds i j => profile.grounds (assignment i) (assignment j)
  | .same i j => assignment i = assignment j
  | .neg premise => ¬ premise.holds profile assignment
  | .conj a b => a.holds profile assignment ∧ b.holds profile assignment
  | .impl a b => a.holds profile assignment → b.holds profile assignment
  | .every body => ∀ item, body.holds profile (extendAssignment item assignment)
  | .some body => ∃ item, body.holds profile (extendAssignment item assignment)

def GroundingProfile.transport {Subject : Type} (profile : GroundingProfile Subject)
    (swap : Subject → Subject) : GroundingProfile Subject :=
  ⟨fun item => profile.present (swap item), fun a b => profile.grounds (swap a) (swap b)⟩

private theorem extendedAssignmentsMatch {Subject : Type} {swap : Subject → Subject}
    {before after : Nat → Subject} (corresponds : ∀ i, before i = swap (after i))
    {former latter : Subject} (itemsMatch : former = swap latter) :
    ∀ i, extendAssignment former before i = swap (extendAssignment latter after i) := by
  intro i
  cases i with
  | zero => exact itemsMatch
  | succ i => exact corresponds i

/-- A permutation transports all relations and preserves every variable-only judgment. -/
theorem GroundingFormula.transport_preserves_truth {Subject : Type}
    (formula : GroundingFormula) (profile : GroundingProfile Subject)
    {swap : Subject → Subject} (involution : ∀ item, swap (swap item) = item)
    {before after : Nat → Subject} (corresponds : ∀ i, before i = swap (after i)) :
    formula.holds profile before ↔ formula.holds (profile.transport swap) after := by
  induction formula generalizing before after with
  | present i =>
    change profile.present (before i) ↔ profile.present (swap (after i))
    rw [corresponds i]
  | grounds i j =>
    change profile.grounds (before i) (before j) ↔ profile.grounds (swap (after i)) (swap (after j))
    rw [corresponds i, corresponds j]
  | same i j =>
    change before i = before j ↔ after i = after j
    rw [corresponds i, corresponds j]
    exact ⟨fun equal => (involution _).symm.trans ((congrArg swap equal).trans (involution _)),
      congrArg swap⟩
  | neg _ preserved =>
    exact ⟨fun no result => no ((preserved corresponds).mpr result),
      fun no result => no ((preserved corresponds).mp result)⟩
  | conj _ _ left right =>
    exact ⟨fun h => ⟨(left corresponds).mp h.1, (right corresponds).mp h.2⟩,
      fun h => ⟨(left corresponds).mpr h.1, (right corresponds).mpr h.2⟩⟩
  | impl _ _ premise result =>
    exact ⟨fun rule h => (result corresponds).mp (rule ((premise corresponds).mpr h)),
      fun rule h => (result corresponds).mpr (rule ((premise corresponds).mp h))⟩
  | every _ preserved =>
    constructor
    · intro all item
      exact (preserved (extendedAssignmentsMatch corresponds rfl)).mp (all (swap item))
    · intro all item
      exact (preserved (extendedAssignmentsMatch corresponds (involution item).symm)).mpr
        (all (swap item))
  | some _ preserved =>
    constructor
    · intro ⟨item, holds⟩
      exact ⟨swap item, (preserved (extendedAssignmentsMatch corresponds (involution item).symm)).mp holds⟩
    · intro ⟨item, holds⟩
      exact ⟨swap item, (preserved (extendedAssignmentsMatch corresponds rfl)).mpr holds⟩

def GroundingProfile.models {Subject : Type} (profile : GroundingProfile Subject)
    (theory : GroundingFormula → Prop) : Prop :=
  ∀ formula, theory formula → ∀ assignment, formula.holds profile assignment

theorem GroundingProfile.transport_models {Subject : Type}
    {profile : GroundingProfile Subject} {theory : GroundingFormula → Prop}
    (model : profile.models theory) {swap : Subject → Subject}
    (involution : ∀ item, swap (swap item) = item) :
    (profile.transport swap).models theory := by
  intro formula member assignment
  exact (formula.transport_preserves_truth profile involution (fun _ => rfl)).mp
    (model formula member (fun i => swap (assignment i)))

private def transpose {Subject : Type} [DecidableEq Subject]
    (a b item : Subject) : Subject :=
  if item = a then b else if item = b then a else item

private theorem transpose_first {Subject : Type} [DecidableEq Subject] (a b : Subject) :
    transpose a b a = b := if_pos rfl

private theorem transpose_second {Subject : Type} [DecidableEq Subject] (a b : Subject) :
    transpose a b b = a := by
  by_cases equal : b = a
  · unfold transpose
    rw [if_pos equal, equal]
  · unfold transpose
    rw [if_neg equal, if_pos rfl]

private theorem transpose_twice {Subject : Type} [DecidableEq Subject]
    (a b item : Subject) : transpose a b (transpose a b item) = item := by
  by_cases atA : item = a
  · subst item
    rw [transpose_first, transpose_second]
  · by_cases atB : item = b
    · subst item
      rw [transpose_second, transpose_first]
    · have fixed : transpose a b item = item := by
        unfold transpose
        rw [if_neg atA, if_neg atB]
      rw [fixed, fixed]

/-- Admissibility here ranges over all profiles satisfying the given theory. -/
theorem a_nameless_grounding_theory_has_no_invariant_individual
    {Subject : Type} [DecidableEq Subject] {theory : GroundingFormula → Prop}
    {base : GroundingProfile Subject} (admitted : base.models theory)
    {missing : Subject} (absent : ¬ base.present missing) :
    ∀ item, ∃ profile : GroundingProfile Subject,
      profile.models theory ∧ ¬ profile.present item := by
  intro item
  refine ⟨base.transport (transpose item missing),
    GroundingProfile.transport_models admitted (transpose_twice item missing), ?_⟩
  change ¬ base.present (transpose item missing item)
  rw [transpose_first]
  exact absent

#print axioms GroundingFormula.transport_preserves_truth
#print axioms GroundingProfile.transport_models
#print axioms a_nameless_grounding_theory_has_no_invariant_individual

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- Any admissibility criterion given entirely by the represented judgments
    is invariant under a simultaneous transport of the grounding relations. -/
theorem expressible_admissibility_is_closed_under_transport
    {Subject : Type} {admissible : GroundingProfile Subject → Prop}
    {theory : GroundingFormula → Prop}
    (characterizes : ∀ profile, admissible profile ↔ profile.models theory)
    {base : GroundingProfile Subject} (admitted : admissible base)
    {swap : Subject → Subject} (involution : ∀ item, swap (swap item) = item) :
    admissible (base.transport swap) :=
  (characterizes _).mpr
    (GroundingProfile.transport_models ((characterizes _).mp admitted) involution)

private def designatedProfile : GroundingProfile Bool :=
  ⟨fun item => item = true, fun _ _ => False⟩

private def designatedProfileTheory (formula : GroundingFormula) : Prop :=
  ∀ assignment, formula.holds designatedProfile assignment

/-- Even agreement on all variable-only judgments allows an admissibility
    criterion to fix the very individual who occupies the existential role. -/
theorem full_variable_only_theory_does_not_force_external_admissibility :
    ∃ theory : GroundingFormula → Prop, ∃ admissible : GroundingProfile Bool → Prop,
      (∃ profile, admissible profile) ∧
      (∀ profile, admissible profile → profile.models theory ∧ profile.present true) ∧
      (∃ profile : GroundingProfile Bool, profile.models theory ∧ ¬ profile.present true) ∧
      ¬ (∃ otherTheory : GroundingFormula → Prop,
        ∀ profile, admissible profile ↔ profile.models otherTheory) := by
  have baseModel : designatedProfile.models designatedProfileTheory :=
    fun _ valid => valid
  have flipTwice : ∀ item : Bool, Bool.not (Bool.not item) = item := by
    intro item
    cases item <;> rfl
  let opposite := designatedProfile.transport Bool.not
  have noDesignated : ¬ opposite.present true := Bool.noConfusion
  let admitted := fun profile : GroundingProfile Bool =>
    profile.models designatedProfileTheory ∧ profile.present true
  refine ⟨designatedProfileTheory, admitted, ⟨designatedProfile, baseModel, rfl⟩,
    fun _ valid => valid, ⟨opposite,
      GroundingProfile.transport_models baseModel flipTwice, noDesignated⟩, ?_⟩
  intro ⟨otherTheory, characterizes⟩
  have preserved : admitted opposite :=
    expressible_admissibility_is_closed_under_transport characterizes
      (show admitted designatedProfile from ⟨baseModel, rfl⟩) flipTwice
  exact noDesignated preserved.2

#print axioms expressible_admissibility_is_closed_under_transport
#print axioms full_variable_only_theory_does_not_force_external_admissibility

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

theorem matching_external_witnesses_exclude_necessity
    {World Subject : Type} {present positive negative : World → Subject → Prop}
    (affirmationSound : ∀ world item, positive world item → present world item)
    (denialSound : ∀ world item, negative world item → ¬ present world item)
    {first second : World} {item : Subject}
    (positiveWitness : positive first item) (negativeWitness : negative second item) :
    ¬ (∀ world, ¬ present world item) ∧ ¬ (∀ world, present world item) :=
  ⟨fun impossible => impossible first (affirmationSound first item positiveWitness),
    fun necessary => denialSound second item negativeWitness (necessary second)⟩

open ChapterOneClosing in
theorem sound_external_witnesses_for_an_effect_leave_its_source_intrinsic :
    ∃ positive negative : Bool → Subject → Prop,
      (∀ world item, positive world item → ExistsAt world item) ∧
      (∀ world item, negative world item → ¬ ExistsAt world item) ∧
      positive true .dependent ∧ negative false .dependent ∧
      StrictGround .foundation .dependent ∧ HoldsByItself .foundation := by
  refine ⟨ExistsAt, fun world item => ¬ ExistsAt world item,
    fun _ _ h => h, fun _ _ h => h, rfl, Bool.noConfusion, .foundation_for_dependent, ?_⟩
  exact ranked_model_has_an_intrinsic_subject_and_concrete_identity.1

#print axioms matching_external_witnesses_exclude_necessity
#print axioms sound_external_witnesses_for_an_effect_leave_its_source_intrinsic

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- Requirements established for the existence of the source apply in the
    very world under test. A failure of the collection needs no named effect. -/
theorem failure_of_established_requirements_excludes_the_source
    {World Requirement : Type} {present : World → Prop}
    {satisfied : World → Requirement → Prop}
    (constitutive : ∀ world requirement, present world → satisfied world requirement)
    {world : World} (failure : ¬ ∀ requirement, satisfied world requirement) :
    ¬ present world :=
  fun occurrence => ChapterOneLaterPropositions.applies_condition_and_excludes_its_removal
    (fun holds requirement => constitutive world requirement holds) occurrence failure

/-- Intrinsic necessity excludes both failure of a constitutive requirement
    and a numerically distinct ground of the source itself. -/
theorem intrinsic_necessity_excludes_two_constitutive_defeaters
    {World Subject Requirement : Type} {source : Subject} {present : World → Prop}
    {satisfied : World → Requirement → Prop} {grounds : Subject → Subject → Prop}
    (constitutive : ∀ world requirement, present world → satisfied world requirement)
    (defeater : (∃ world, ¬ ∀ requirement, satisfied world requirement) ∨
      (∃ other, other ≠ source ∧ grounds other source)) :
    ¬ ((∀ world, present world) ∧ ¬ (∃ other, other ≠ source ∧ grounds other source)) := by
  intro intrinsic
  rcases defeater with ⟨world, failure⟩ | external
  · exact failure_of_established_requirements_excludes_the_source
      constitutive failure (intrinsic.1 world)
  · exact intrinsic.2 external

open ChapterOneClosing in
theorem a_missing_effect_can_leave_all_established_source_requirements_satisfied :
    ∃ satisfied : Bool → Unit → Prop,
      (∀ world requirement, ExistsAt world .foundation → satisfied world requirement) ∧
      (∀ world requirement, satisfied world requirement) ∧
      HoldsByItself .foundation ∧ ¬ ExistsAt false .dependent := by
  have intrinsic := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  exact ⟨fun _ _ => ¬ (∃ other, StrictGround other .foundation),
    fun _ _ _ => intrinsic.2, fun _ _ => intrinsic.2, intrinsic, Bool.noConfusion⟩

#print axioms failure_of_established_requirements_excludes_the_source
#print axioms intrinsic_necessity_excludes_two_constitutive_defeaters
#print axioms a_missing_effect_can_leave_all_established_source_requirements_satisfied

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- When the tests are decided, keeping both tests negative is a third branch. -/
theorem decided_tests_give_three_branches {requirementFails externalGround : Prop}
    (decideFailure : Decidable requirementFails) (decideGround : Decidable externalGround) :
    requirementFails ∨ (¬ requirementFails ∧ externalGround) ∨
      (¬ requirementFails ∧ ¬ externalGround) := by
  cases decideFailure with
  | isTrue failure => exact Or.inl failure
  | isFalse noFailure =>
    cases decideGround with
    | isTrue ground => exact Or.inr (Or.inl ⟨noFailure, ground⟩)
    | isFalse noGround => exact Or.inr (Or.inr ⟨noFailure, noGround⟩)

/-- The first two cases use their established incompatibility with necessity.
    The remaining case uses the explicitly supplied implication. -/
theorem neg_necessary_from_three_branches
    {necessary requirementFails externalGround : Prop}
    (branches : requirementFails ∨ (¬ requirementFails ∧ externalGround) ∨
      (¬ requirementFails ∧ ¬ externalGround))
    (incompatibility : necessary → ¬ (requirementFails ∨ externalGround))
    (excludeThird : (¬ requirementFails ∧ ¬ externalGround) → ¬ necessary) :
    ¬ necessary := by
  rcases branches with failure | ⟨_, ground⟩ | third
  · exact fun assumed => incompatibility assumed (Or.inl failure)
  · exact fun assumed => incompatibility assumed (Or.inr ground)
  · exact excludeThird third

/-- Including an exact actuality requirement makes the two-branch claim
    equivalent to the desired exclusion when the relevant judgments are decided. -/
theorem two_branch_claim_iff_exclusion_with_an_actuality_requirement
    {World Subject Requirement : Type} {source : Subject} {present : World → Prop}
    {satisfied : World → Requirement → Prop} {grounds : Subject → Subject → Prop}
    (constitutive : ∀ world requirement, present world → satisfied world requirement)
    (actuality : ∀ world, (∀ requirement, satisfied world requirement) → present world)
    (decidePresence : DecidablePred present)
    (decideFailure : Decidable (∃ world, ¬ ∀ requirement, satisfied world requirement))
    (decideGround : Decidable (∃ other, other ≠ source ∧ grounds other source)) :
    ((∃ world, ¬ ∀ requirement, satisfied world requirement) ∨
      (∃ other, other ≠ source ∧ grounds other source)) ↔
    ¬ ((∀ world, present world) ∧ ¬ (∃ other, other ≠ source ∧ grounds other source)) := by
  constructor
  · exact intrinsic_necessity_excludes_two_constitutive_defeaters constitutive
  · intro excluded
    rcases decided_tests_give_three_branches decideFailure decideGround with
      failure | ⟨_, ground⟩ | ⟨noFailure, noGround⟩
    · exact Or.inl failure
    · exact Or.inr ground
    · have presentEverywhere : ∀ world, present world := by
        intro world
        cases decidePresence world with
        | isTrue occurs => exact occurs
        | isFalse absent =>
          exact False.elim (noFailure ⟨world, fun all => absent (actuality world all)⟩)
      exact False.elim (excluded ⟨presentEverywhere, noGround⟩)

open ChapterOneClosing in
/-- Every requirement independently established for each existing subject
    is retained by the model's foundation, which has no distinct ground. -/
theorem the_ranked_model_refutes_coverage_by_the_two_tests
    {Requirement : Type} {satisfied : Bool → Subject → Requirement → Prop}
    (constitutive : ∀ world item requirement,
      ExistsAt world item → satisfied world item requirement) :
    ¬ (∀ item, ExistsAt true item →
      (∃ world, ¬ ∀ requirement, satisfied world item requirement) ∨
      (∃ other, other ≠ item ∧ StrictGround other item)) := by
  intro covers
  have intrinsic := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  rcases covers .foundation True.intro with ⟨world, failure⟩ | ⟨other, _, ground⟩
  · exact failure (fun requirement => constitutive world .foundation requirement (intrinsic.1 world))
  · exact intrinsic.2 ⟨other, ground⟩

theorem assumed_necessity_exclusion_iff_target
    {necessary requirementFails externalGround : Prop}
    (incompatibility : necessary → ¬ (requirementFails ∨ externalGround)) :
    (necessary → (¬ requirementFails ∧ ¬ externalGround) → ¬ necessary) ↔ ¬ necessary := by
  constructor
  · intro excludes assumed
    have neither := incompatibility assumed
    exact excludes assumed ⟨fun failure => neither (Or.inl failure),
      fun ground => neither (Or.inr ground)⟩ assumed
  · exact fun excluded _ _ => excluded

open ChapterOneClosing in
/-- Interpreting the hypothesis of necessity as the very judgment under test,
    postulating exclusion of the remaining branch rules out this model. -/
theorem excluding_the_third_branch_would_contradict_the_ranked_model
    {Requirement : Type} {satisfied : Bool → Subject → Requirement → Prop}
    (constitutive : ∀ world item requirement,
      ExistsAt world item → satisfied world item requirement) :
    ¬ (∀ item, HoldsByItself item →
      ((¬ ∃ world, ¬ ∀ requirement, satisfied world item requirement) ∧
        ¬ (∃ other, other ≠ item ∧ StrictGround other item)) →
      ¬ HoldsByItself item) := by
  intro excludes
  have intrinsic := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  have noFailure : ¬ (∃ world, ¬ ∀ requirement, satisfied world .foundation requirement) :=
    fun ⟨world, failure⟩ => failure (fun requirement =>
      constitutive world .foundation requirement (intrinsic.1 world))
  have noOutside : ¬ (∃ other, other ≠ .foundation ∧ StrictGround other .foundation) :=
    fun ⟨other, _, ground⟩ => intrinsic.2 ⟨other, ground⟩
  exact excludes .foundation intrinsic ⟨noFailure, noOutside⟩ intrinsic

#print axioms assumed_necessity_exclusion_iff_target
#print axioms excluding_the_third_branch_would_contradict_the_ranked_model
#print axioms decided_tests_give_three_branches
#print axioms neg_necessary_from_three_branches
#print axioms two_branch_claim_iff_exclusion_with_an_actuality_requirement
#print axioms the_ranked_model_refutes_coverage_by_the_two_tests

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- Keeping track of the reference as well as the relations preserves the
    very subject whose presence was established in the initial profile. -/
theorem transport_preserves_presence_at_the_transported_reference
    {Subject : Type} (profile : GroundingProfile Subject)
    {swap : Subject → Subject} {item : Subject}
    (involution : ∀ subject, swap (swap subject) = subject)
    (occurs : profile.present item) :
    (profile.transport swap).present (swap item) := by
  change profile.present (swap (swap item))
  rw [involution item]
  exact occurs

/-- Requiring a prior actual ground for every actual subject, including
    the initial witness, is inconsistent with well-founded grounding. -/
theorem universal_actual_grounding_conflicts_with_well_foundedness
    {Subject : Type} {grounds : Subject → Subject → Prop} {present : Subject → Prop}
    (ranked : WellFounded grounds) (witness : ∃ item, present item)
    (alwaysGrounded : ∀ item, present item → ∃ other, present other ∧ grounds other item) :
    False := by
  have noActual : ∀ item, present item → False := by
    intro item
    induction item using ranked.induction with
    | h item earlier =>
      intro actual
      obtain ⟨other, actualOther, prior⟩ := alwaysGrounded item actual
      exact earlier other prior actualOther
  obtain ⟨item, actual⟩ := witness
  exact noActual item actual

open ChapterOneClosing in
/-- The stage of the source's exercise is allowed to change within each
    world. Its existence and independence are retained across the worlds. -/
theorem one_foundation_survives_variation_in_effect_and_exercise :
    ∃ occursAt : Bool → Bool → Prop,
      HoldsByItself .foundation ∧ ConcreteAct .foundation = .foundation ∧
      (∀ world, ¬ occursAt world false ∧ occursAt world true) ∧
      (∀ world, ExistsAt world .dependent ↔ world = true ∧ occursAt world true) ∧
      (∀ world item, ExistsAt world item → item ≠ .foundation →
        StrictGround .foundation item) := by
  refine ⟨fun _ stage => stage = true,
    ranked_model_has_an_intrinsic_subject_and_concrete_identity.1, rfl,
    fun _ => ⟨Bool.noConfusion, rfl⟩, ?_, ?_⟩
  · intro world
    exact ⟨fun effect => ⟨effect, rfl⟩, And.left⟩
  · intro _ item _ different
    cases item with
    | foundation => exact False.elim (different rfl)
    | dependent => exact .foundation_for_dependent

#print axioms transport_preserves_presence_at_the_transported_reference
#print axioms universal_actual_grounding_conflicts_with_well_foundedness
#print axioms one_foundation_survives_variation_in_effect_and_exercise

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- If each grounding link is preserved across the compared worlds,
    an invariant subject traces to an invariant subject with no prior ground. -/
theorem an_invariant_subject_yields_an_invariant_root
    {World Subject : Type} {present : World → Subject → Prop}
    {grounds : Subject → Subject → Prop}
    (ranked : WellFounded grounds)
    (supply : ∀ world ground item, grounds ground item → present world item → present world ground)
    (decideGround : ∀ item, Decidable (∃ other, grounds other item))
    {item : Subject} (invariant : ∀ world, present world item) :
    ∃ root, (∀ world, present world root) ∧ ¬ (∃ other, grounds other root) := by
  induction item using ranked.induction with
  | h item earlier =>
    cases decideGround item with
    | isFalse root => exact ⟨item, invariant, root⟩
    | isTrue derives =>
      obtain ⟨other, edge⟩ := derives
      exact earlier other edge (fun world => supply world other item edge (invariant world))

#print axioms an_invariant_subject_yields_an_invariant_root

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- An absence of the root excludes invariant presence of every subject
    whose existence requires that same root in each compared world. -/
theorem a_missing_root_excludes_invariant_presence
    {World Subject : Type} {present : World → Subject → Prop}
    {root item : Subject} {world : World}
    (requiresRoot : ∀ w, present w item → present w root)
    (rootAbsent : ¬ present world root) :
    ¬ (∀ w, present w item) :=
  fun invariant => rootAbsent (requiresRoot world (invariant world))

/-- Each world has a root and its dependent. The root in the first world
    is independent in the order of grounds and absent in the second. -/
theorem independence_in_grounding_does_not_require_invariant_presence :
    ∃ (present : Bool → (Bool × Bool) → Prop)
      (grounds : (Bool × Bool) → (Bool × Bool) → Prop),
      (∀ w, ∃ root, present w root ∧ ¬ ∃ other, grounds other root) ∧
      (∀ w ground item, grounds ground item → present w item → present w ground) ∧
      present true (true, false) ∧ present true (true, true) ∧
      grounds (true, false) (true, true) ∧
      (¬ ∃ other, grounds other (true, false)) ∧
      (¬ ∀ w, present w (true, false)) ∧
      (¬ ∀ w, present w (true, true)) := by
  let present (w : Bool) (item : Bool × Bool) : Prop := item.1 = w
  let grounds (ground item : Bool × Bool) : Prop :=
    ground.1 = item.1 ∧ ground.2 = false ∧ item.2 = true
  have rootUngrounded (w : Bool) : ¬ ∃ other, grounds other (w, false) :=
    fun ⟨_, _, _, effect⟩ => Bool.noConfusion effect
  have supply (w : Bool) (ground item : Bool × Bool)
      (link : grounds ground item) (active : present w item) : present w ground :=
    link.1.trans active
  have link : grounds (true, false) (true, true) := ⟨rfl, rfl, rfl⟩
  have absence : ¬ present false (true, false) := Bool.noConfusion
  exact ⟨present, grounds, fun w => ⟨(w, false), rfl, rootUngrounded w⟩, supply,
    rfl, rfl, link, rootUngrounded true,
    a_missing_root_excludes_invariant_presence (fun _ h => h) absence,
    a_missing_root_excludes_invariant_presence
      (fun w => supply w (true, false) (true, true) link) absence⟩

#print axioms a_missing_root_excludes_invariant_presence
#print axioms independence_in_grounding_does_not_require_invariant_presence

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- The ground of an established constitutive determination lies before the
    bearer in the same order of existence, so it is a distinct ground. -/
theorem constitutive_determination_yields_a_distinct_ground
    {Subject : Type} {prior : Subject → Subject → Prop}
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    {item determination : Subject} (constitutes : prior determination item)
    (hasSpecifier : ∃ cause, prior cause determination) :
    ∃ cause, cause ≠ item ∧ prior cause item := by
  obtain ⟨cause, specifies⟩ := hasSpecifier
  refine ⟨cause, ?_, transitive cause determination item specifies constitutes⟩
  intro same
  cases same
  exact WaslFasl.PriorTwo.Q5.strict_dependence_excludes_mutuality prior transitive irreflexive
    item determination ⟨specifies, constitutes⟩

open ChapterOneClosing in
/-- Numerical identity of the concrete act can single out the invariant root
    even though the root has no distinct constitutive ground. -/
theorem unique_concrete_identity_is_compatible_with_an_ungrounded_invariant_root :
    HoldsByItself .foundation ∧
      (∀ item, ConcreteAct item = ConcreteAct .foundation → item = .foundation) ∧
      ¬ StrictGround (ConcreteAct .foundation) .foundation := by
  have root := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  exact ⟨root, fun _ same => same, fun ground => root.2 ⟨_, ground⟩⟩

#print axioms constitutive_determination_yields_a_distinct_ground
#print axioms unique_concrete_identity_is_compatible_with_an_ungrounded_invariant_root

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- A common determination cannot make every bearer numerically identical
    to the designated individual when there is a distinct bearer. -/
theorem multiple_realizations_exclude_a_uniform_personal_identity
    {Subject : Type} {realizes : Subject → Prop} {item : Subject}
    (otherRealization : ∃ other, realizes other ∧ other ≠ item) :
    ¬ (∀ bearer, realizes bearer → bearer = item) := by
  intro uniform
  obtain ⟨other, hasNature, distinct⟩ := otherRealization
  exact distinct (uniform other hasNature)

open ChapterOneClosing in
/-- A common predicate realized by distinct individuals does not supply a
    prior ground for the invariant individual that realizes it. -/
theorem multiplicity_of_a_common_predicate_is_compatible_with_an_ungrounded_root :
    ∃ realizes : Subject → Prop,
      (∀ item, realizes item) ∧
      (∃ other, ExistsAt true other ∧ realizes other ∧ other ≠ .foundation) ∧
      HoldsByItself .foundation := by
  refine ⟨fun _ => True, fun _ => True.intro,
    ⟨.dependent, rfl, True.intro, ?_⟩,
    ranked_model_has_an_intrinsic_subject_and_concrete_identity.1⟩
  intro same
  cases same

#print axioms multiple_realizations_exclude_a_uniform_personal_identity
#print axioms multiplicity_of_a_common_predicate_is_compatible_with_an_ungrounded_root

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- Coextension leaves intact an independently established direction of
    grounding. Reversing that direction in the same order gives a cycle. -/
theorem a_constitutive_determination_excludes_reverse_priority
    {Subject : Type} {prior : Subject → Subject → Prop}
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    {item determination : Subject} (constitutes : prior determination item) :
    ¬ prior item determination :=
  fun reverse => WaslFasl.PriorTwo.Q5.strict_dependence_excludes_mutuality
    prior transitive irreflexive determination item ⟨constitutes, reverse⟩

open ChapterOneClosing in
/-- Two expressions can agree at every resource while their common
    referent has no strict ground in the ranked model. -/
theorem coextension_of_concrete_act_and_subject_can_lack_grounding :
    (∀ world, ExistsAt world (ConcreteAct .foundation) ↔ ExistsAt world .foundation) ∧
      HoldsByItself .foundation ∧ ¬ StrictGround (ConcreteAct .foundation) .foundation := by
  have root := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  exact ⟨fun _ => Iff.rfl, root, fun ground => root.2 ⟨_, ground⟩⟩

open ChapterOneClosing in
/-- The same truth conditions in two resources can also coexist with a
    strict direction of grounding between distinct subjects. -/
theorem coextension_can_preserve_a_strict_direction_of_grounding :
    ∃ occurs : Bool → Subject → Prop,
      (∀ world, occurs world .foundation ↔ occurs world .dependent) ∧
      StrictGround .foundation .dependent ∧
      occurs true .dependent ∧ ¬ occurs false .foundation :=
  ⟨fun world _ => world = true, fun _ => Iff.rfl,
    .foundation_for_dependent, rfl, Bool.noConfusion⟩

#print axioms coextension_can_preserve_a_strict_direction_of_grounding
#print axioms a_constitutive_determination_excludes_reverse_priority
#print axioms coextension_of_concrete_act_and_subject_can_lack_grounding

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- An extrinsic specifier of the determination is unnecessary when the
    determination itself is an ontic ground in the order under test. -/
theorem strict_constitutive_priority_excludes_independence
    {Subject : Type} {grounds : Subject → Subject → Prop}
    (irreflexive : ∀ item, ¬ grounds item item)
    {item determination : Subject} (constitutes : grounds determination item) :
    ¬ (¬ ∃ other, other ≠ item ∧ grounds other item) := by
  intro independent
  apply independent
  refine ⟨determination, ?_, constitutes⟩
  intro same
  cases same
  exact irreflexive item constitutes

open ChapterOneClosing in
/-- The model from step 194 refutes even the assertion that every actual
    individual has some prior constitutive determination in this order. -/
theorem not_every_actual_subject_has_a_prior_ontic_determination :
    ¬ (∀ item, ExistsAt true item → ∃ determination, StrictGround determination item) := by
  intro universal
  have root := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  exact root.2 (universal .foundation True.intro)

#print axioms strict_constitutive_priority_excludes_independence
#print axioms not_every_actual_subject_has_a_prior_ontic_determination

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- Descent in the grounds takes place inside the given world. An actual
    witness supplies an actual root there regardless of other worlds. -/
theorem an_inhabited_world_has_an_actual_root
    {World Subject : Type} {present : World → Subject → Prop}
    {grounds : Subject → Subject → Prop}
    (ranked : WellFounded grounds)
    (supply : ∀ world ground item, grounds ground item → present world item → present world ground)
    (decideGround : ∀ item, Decidable (∃ other, grounds other item))
    (world : World) (inhabited : ∃ item, present world item) :
    ∃ root, present world root ∧ ¬ (∃ other, grounds other root) := by
  obtain ⟨item, actual⟩ := inhabited
  induction item using ranked.induction with
  | h item earlier =>
    cases decideGround item with
    | isFalse root => exact ⟨item, actual, root⟩
    | isTrue derives =>
      obtain ⟨ground, edge⟩ := derives
      exact earlier ground edge (supply world ground item edge actual)

/-- The existence of some invariant subject is equivalent to the existence
    of a single invariant root under the same grounding hypotheses. -/
theorem invariant_subject_exists_iff_invariant_root_exists
    {World Subject : Type} {present : World → Subject → Prop}
    {grounds : Subject → Subject → Prop}
    (ranked : WellFounded grounds)
    (supply : ∀ world ground item, grounds ground item → present world item → present world ground)
    (decideGround : ∀ item, Decidable (∃ other, grounds other item)) :
    (∃ item, ∀ world, present world item) ↔
      (∃ root, (∀ world, present world root) ∧ ¬ (∃ other, grounds other root)) := by
  constructor
  · intro ⟨_, invariant⟩
    exact an_invariant_subject_yields_an_invariant_root ranked supply decideGround invariant
  · intro ⟨root, invariant, _⟩
    exact ⟨root, invariant⟩

#print axioms an_inhabited_world_has_an_actual_root
#print axioms invariant_subject_exists_iff_invariant_root_exists

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionTwentyThreeRepair

/-- A difference between two resources has a first difference in a
    well-founded order, provided the relevant existence tests are decidable.
    Even the whole pool of its actual predecessors survives in the second
    resource, so it cannot be jointly sufficient there for that difference. -/
theorem a_first_difference_lacks_a_sufficient_prior_basis
    {Fact : Type} {earlier : Fact → Fact → Prop} {first second : Fact → Prop}
    (ranked : WellFounded earlier)
    (decideEarlier : ∀ fact, Decidable (∃ prior, earlier prior fact ∧ first prior ∧ ¬ second prior))
    (decideSecond : DecidablePred second)
    (difference : ∃ fact, first fact ∧ ¬ second fact) :
    ∃ fact, first fact ∧ ¬ second fact ∧
      (∀ prior, earlier prior fact → first prior → second prior) ∧
      ¬ ∃ basis : Fact → Prop,
        (∀ premise, basis premise → earlier premise fact ∧ first premise) ∧
        ((∀ premise, basis premise → second premise) → second fact) := by
  have findFirst : ∀ fact, first fact → ¬ second fact →
      ∃ earliest, first earliest ∧ ¬ second earliest ∧
        ∀ prior, earlier prior earliest → first prior → second prior := by
    intro fact
    induction fact using ranked.induction with
    | h fact descend =>
      intro occurs absent
      cases decideEarlier fact with
      | isTrue previous =>
        obtain ⟨prior, edge, occurred, missing⟩ := previous
        exact descend prior edge occurred missing
      | isFalse noPrevious =>
        refine ⟨fact, occurs, absent, ?_⟩
        intro prior edge occurred
        cases decideSecond prior with
        | isTrue remains => exact remains
        | isFalse missing => exact False.elim (noPrevious ⟨prior, edge, occurred, missing⟩)
  obtain ⟨fact, occurs, absent⟩ := difference
  obtain ⟨earliest, earliestOccurs, earliestAbsent, preserved⟩ := findFirst fact occurs absent
  refine ⟨earliest, earliestOccurs, earliestAbsent, preserved, ?_⟩
  rintro ⟨basis, actualPrior, sufficient⟩
  apply earliestAbsent
  apply sufficient
  intro premise belongs
  obtain ⟨edge, actual⟩ := actualPrior premise belongs
  exact preserved premise edge actual

#print axioms a_first_difference_lacks_a_sufficient_prior_basis

end WaslFasl.PropositionTwentyThreeRepair

namespace WaslFasl.PropositionNineAudit

open AnnexEleven ChapterOneClosing in
/-- The concept omits the existence atom and survives a conceptual valuation
    that denies it. The fixed referent is nevertheless present in every
    ontic resource of this model and has no prior ground. The conceptual
    valuation is not asserted to belong to the ontic resource domain. -/
theorem conceptual_omission_can_coexist_with_an_invariant_ungrounded_referent :
    ∃ description : Formula Unit,
      WFree description ∧
      (∀ world, Eval (expansion (fun _ : Unit => True)
        (ExistsAt world .foundation)) description) ∧
      Eval (expansion (fun _ : Unit => True) False) description ∧
      (¬ Eval (expansion (fun _ : Unit => True) False) revelation) ∧
      HoldsByItself .foundation := by
  refine ⟨.atom (some ()), True.intro, fun _ => True.intro,
    True.intro, ?_, ranked_model_has_an_intrinsic_subject_and_concrete_identity.1⟩
  exact fun impossible => impossible

/-- This is the constitutive branch of the proposed argument. Both the
    strict explanatory bridge and identity of the two referents are
    explicit premises. Their application yields self-priority. -/
theorem constitutive_self_explanation_excludes_necessity
    {World Subject : Type} {present : World → Subject → Prop}
    {prior : Subject → Subject → Prop} {essence individual : Subject}
    (irreflexive : ∀ item, ¬ prior item item)
    (sameReferent : essence = individual)
    (explanatoryBridge : (∀ world, present world individual) → prior essence individual) :
    ¬ (∀ world, present world individual) := by
  intro necessary
  have selfPriority := explanatoryBridge necessary
  cases sameReferent
  exact irreflexive essence selfPriority

open ChapterOneClosing in
/-- Applying the proposed universal bridge to the invariant root produces
    a ground where the root has none. The model is an explicit test of
    deriving that bridge from the represented premises alone. -/
theorem an_invariant_root_refutes_necessity_to_constitutive_self_explanation :
    ¬ (∀ item, (∀ world, ExistsAt world item) →
      StrictGround (ConcreteAct item) item) := by
  intro explanatoryBridge
  have root := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  exact root.2 ⟨ConcreteAct .foundation, explanatoryBridge .foundation root.1⟩

#print axioms conceptual_omission_can_coexist_with_an_invariant_ungrounded_referent
#print axioms constitutive_self_explanation_excludes_necessity
#print axioms an_invariant_root_refutes_necessity_to_constitutive_self_explanation

end WaslFasl.PropositionNineAudit

namespace WaslFasl.PropositionTwelveAudit

/-- When the actual causal role requires both relata, making the source's
    own presence require that role is exactly making the source sufficient
    for the effect. The role's dependence on its term is already in roleLaw. -/
theorem source_requires_its_actual_role_iff_source_suffices_for_effect
    {World : Type} {source effect actualRole : World → Prop}
    (roleLaw : ∀ world, actualRole world ↔ source world ∧ effect world) :
    (∀ world, source world → actualRole world) ↔
      (∀ world, source world → effect world) := by
  constructor
  · intro requiresRole world present
    exact ((roleLaw world).mp (requiresRole world present)).2
  · intro sourceSufficient world present
    exact (roleLaw world).mpr ⟨present, sourceSufficient world present⟩

open ChapterOneClosing in
/-- The ranked model simultaneously realizes the actual causal relation,
    its dependence on the effect, and an invariant ungrounded source.
    Replacing the actual relation by its source changes the implication. -/
theorem a_causal_role_can_require_its_effect_while_its_source_is_invariant :
    ∃ actualRole : Bool → Prop,
      HoldsByItself .foundation ∧
      StrictGround .foundation .dependent ∧
      (∀ world, actualRole world ↔
        ExistsAt world .foundation ∧ ExistsAt world .dependent) ∧
      (∀ world, ExistsAt world .dependent → actualRole world) ∧
      (∀ world, actualRole world → ExistsAt world .dependent) ∧
      actualRole true ∧ ExistsAt false .foundation ∧
      ¬ ExistsAt false .dependent ∧ ¬ actualRole false ∧
      ¬ (∀ world, ExistsAt world .foundation → actualRole world) := by
  let actualRole : Bool → Prop := fun world => ExistsAt world .dependent
  have roleLaw : ∀ world, actualRole world ↔
      ExistsAt world .foundation ∧ ExistsAt world .dependent :=
    fun _ => ⟨fun effect => ⟨True.intro, effect⟩, And.right⟩
  refine ⟨actualRole,
    ranked_model_has_an_intrinsic_subject_and_concrete_identity.1,
    .foundation_for_dependent, roleLaw, fun _ effect => effect,
    fun _ role => role, rfl, True.intro, Bool.noConfusion, Bool.noConfusion, ?_⟩
  intro requiresRole
  have sourceSufficient :=
    (source_requires_its_actual_role_iff_source_suffices_for_effect roleLaw).mp requiresRole
  exact Bool.noConfusion (sourceSufficient false True.intro)

#print axioms source_requires_its_actual_role_iff_source_suffices_for_effect
#print axioms a_causal_role_can_require_its_effect_while_its_source_is_invariant

end WaslFasl.PropositionTwelveAudit

namespace WaslFasl.ModelAdequacyAudit

open ChapterOneClosing in
/-- A correspondence that covers every admissible resource and preserves
    both presence and grounding transfers the root's represented modal
    and independence properties to that external domain. This theorem
    does not supply the correspondence or its coverage. -/
theorem complete_representation_transfers_the_roots_necessity_and_independence
    {World : Type} (admissible : World → Prop)
    (present : World → Subject → Prop)
    (grounds : Subject → Subject → Prop)
    (represents : Bool → World)
    (covers : ∀ world, admissible world → ∃ resource, represents resource = world)
    (preservesPresence : ∀ resource item,
      ExistsAt resource item ↔ present (represents resource) item)
    (preservesGrounds : ∀ cause item, grounds cause item ↔ StrictGround cause item) :
    (∀ world, admissible world → present world .foundation) ∧
      ¬ (∃ cause, grounds cause .foundation) := by
  have root := ranked_model_has_an_intrinsic_subject_and_concrete_identity.1
  constructor
  · intro world allowed
    obtain ⟨resource, sameWorld⟩ := covers world allowed
    cases sameWorld
    exact (preservesPresence resource .foundation).mp (root.1 resource)
  · rintro ⟨cause, grounding⟩
    exact root.2 ⟨cause, (preservesGrounds cause .foundation).mp grounding⟩

#print axioms complete_representation_transfers_the_roots_necessity_and_independence

end WaslFasl.ModelAdequacyAudit

namespace WaslFasl.ConstitutiveConditionAudit

/-- Once a condition is established as strictly constitutive and both
    descriptions have the same referent, strict self-priority follows.
    Necessity and sufficiency of presence are not premises of this step. -/
theorem a_strict_constitutive_condition_cannot_have_the_same_referent
    {Subject : Type} {prior : Subject → Subject → Prop}
    {condition conditioned : Subject}
    (irreflexive : ∀ item, ¬ prior item item)
    (constitutive : prior condition conditioned)
    (sameReferent : condition = conditioned) : False := by
  cases sameReferent
  exact irreflexive condition constitutive

/-- Even when both relata actually occur, mutual entailment of their
    presence cannot universally be promoted to a strict causal order.
    Applying that promotion to the actual subject itself refutes it. -/
theorem promoting_mutual_presence_entailment_to_strict_priority_is_inconsistent
    {World Subject : Type} {present : World → Subject → Prop}
    {prior : Subject → Subject → Prop}
    (irreflexive : ∀ item, ¬ prior item item)
    (actual : World) (individual : Subject) (occurs : present actual individual)
    (promotes : ∀ condition conditioned,
      present actual condition → present actual conditioned →
      (∀ world, present world conditioned → present world condition) →
      (∀ world, present world condition → present world conditioned) →
      prior condition conditioned) : False := by
  have selfPriority := promotes individual individual occurs occurs
    (fun _ holds => holds) (fun _ holds => holds)
  exact irreflexive individual selfPriority

#print axioms a_strict_constitutive_condition_cannot_have_the_same_referent
#print axioms promoting_mutual_presence_entailment_to_strict_priority_is_inconsistent

end WaslFasl.ConstitutiveConditionAudit


namespace WaslFasl.CrossFoundationAudit

-- Q7.4: distinguish a judgment, the total consciousness, and its criterion.
-- Invariance under the first coordinate does not entail invariance under the second.
def criterion (total : Bool) (_judgment : Bool) : Prop := total = true

theorem criterion_independent_of_judgment (total j k : Bool) :
    criterion total j ↔ criterion total k := by
  constructor <;> intro h <;> exact h

theorem criterion_requires_total_consciousness (total j : Bool) :
    criterion total j → total = true := by
  intro h
  exact h

theorem individual_independence_does_not_entail_total_independence :
    (∀ total j k : Bool, criterion total j ↔ criterion total k) ∧
    criterion true false ∧ ¬ criterion false false := by
  refine ⟨criterion_independent_of_judgment, rfl, ?_⟩
  intro h
  cases h

-- A criterion can reject an affirmative judgment and validate another,
-- even when the criterion belongs entirely to the total consciousness.
def correct (total fact judgment : Bool) : Prop :=
  total = true ∧ fact = judgment

theorem idealist_correction_with_no_external_ontology :
    ∃ external : Prop, ¬ external ∧
      correct true true true ∧ ¬ correct true false true ∧
      (∀ f j : Bool, correct true f j ↔ f = j) ∧
      (∀ f j : Bool, ¬ correct false f j) := by
  refine ⟨False, fun h => h, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro h
    cases h.2
  · intro f j
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · intro _ _ h
    cases h.1

-- If absence of consciousness is a real admissible case of the same criterion,
-- its alleged dependence on consciousness yields a contradiction.
theorem independent_criterion_refutes_total_dependence
    {Resource : Type} (conscious criterionHolds : Resource → Prop)
    (w : Resource) (absent : ¬ conscious w) (holds : criterionHolds w) :
    ¬ (∀ r, criterionHolds r → conscious r) := by
  intro dependent
  exact absent (dependent w holds)

-- Prior 2 and Q5: local transfer is compatible with actual rights and no source.
def upstream (p q : Nat) : Prop := p = q + 1

theorem local_chain_without_origin :
    (∀ n : Nat, ∃ p, upstream p n) ∧
    (∀ n : Nat, ¬ upstream n n) ∧
    (∀ p q : Nat, upstream p q → True → True) ∧
    ¬ (∃ n : Nat, ∀ p, ¬ upstream p n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨n + 1, rfl⟩
  · intro n h
    exact (Nat.ne_of_lt (Nat.lt_succ_self n)) h
  · intro _ _ _ h
    exact h
  · rintro ⟨n, h⟩
    exact h (n + 1) rfl

-- An actual, finite justification tree cannot have only transfer nodes.
inductive EvidenceTree (base : Nat → Prop) (transfer : Nat → Nat → Prop) : Nat → Prop
  | root {n : Nat} : base n → EvidenceTree base transfer n
  | step {p n : Nat} : transfer p n → EvidenceTree base transfer p →
      EvidenceTree base transfer n

theorem finite_evidence_refutes_absence_of_all_bases
    {base : Nat → Prop} {transfer : Nat → Nat → Prop} {n : Nat}
    (ev : EvidenceTree base transfer n) : ¬ (∀ p, ¬ base p) := by
  intro noBase
  induction ev with
  | root h => exact noBase _ h
  | step _ _ ih => exact ih

-- Prior 3: closure under a rule does not entail possession of all its premises.
theorem closure_does_not_supply_starting_evidence :
    ∃ admitted : Nat → Prop,
      (∀ n, admitted (n + 1) → admitted n) ∧ ¬ admitted 0 := by
  exact ⟨fun _ => False, fun _ h => h, fun h => h⟩

-- Prior 1 and Q19: a definitional equation is valid even when its extension is empty.
theorem definitional_equivalence_without_instance :
    ∃ condition priority : Bool → Bool → Prop,
      (∀ x y, condition x y ↔ priority x y) ∧
      ¬ (∃ x y, priority x y) := by
  refine ⟨fun _ _ => False, fun _ _ => False, ?_, ?_⟩
  · intro _ _
    exact ⟨fun h => h, fun h => h⟩
  · rintro ⟨_, _, h⟩
    exact h

theorem strict_priority_excludes_identity {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x) {x y : A} (h : prior x y) : ¬ x = y := by
  intro same
  cases same
  exact irrefl _ h

-- Q2.5: preparation and content donation are two independent coordinates.
def prepared (mode : Bool × Bool) : Prop := mode.1 = true
def supplied (mode : Bool × Bool) : Prop := mode.2 = true

theorem all_four_preparation_content_cases :
    (prepared (true, true) ∧ supplied (true, true)) ∧
    (prepared (true, false) ∧ ¬ supplied (true, false)) ∧
    (¬ prepared (false, true) ∧ supplied (false, true)) ∧
    (¬ prepared (false, false) ∧ ¬ supplied (false, false)) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, ?_⟩, ⟨?_, rfl⟩, ⟨?_, ?_⟩⟩
  all_goals intro h <;> cases h

theorem preparation_does_not_exclude_content :
    ¬ (∀ mode, prepared mode → ¬ supplied mode) := by
  intro h
  exact h (true, true) rfl rfl

-- Prior -1 and Q18: reductio's positive conclusion requires stability.
theorem double_negation_elimination_implies_exhaustion
    (recover : ∀ P : Prop, ¬ ¬ P → P) (P : Prop) : P ∨ ¬ P := by
  apply recover
  intro deny
  exact deny (Or.inr (fun h => deny (Or.inl h)))

theorem exhaustion_implies_double_negation_elimination
    (exhaust : ∀ P : Prop, P ∨ ¬ P) (P : Prop) (h : ¬ ¬ P) : P := by
  cases exhaust P with
  | inl yes => exact yes
  | inr no => exact False.elim (h no)

theorem negative_reductio_without_exhaustion (P : Prop) (h : ¬ ¬ ¬ P) : ¬ P := by
  intro positive
  exact h (fun no => no positive)

-- Q9/Q23: a concept that omits existence and a real invariant can coexist.
-- Source and action are different predicates of the same two resources.
def sourceExists (_world : Bool) : Prop := True
def actionOccurs (world : Bool) : Prop := world = true

theorem invariant_source_with_contingent_action :
    (∀ w, sourceExists w) ∧ actionOccurs true ∧ ¬ actionOccurs false ∧
    ¬ (∀ w, sourceExists w → actionOccurs w) := by
  refine ⟨fun _ => True.intro, rfl, ?_, ?_⟩
  · intro h
    cases h
  · intro sufficient
    have h := sufficient false True.intro
    cases h

theorem refute_necessity_by_same_resource
    {Resource : Type} (present : Resource → Prop) (w : Resource)
    (absent : ¬ present w) : ¬ (∀ r, present r) := by
  intro necessity
  exact absent (necessity w)

end WaslFasl.CrossFoundationAudit

namespace WaslFasl.CrossFoundationAudit

-- Q2.5: receiving an identical content does not make the act numerically identical.
theorem received_content_is_not_the_new_act
    {Act Content : Type} (hasAct : Act → Bool → Prop)
    (content : Act → Content) (old new : Act)
    (oldPresent : hasAct old false) (newAbsent : ¬ hasAct new false)
    (_sharedContent : content old = content new) : ¬ old = new := by
  intro same
  cases same
  exact newAbsent oldPresent

-- Q19: strict rank is independent of merely necessary co-presence.
theorem necessary_condition_can_hold_in_both_directions :
    ∃ occurs : Bool → Bool → Prop,
      (∀ w, occurs w false → occurs w true) ∧
      (∀ w, occurs w true → occurs w false) ∧
      occurs true false ∧ false ≠ true := by
  exact ⟨fun w _ => w = true, fun _ h => h, fun _ h => h, rfl, fun h => nomatch h⟩

end WaslFasl.CrossFoundationAudit


namespace WaslFasl.CrossFoundationClosure

-- A justification relation with genuinely joint premises.
inductive Derivation {A : Type} (base : A → Prop)
    (rule : A → A → A → Prop) : A → Prop
  | basic {x : A} : base x → Derivation base rule x
  | joint {x y z : A} : rule x y z → Derivation base rule x →
      Derivation base rule y → Derivation base rule z

def Closed {A : Type} (base : A → Prop) (rule : A → A → A → Prop)
    (accepted : A → Prop) : Prop :=
  (∀ x, base x → accepted x) ∧
  (∀ x y z, rule x y z → accepted x → accepted y → accepted z)

theorem generated_is_closed {A : Type} (base : A → Prop)
    (rule : A → A → A → Prop) : Closed base rule (Derivation base rule) := by
  constructor
  · intro _ h
    exact Derivation.basic h
  · intro _ _ _ h hx hy
    exact Derivation.joint h hx hy

theorem generated_is_least {A : Type} {base : A → Prop}
    {rule : A → A → A → Prop} {accepted : A → Prop}
    (closed : Closed base rule accepted) {x : A}
    (proof : Derivation base rule x) : accepted x := by
  induction proof with
  | basic h => exact closed.1 _ h
  | joint h _ _ ihx ihy => exact closed.2 _ _ _ h ihx ihy

theorem derivation_iff_all_closed_accept {A : Type} {base : A → Prop}
    {rule : A → A → A → Prop} {x : A} :
    Derivation base rule x ↔
      (∀ accepted : A → Prop, Closed base rule accepted → accepted x) := by
  constructor
  · intro proof accepted closed
    exact generated_is_least closed proof
  · intro all
    exact all (Derivation base rule) (generated_is_closed base rule)

theorem every_generated_right_has_origin {A : Type} {base : A → Prop}
    {rule : A → A → A → Prop} {x : A} (proof : Derivation base rule x) :
    ∃ origin, base origin := by
  induction proof with
  | basic h => exact ⟨_, h⟩
  | joint _ _ _ ihx _ => exact ihx

theorem no_origin_refutes_universal_closed_acceptance {A : Type}
    {base : A → Prop} {rule : A → A → A → Prop} (x : A)
    (absent : ∀ origin, ¬ base origin) :
    ¬ (∀ accepted : A → Prop, Closed base rule accepted → accepted x) := by
  intro all
  have proof : Derivation base rule x :=
    (derivation_iff_all_closed_accept).2 all
  obtain ⟨origin, h⟩ := every_generated_right_has_origin proof
  exact absent origin h

-- Irreversible entailment gives a strict order, without identifying it with
-- ontological causation or assuming that temporal order is involved.
def StrictCondition {W A : Type} (present : W → A → Prop) (x y : A) : Prop :=
  (∀ w, present w y → present w x) ∧
    (∃ w, present w x ∧ ¬ present w y)

theorem strict_condition_irreflexive {W A : Type}
    (present : W → A → Prop) (x : A) : ¬ StrictCondition present x x := by
  rintro ⟨_, w, h, hn⟩
  exact hn h

theorem strict_condition_asymmetric {W A : Type}
    {present : W → A → Prop} {x y : A} (h : StrictCondition present x y) :
    ¬ StrictCondition present y x := by
  intro reverse
  obtain ⟨w, hx, hny⟩ := h.2
  exact hny (reverse.1 w hx)

theorem strict_condition_transitive {W A : Type}
    {present : W → A → Prop} {x y z : A}
    (xy : StrictCondition present x y) (yz : StrictCondition present y z) :
    StrictCondition present x z := by
  constructor
  · intro w hz
    exact xy.1 w (yz.1 w hz)
  · obtain ⟨w, hy, hnz⟩ := yz.2
    exact ⟨w, xy.1 w hy, hnz⟩

-- A fixed criterion can be invariant in every admitted state and still
-- satisfy dependence on the total consciousness in all such states.
theorem invariance_does_not_refute_necessary_codependence :
    ∃ consciousness criterion : Bool → Prop,
      (∀ w, criterion w) ∧
      (∀ w, criterion w → consciousness w) ∧
      (∀ w, consciousness w → criterion w) := by
  exact ⟨fun _ => True, fun _ => True, fun _ => True.intro,
    fun _ _ => True.intro, fun _ _ => True.intro⟩

-- A non-vacuous truth criterion corrects contrary judgments in the very
-- same collective state and need not give existential external reference.
inductive Polarity where
  | positive
  | negative

def CorrectIn (fact : Prop) : Polarity → Prop
  | .positive => fact
  | .negative => ¬ fact

theorem contrary_judgments_cannot_both_be_correct (fact : Prop) :
    ¬ (CorrectIn fact .positive ∧ CorrectIn fact .negative) := by
  intro both
  exact both.2 both.1

theorem positive_and_negative_are_decided_for_a_fixed_content :
    CorrectIn True .positive ∧ ¬ CorrectIn True .negative ∧
      CorrectIn False .negative ∧ ¬ CorrectIn False .positive := by
  exact ⟨True.intro, fun h => h True.intro, fun h => h, fun h => h⟩

-- Q2.5: the identity of a received content is consistent with a new act,
-- independently of whether the content originates in the giver.
theorem distinct_acts_same_received_content :
    ∃ content : Bool → Bool, content false = content true ∧
      false ≠ true := by
  exact ⟨fun _ => true, rfl, fun h => nomatch h⟩

end WaslFasl.CrossFoundationClosure


namespace WaslFasl.CrossFoundationDetermination

-- A pure transfer has no right to transmit unless an input actually has it.
-- Fixed solutions may contain cycles, infinite chains and joint premises.
def TransferSolution {A : Type} (rule : List A → A → Prop)
    (right : A → Prop) : Prop :=
  ∀ x, right x ↔ ∃ premises, rule premises x ∧ ∀ p, p ∈ premises → right p

theorem empty_solution_of_pure_transfer {A : Type}
    (rule : List A → A → Prop)
    (nonempty : ∀ ps x, rule ps x → ∃ p, p ∈ ps) :
    TransferSolution rule (fun _ => False) := by
  intro x
  constructor
  · intro h
    exact False.elim h
  · rintro ⟨ps, r, all⟩
    obtain ⟨p, mem⟩ := nonempty ps x r
    exact all p mem

theorem pure_transfer_cannot_determine_positive_right {A : Type}
    (rule : List A → A → Prop)
    (nonempty : ∀ ps x, rule ps x → ∃ p, p ∈ ps)
    (x : A) :
    ¬ (∀ right : A → Prop, TransferSolution rule right → right x) := by
  intro determined
  exact determined (fun _ => False) (empty_solution_of_pure_transfer rule nonempty)

theorem a_positive_solution_is_not_unique_on_its_right {A : Type}
    (rule : List A → A → Prop)
    (nonempty : ∀ ps x, rule ps x → ∃ p, p ∈ ps)
    (right : A → Prop) (solution : TransferSolution rule right)
    (x : A) (hx : right x) :
    ∃ r s : A → Prop, TransferSolution rule r ∧ TransferSolution rule s ∧
      r x ∧ ¬ s x := by
  exact ⟨right, fun _ => False, solution,
    empty_solution_of_pure_transfer rule nonempty, hx, fun h => h⟩

-- Q7.4: actual contradictory reports refute their occurrence as sufficient
-- truth criterion, without converting independence from reports into ontology.
theorem contradictory_reports_refute_voluntarism (P : Prop)
    (positive negative : Prop) (hp : positive) (hn : negative)
    (truthByOccurrence : (positive → P) ∧ (negative → ¬ P)) : False := by
  exact truthByOccurrence.2 hn (truthByOccurrence.1 hp)

-- If every member of a proposed totality strictly precedes another in the
-- totality, a genuinely well-founded order refutes that proposal.
theorem well_founded_nonempty_totality_has_nonpreceded_member
    {A : Type} (prior : A → A → Prop) (wf : WellFounded prior)
    (belongs : A → Prop) (x : A) (hx : belongs x)
    (split : ∀ p : Prop, p ∨ ¬ p) :
    ∃ y, belongs y ∧ ∀ z, belongs z → ¬ prior z y := by
  have step : ∀ y, belongs y →
      ∃ a, belongs a ∧ ∀ z, belongs z → ¬ prior z a := by
    intro y
    induction y using wf.induction with
    | h y ih =>
      intro hy
      cases split (∃ z, belongs z ∧ prior z y) with
      | inl existsPrior =>
        obtain ⟨z, hz, hzy⟩ := existsPrior
        exact ih z hzy hz
      | inr none =>
        refine ⟨y, hy, ?_⟩
        intro z hz hzy
        exact none ⟨z, hz, hzy⟩
  exact step x hx

-- Q2.5: observation of all sampled particulars cannot alone establish
-- unrestricted universal predication if an unsampled individual exists.
theorem sampled_agreement_leaves_universal_open
    {A : Type} (observed : A → Prop) (outside : A)
    (notObserved : ¬ observed outside) :
    ∃ p q : A → Prop,
      (∀ a, observed a → (p a ↔ q a)) ∧
      (∀ a, p a) ∧ ¬ (∀ a, q a) := by
  refine ⟨fun _ => True, observed, ?_, fun _ => True.intro, ?_⟩
  · intro a ha
    exact ⟨fun _ => ha, fun _ => True.intro⟩
  · intro all
    exact notObserved (all outside)

theorem observation_only_universal_rule_is_not_sound
    {A : Type} (observed : A → Prop) (outside : A)
    (notObserved : ¬ observed outside) :
    ¬ (∀ p : A → Prop, (∀ a, observed a → p a) → ∀ a, p a) := by
  intro rule
  exact notObserved (rule observed (fun _ h => h) outside)

-- Distinguish a sensory datum from the act it determines, while realizing
-- a nonconstant channel transmitting content into the latter.
inductive Token where
  | datum : Bool → Token
  | act : Bool → Token

def content : Token → Bool
  | .datum b => b
  | .act b => b

def receive : Bool → Token := Token.act

theorem received_content_is_preserved_but_act_is_distinct (b : Bool) :
    content (Token.datum b) = content (receive b) ∧
    Token.datum b ≠ receive b := by
  exact ⟨rfl, fun h => nomatch h⟩

theorem receiving_channel_is_nonconstant :
    content (receive true) ≠ content (receive false) := by
  intro h
  cases h

-- Q23: impossibility of denying actuality while it is given is compatible
-- with a contingent individual. This proves the title's non-entailment.
theorem actuality_noncontradiction_does_not_entail_necessity :
    ∃ present : Bool → Prop,
      present true ∧
      (∀ w, ¬ (present w ∧ ¬ present w)) ∧
      ¬ (∀ w, present w) := by
  refine ⟨fun w => w = true, rfl, ?_, ?_⟩
  · intro _ h
    exact h.2 h.1
  · intro all
    have h := all false
    cases h

-- Q23: necessity of some existent does not entail a single necessarily
-- existing individual; quantifier order is essential.
theorem necessary_existence_in_general_without_necessary_individual :
    (∀ w : Bool, ∃ x : Bool, x = w) ∧
      (∀ x : Bool, ¬ (∀ w : Bool, x = w)) := by
  constructor
  · intro w
    exact ⟨w, rfl⟩
  · intro x all
    cases x with
    | false =>
      have h := all true
      cases h
    | true =>
      have h := all false
      cases h

end WaslFasl.CrossFoundationDetermination


namespace WaslFasl.OriginalClaimScopeRepair

-- Q19: simultaneous actuality, one-way necessary condition and
-- a genuine separation witness in another resource, all in one model.
def condition (_resource : Bool) (time : Nat) : Prop := time = 0
def conditioned (resource : Bool) (time : Nat) : Prop :=
  resource = true ∧ time = 0

theorem condition_rank_does_not_require_temporal_priority :
    (∀ w t, conditioned w t → condition w t) ∧
    condition true 0 ∧ conditioned true 0 ∧
    (∃ w t, condition w t ∧ ¬ conditioned w t) ∧
    ¬ (∃ t : Nat, t < 0 ∧ condition true t) := by
  refine ⟨fun _ _ h => h.2, rfl, ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨false, 0, rfl, ?_⟩
    intro h
    cases h.1
  · rintro ⟨t, ht, _⟩
    exact Nat.not_lt_zero t ht

-- Q23, section one: even adding necessary existence in general,
-- pointwise noncontradiction of actuality does not give an invariant individual.
def present (world individual : Bool) : Prop := individual = world

theorem necessary_general_actuality_does_not_entail_a_necessary_individual :
    (∀ world individual, present world individual →
      ¬ ¬ present world individual) ∧
    (∀ world, ∃ individual, present world individual) ∧
    ¬ (∃ individual, ∀ world, present world individual) := by
  refine ⟨fun _ _ h denied => denied h, fun w => ⟨w, rfl⟩, ?_⟩
  rintro ⟨individual, all⟩
  cases individual with
  | false =>
    have h := all true
    cases h
  | true =>
    have h := all false
    cases h

-- The two claims in the prophetic-report passage have different strength:
-- two extensions establish underdetermination, not absolute negation.
theorem report_underdetermination_excludes_both_universal_verdicts
    (evidence : Bool → Prop)
    (positive : evidence true) (negative : evidence false) :
    (¬ (∀ w, evidence w → w = true)) ∧
    (¬ (∀ w, evidence w → w = false)) := by
  constructor
  · intro all
    have h := all false negative
    cases h
  · intro all
    have h := all true positive
    cases h

end WaslFasl.OriginalClaimScopeRepair


namespace WaslFasl.ScopeConsistencyRepair

-- Q19, objection Z: mutual presence is not mutual strict grounding.
def present (resource : Bool) (_individual : Bool) : Prop :=
  resource = true

def prior (x y : Bool) : Prop := x = false ∧ y = true

theorem mutual_presence_with_one_way_grounding :
    (∀ w, present w false → present w true) ∧
    (∀ w, present w true → present w false) ∧
    present true false ∧ present true true ∧
    ¬ present false false ∧ ¬ present false true ∧
    prior false true ∧ ¬ prior true false ∧
    (∀ x, ¬ prior x x) := by
  refine ⟨fun _ h => h, fun _ h => h, rfl, rfl, ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    cases h
  · intro h
    cases h.1
  · intro x h
    cases x with
    | false => cases h.2
    | true => cases h.1

end WaslFasl.ScopeConsistencyRepair


namespace WaslFasl.FoundationalReconstruction

-- قبلي ٢: sources may form arbitrary predicates, not only finite lists.
inductive OriginReach {Node : Type} (origin : Node → Prop)
    (edge : Node → Node → Prop) : Node → Prop where
  | base {node} : origin node → OriginReach origin edge node
  | transfer {source target} : edge source target →
      OriginReach origin edge source → OriginReach origin edge target

def ClosedRights {Node Rule : Type} (origin : Node → Prop)
    (premise : Rule → Node → Prop) (result : Rule → Node)
    (accepted : Node → Prop) : Prop :=
  (∀ node, origin node → accepted node) ∧
  (∀ rule, (∀ node, premise rule node → accepted node) → accepted (result rule))

theorem arbitrary_premise_closed_entailment_has_origin
    {Node Rule : Type} {origin : Node → Prop}
    {premise : Rule → Node → Prop} {result : Rule → Node} {target : Node}
    (nonempty : ∀ rule, ∃ node, premise rule node)
    (entails : ∀ accepted : Node → Prop,
      ClosedRights origin premise result accepted → accepted target) :
    OriginReach origin (fun x y => ∃ rule, premise rule x ∧ result rule = y) target := by
  apply entails
  constructor
  · intro node proof
    exact .base proof
  · intro rule all
    obtain ⟨node, member⟩ := nonempty rule
    exact .transfer ⟨rule, member, rfl⟩ (all node member)

theorem origin_free_network_cannot_force_right
    {Node Rule : Type} {origin : Node → Prop}
    {premise : Rule → Node → Prop} {result : Rule → Node} {target : Node}
    (nonempty : ∀ rule, ∃ node, premise rule node)
    (noOrigin : ¬ OriginReach origin
      (fun x y => ∃ rule, premise rule x ∧ result rule = y) target) :
    ¬ (∀ accepted : Node → Prop,
      ClosedRights origin premise result accepted → accepted target) := by
  intro entails
  exact noOrigin (arbitrary_premise_closed_entailment_has_origin nonempty entails)

theorem origin_reach_exhibits_origin {Node : Type} {origin : Node → Prop}
    {edge : Node → Node → Prop} {target : Node}
    (derivation : OriginReach origin edge target) : ∃ node, origin node := by
  induction derivation with
  | base witness => exact ⟨_, witness⟩
  | transfer _ _ previous => exact previous

-- ق٧٫٤: an actual criterion's dependence on a total field and
-- its invariance under report changes are different propositions.
theorem total_withdrawal_refutes_dependence {Resource : Type}
    {collective criterion : Resource → Prop} {r : Resource}
    (criterionHolds : criterion r) (collectiveAbsent : ¬ collective r) :
    ¬ (∀ s, criterion s → collective s) := by
  intro dependency
  exact collectiveAbsent (dependency r criterionHolds)

theorem insufficient_act_can_remain_a_necessary_condition :
    ∃ act criterion : Bool × Bool → Prop,
      (∀ r, criterion r → act r) ∧
      (∃ r, act r ∧ ¬ criterion r) ∧
      (∃ r, criterion r) := by
  refine ⟨fun r => r.1 = true, fun r => r.1 = true ∧ r.2 = true,
    fun _ h => h.1, ?_, ?_⟩
  · exact ⟨(true, false), rfl, fun h => Bool.noConfusion h.2⟩
  · exact ⟨(true, true), rfl, rfl⟩

theorem report_invariance_can_coexist_with_collective_dependence :
    ∃ collective criterion : Bool × Bool → Prop,
      (∀ c a b : Bool, criterion (c, a) ↔ criterion (c, b)) ∧
      (∀ r, criterion r → collective r) ∧
      (∃ r, criterion r) ∧ (∃ r, ¬ collective r ∧ ¬ criterion r) := by
  refine ⟨fun r => r.1 = true, fun r => r.1 = true,
    fun _ _ _ => Iff.rfl, fun _ h => h, ⟨(true, false), rfl⟩, ?_⟩
  exact ⟨(false, false), fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

-- ق٧٫٥: holding a predicate and constitutive inherence must be tracked separately.
theorem distinct_intensions_can_apply_to_same_ungrounded_subject :
    ∃ (essential nonessential : Bool → Prop) (support : Bool → Bool → Prop),
      essential true ∧ nonessential true ∧
      (∃ x, essential x ∧ ¬ nonessential x) ∧
      (∀ x, ¬ support true x) := by
  exact ⟨fun _ => True, fun x => x = true, fun _ _ => False,
    True.intro, rfl, ⟨false, True.intro, fun h => Bool.noConfusion h⟩, fun _ h => h⟩

theorem actual_inherence_excludes_bearerless_accident
    {Object : Type} {support : Object → Object → Prop} {item : Object}
    (inherence : ∃ bearer, support item bearer) :
    ¬ (∀ bearer, ¬ support item bearer) := by
  intro noBearer
  obtain ⟨bearer, relation⟩ := inherence
  exact noBearer bearer relation

-- ق٢٫٥: content may be retained through a change of act.
theorem transmitted_content_does_not_identify_its_acts :
    ∃ (content : Bool → Unit) (given received : Bool),
      given ≠ received ∧ content given = content received :=
  ⟨fun _ => (), false, true, fun h => Bool.noConfusion h, rfl⟩

theorem no_ready_act_before_its_occurrence {Resource : Type}
    {given act : Resource → Prop} {before : Resource}
    (available : given before) (notOccurred : ¬ act before) :
    ¬ (∀ r, given r ↔ act r) := by
  intro identical
  exact notOccurred ((identical before).mp available)

-- قبلي ١ وق١٩: existential import cannot be obtained from a definition.
theorem empty_application_satisfies_definition :
    ∃ first second : Unit → Prop,
      (∀ x, first x ↔ second x) ∧ ¬ (∃ x, first x) :=
  ⟨fun _ => False, fun _ => False, fun _ => Iff.rfl, fun ⟨_, h⟩ => h⟩

theorem actual_asymmetric_condition_refutes_reverse
    {Resource : Type} {condition dependent : Resource → Prop}
    (forward : ∀ r, dependent r → condition r)
    {witness : Resource} (conditionHolds : condition witness)
    (dependentAbsent : ¬ dependent witness) :
    (∀ r, dependent r → condition r) ∧ ¬ (∀ r, condition r → dependent r) := by
  refine ⟨forward, ?_⟩
  intro reverse
  exact dependentAbsent (reverse witness conditionHolds)

-- قبلي ناقص ١ وق١٨: local double negation elimination from an actual disjunction.
theorem refutation_of_negation_with_explicit_split {p : Prop}
    (split : p ∨ ¬ p) (refutesNegation : ¬ ¬ p) : p := by
  cases split with
  | inl positive => exact positive
  | inr negative => exact False.elim (refutesNegation negative)

-- ق٢٣: contingent exercise and a fixed independent source can coexist.
theorem contingent_exercise_refutes_unconditional_sufficiency
    {Resource : Type} {source effect : Resource → Prop}
    {absent : Resource} (sourceHolds : source absent)
    (effectAbsent : ¬ effect absent) :
    ¬ (∀ r, source r → effect r) := by
  intro sufficient
  exact effectAbsent (sufficient absent sourceHolds)

theorem invariant_source_with_contingent_joint_effect :
    ∃ (source condition effect : Bool → Prop),
      (∀ r, source r) ∧ (∀ r, effect r ↔ source r ∧ condition r) ∧
      effect true ∧ ¬ effect false ∧
      ¬ (∀ r, source r → effect r) := by
  refine ⟨fun _ => True, fun r => r = true, fun r => r = true,
    fun _ => True.intro, ?_, rfl, fun h => Bool.noConfusion h, ?_⟩
  · intro r
    exact ⟨fun h => ⟨True.intro, h⟩, fun h => h.2⟩
  · intro sufficient
    exact Bool.noConfusion (sufficient false True.intro)

end WaslFasl.FoundationalReconstruction


namespace WaslFasl.PriorMinusOne.RuleDependencyAudit

-- The premises of a derivation are objects; its constructors are operations.
inductive LocalProof (given : Nat → Prop) : Nat → Prop where
  | premise {p} : given p → LocalProof given p
  | unary {p q} : (p = q) → LocalProof given p → LocalProof given q

theorem every_local_proof_has_its_given_premise
    {given : Nat → Prop} {p : Nat} (tree : LocalProof given p) : given p := by
  induction tree with
  | premise evidence => exact evidence
  | unary equality _ ih => exact equality ▸ ih

-- The hypothetical universal denial cannot be used to withdraw a delivered
-- witness while retaining the operation that delivers it.
theorem denying_a_delivered_witness_refutes_the_denial
    {Evidence Result : Prop} (evidence : Evidence)
    (operation : Evidence → Result) : ¬ ¬ Result := by
  intro denial
  exact denial (operation evidence)

theorem no_self_dependency_in_ranked_presentation {Node : Type}
    (rank : Node → Nat) (edge : Node → Node → Prop)
    (earlier : ∀ a b, edge a b → rank a < rank b) (node : Node) :
    ¬ edge node node := by
  intro self
  exact Nat.lt_irrefl _ (earlier node node self)

theorem no_two_way_dependency_in_ranked_presentation {Node : Type}
    (rank : Node → Nat) (edge : Node → Node → Prop)
    (earlier : ∀ a b, edge a b → rank a < rank b) {a b : Node}
    (forward : edge a b) : ¬ edge b a := by
  intro backward
  exact Nat.lt_irrefl _ (Nat.lt_trans (earlier a b forward) (earlier b a backward))

-- The same object-level premise set can admit or refuse a rule.
-- Thus an empty premise list alone is not a proof of universal admissibility.
theorem identical_premises_do_not_fix_all_rule_admissibility :
    ∃ (premises : Unit → Prop) (ruleA ruleB : Prop),
      (∀ p, ¬ premises p) ∧ ruleA ∧ ¬ ruleB :=
  ⟨fun _ => False, True, False, fun _ h => h, True.intro, id⟩

end WaslFasl.PriorMinusOne.RuleDependencyAudit

namespace WaslFasl.Q9Reconstruction

open AnnexEleven

-- 3–13: the existential atom is fresh for the entire conceptual theory,
-- not merely absent from its list of defining constituents.
theorem conceptual_poles_are_not_entailed {Atom : Type} {theory : Theory Atom}
    (original : Atom → Prop) (initial : Prop)
    (satisfies : Models (expansion original initial) theory)
    (free : ∀ formula, theory formula → WFree formula) :
    (¬ Entails theory revelation) ∧
      (¬ Entails theory (.implies revelation .bottom)) := by
  have both := two_expansions original initial satisfies free
  constructor
  · intro necessary
    exact necessary (expansion original False) both.2
  · intro impossible
    exact impossible (expansion original True) both.1 True.intro

-- 15–26 and 32–42: the modal verdict takes two universal tests as its
-- content. Its subject and both poles are explicit.
def PossibleByRelation {Resource : Type} (holds : Resource → Prop) : Prop :=
  (¬ (∀ r, holds r)) ∧ (¬ (∀ r, ¬ holds r))

theorem positive_and_negative_witnesses_establish_relation
    {Resource : Type} {holds : Resource → Prop} {positive negative : Resource}
    (hp : holds positive) (hn : ¬ holds negative) :
    PossibleByRelation holds :=
  ⟨fun all => hn (all negative), fun none => none positive hp⟩

-- 43–56: the intermediate judgement is actually derived.
theorem actuality_mediates_the_negative_pole
    {Resource : Type} {holds : Resource → Prop} {actual : Resource}
    (hp : holds actual) (hn : ¬ (∀ r, holds r)) :
    PossibleByRelation holds :=
  ⟨hn, fun impossible => impossible actual hp⟩

theorem relational_modal_verdict_excludes_each_opposite
    {Resource : Type} {holds : Resource → Prop}
    (verdict : PossibleByRelation holds) :
    ¬ ((∀ r, holds r) ∨ (∀ r, ¬ holds r)) := by
  intro contrary
  cases contrary with
  | inl necessary => exact verdict.1 necessary
  | inr impossible => exact verdict.2 impossible

theorem denying_relation_while_preserving_both_tests_is_false
    {Resource : Type} {holds : Resource → Prop} {actual : Resource}
    (hp : holds actual) (hn : ¬ (∀ r, holds r))
    (denies : ¬ PossibleByRelation holds) : False :=
  denies (actuality_mediates_the_negative_pole hp hn)

-- 57–62: a rule from bare actuality to contingency is invalid, without
-- asserting existence of any metaphysically necessary individual.
theorem actuality_alone_cannot_be_a_general_modal_rule :
    ¬ (∀ holds : Unit → Prop, holds () → PossibleByRelation holds) := by
  intro rule
  exact (rule (fun _ => True) True.intro).1 (fun _ => True.intro)

-- 63–68: a relational judgment cannot keep its constitutive content
-- while losing either constituent. This concerns the judgment qua judgment.
theorem removing_either_pole_removes_the_verdict
    {Resource : Type} {holds : Resource → Prop}
    (removed : (∀ r, holds r) ∨ (∀ r, ¬ holds r)) :
    ¬ PossibleByRelation holds := by
  intro verdict
  exact relational_modal_verdict_excludes_each_opposite verdict removed

-- Objections: absence of a considered constraint and consideration of
-- its absence are different acts. The distinction has three cases.
inductive Consideration where
  | omitted
  | affirmed
  | denied
  deriving DecidableEq

theorem omission_is_not_negative_consideration :
    Consideration.omitted ≠ Consideration.denied := by
  intro h
  cases h

theorem consideration_cases (c : Consideration) :
    c = .omitted ∨ c = .affirmed ∨ c = .denied := by
  cases c with
  | omitted => exact Or.inl rfl
  | affirmed => exact Or.inr (Or.inl rfl)
  | denied => exact Or.inr (Or.inr rfl)

end WaslFasl.Q9Reconstruction

namespace WaslFasl.IntroductionLogic

-- The negative form of reductio is constructive.
theorem negative_reductio {p : Prop} (derivation : p → False) : ¬ p :=
  fun witness => derivation witness

theorem reductio_of_denial {p : Prop} (derivation : (¬ p) → False) : ¬ ¬ p :=
  fun denial => derivation denial

theorem recovery_with_established_split {p : Prop} (split : p ∨ ¬ p)
    (derivation : (¬ p) → False) : p := by
  cases split with
  | inl positive => exact positive
  | inr negative => exact False.elim (derivation negative)

theorem a_negative_redution_does_not_require_split {p : Prop}
    (positive : p) (negative : ¬ p) : False :=
  negative positive

end WaslFasl.IntroductionLogic

namespace WaslFasl.Q9Q23Joint

open AnnexEleven

-- The entire definitional theory, including nested connectives, is preserved.
theorem polarity_from_preserved_theory {Atom : Type} {theory : Theory Atom}
    (first second : Option Atom → Prop)
    (model : Models first theory)
    (preserved : ∀ formula, theory formula →
      (Eval first formula ↔ Eval second formula))
    (positive : Eval first revelation) (negative : ¬ Eval second revelation) :
    ¬ Entails theory revelation ∧
      ¬ Entails theory (.implies revelation .bottom) := by
  have other : Models second theory :=
    fun formula member => (preserved formula member).mp (model formula member)
  exact ⟨fun proof => negative (proof second other),
    fun proof => proof first model positive⟩

-- Sections I and II: a refutation can preserve arbitrarily many premises.
theorem preserved_premises_exclude_entailment {World Premise : Type}
    (holds : World → Premise → Prop) (conclusion : World → Prop)
    (w : World) (all : ∀ p, holds w p) (denial : ¬ conclusion w) :
    ¬ (∀ v, (∀ p, holds v p) → conclusion v) := by
  intro inference
  exact denial (inference w all)

theorem conditional_rule_without_witness_is_compatible_with_empty_extension :
    ∃ b d : Unit → Prop,
      (∀ x, b x → d x) ∧ ¬ (∃ x, b x) ∧ ¬ (∃ x, d x) :=
  ⟨fun _ => False, fun _ => False, fun _ h => h,
    fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩

-- Section III: genuinely distinguishing a predicate refutes identity.
theorem actual_discriminant_excludes_identity {A : Type}
    {x y : A} (description : A → Prop)
    (positive : description x) (negative : ¬ description y) : x ≠ y := by
  intro same
  exact negative (same ▸ positive)

-- Section IV: no actual strict prior can be consistent with intrinsic status.
theorem strict_prior_of_intrinsic_subject_is_impossible {A : Type}
    {prior : A → A → Prop} {x : A}
    (irreflexive : ∀ a, ¬ prior a a)
    (split : ∀ a : A, a = x ∨ a ≠ x)
    (independent : ∀ a, a ≠ x → ¬ prior a x) :
    ¬ (∃ a, prior a x) := by
  rintro ⟨a, earlier⟩
  cases split a with
  | inl same =>
    cases same
    exact irreflexive _ earlier
  | inr distinct => exact independent a distinct earlier

-- Section V: simultaneous necessary conditions, not only individual witnesses.
theorem absent_joint_requirement_refutes_intrinsic_necessity
    {World Condition : Type} {present : World → Prop}
    (required : World → Condition → Prop)
    (necessary : ∀ w, present w)
    (entails : ∀ w, present w → ∀ c, required w c)
    (w : World) (absent : ¬ (∀ c, required w c)) : False :=
  absent (entails w (necessary w))

theorem absent_effect_refutes_unqualified_necessary_source
    {World : Type} {source complete effect : World → Prop}
    (necessary : ∀ w, source w)
    (completion : ∀ w, source w → complete w)
    (sufficiency : ∀ w, complete w → effect w)
    (w : World) (absent : ¬ effect w) : False :=
  absent (sufficiency w (completion w (necessary w)))

theorem independent_and_necessary_excludes_both_defeaters
    {World A : Type} {presence : World → A → Prop} {prior : A → A → Prop}
    {x : A} (necessary : ∀ w, presence w x)
    (independent : ∀ a, ¬ prior a x) :
    ¬ ((∃ w, ¬ presence w x) ∨ (∃ a, prior a x)) := by
  intro failure
  cases failure with
  | inl absent =>
    obtain ⟨w, hn⟩ := absent
    exact hn (necessary w)
  | inr grounded =>
    obtain ⟨a, hg⟩ := grounded
    exact independent a hg

end WaslFasl.Q9Q23Joint

namespace WaslFasl.Q9QuantifiedReconstruction

-- Fixed-domain quantified conceptual material; the fresh proposition is
-- independent of the values of all original atomic descriptions.
inductive Formula (Atom Individual : Type) where
  | atom : Atom → Formula Atom Individual
  | realization : Formula Atom Individual
  | bottom : Formula Atom Individual
  | conj : Formula Atom Individual → Formula Atom Individual → Formula Atom Individual
  | disj : Formula Atom Individual → Formula Atom Individual → Formula Atom Individual
  | imp : Formula Atom Individual → Formula Atom Individual → Formula Atom Individual
  | universal : (Individual → Formula Atom Individual) → Formula Atom Individual
  | existential : (Individual → Formula Atom Individual) → Formula Atom Individual

variable {Atom Individual : Type}

def Eval (values : Atom → Prop) (realization : Prop) : Formula Atom Individual → Prop
  | .atom a => values a
  | .realization => realization
  | .bottom => False
  | .conj p q => Eval values realization p ∧ Eval values realization q
  | .disj p q => Eval values realization p ∨ Eval values realization q
  | .imp p q => Eval values realization p → Eval values realization q
  | .universal p => ∀ i, Eval values realization (p i)
  | .existential p => ∃ i, Eval values realization (p i)

def Pure : Formula Atom Individual → Prop
  | .atom _ => True
  | .realization => False
  | .bottom => True
  | .conj p q | .disj p q | .imp p q => Pure p ∧ Pure q
  | .universal p | .existential p => ∀ i, Pure (p i)

theorem preserve_pure_formula (values : Atom → Prop) (x y : Prop)
    (p : Formula Atom Individual) (pure : Pure p) :
    Eval values x p ↔ Eval values y p := by
  induction p with
  | atom _ => exact Iff.rfl
  | realization => exact False.elim pure
  | bottom => exact Iff.rfl
  | conj _ _ left right =>
    exact ⟨fun h => ⟨(left pure.1).mp h.1, (right pure.2).mp h.2⟩,
      fun h => ⟨(left pure.1).mpr h.1, (right pure.2).mpr h.2⟩⟩
  | disj _ _ left right =>
    exact ⟨Or.imp (left pure.1).mp (right pure.2).mp,
      Or.imp (left pure.1).mpr (right pure.2).mpr⟩
  | imp _ _ left right =>
    exact ⟨fun h hy => (right pure.2).mp (h ((left pure.1).mpr hy)),
      fun h hx => (right pure.2).mpr (h ((left pure.1).mp hx))⟩
  | universal _ ih =>
    exact ⟨fun h i => (ih i (pure i)).mp (h i),
      fun h i => (ih i (pure i)).mpr (h i)⟩
  | existential _ ih =>
    constructor
    · rintro ⟨i, h⟩
      exact ⟨i, (ih i (pure i)).mp h⟩
    · rintro ⟨i, h⟩
      exact ⟨i, (ih i (pure i)).mpr h⟩

def Models (values : Atom → Prop) (realization : Prop)
    (theory : Formula Atom Individual → Prop) : Prop :=
  ∀ p, theory p → Eval values realization p

theorem both_poles_preserve_quantified_theory
    {theory : Formula Atom Individual → Prop}
    (values : Atom → Prop) (initial : Prop)
    (model : Models values initial theory)
    (pure : ∀ p, theory p → Pure p) :
    Models values True theory ∧ Models values False theory := by
  exact ⟨fun p h => (preserve_pure_formula values initial True p (pure p h)).mp (model p h),
    fun p h => (preserve_pure_formula values initial False p (pure p h)).mp (model p h)⟩

theorem quantified_theory_excludes_both_entailments
    {theory : Formula Atom Individual → Prop}
    (values : Atom → Prop) (initial : Prop)
    (model : Models values initial theory)
    (pure : ∀ p, theory p → Pure p) :
    ¬ (∀ v r, Models v r theory → r) ∧
      ¬ (∀ v r, Models v r theory → ¬ r) := by
  have both := both_poles_preserve_quantified_theory values initial model pure
  exact ⟨fun entails => entails values False both.2,
    fun entails => entails values True both.1 True.intro⟩

theorem mutual_strict_conceptual_priority_impossible {A : Type}
    (prior : A → A → Prop)
    (irreflexive : ∀ x, ¬ prior x x)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    {x y : A} (xy : prior x y) (yx : prior y x) : False :=
  irreflexive x (transitive x y x xy yx)

theorem truth_of_refutation_does_not_realize_the_refuted_content
    {content : Prop} (refutation : content → False) :
    ¬ (content ∧ (content → False)) :=
  fun h => refutation h.1

end WaslFasl.Q9QuantifiedReconstruction

namespace WaslFasl.Q23TotalExplanation

-- A necessary single root and an exhaustive sufficient ranked account
-- would make every actually derived fact invariant, including varying effects.
theorem exhaustive_single_root_explanation_preserves_every_actual_fact
    {World Fact : Type} {actual : World → Fact → Prop}
    {prior : Fact → Fact → Prop} (ranked : WellFounded prior)
    (root : Fact) (necessary : ∀ w, actual w root)
    (exhaustive : ∀ w fact, actual w fact →
      fact = root ∨ ∃ inputs : Fact → Prop,
        (∀ p, inputs p → prior p fact ∧ actual w p) ∧
        (∀ v, (∀ p, inputs p → actual v p) → actual v fact)) :
    ∀ w v fact, actual w fact → actual v fact := by
  intro w v fact
  induction fact using ranked.induction with
  | h fact earlier =>
    intro occurs
    cases exhaustive w fact occurs with
    | inl equal =>
      exact equal.symm ▸ necessary v
    | inr basis =>
      obtain ⟨inputs, precedes, sufficient⟩ := basis
      apply sufficient v
      intro p member
      obtain ⟨edge, present⟩ := precedes p member
      exact earlier p edge present

theorem contingent_effect_refutes_exhaustive_single_necessary_root
    {World Fact : Type} {actual : World → Fact → Prop}
    {prior : Fact → Fact → Prop} (ranked : WellFounded prior)
    (root : Fact) (necessary : ∀ w, actual w root)
    {w v : World} {effect : Fact}
    (occurs : actual w effect) (absent : ¬ actual v effect) :
    ¬ (∀ u fact, actual u fact →
      fact = root ∨ ∃ inputs : Fact → Prop,
        (∀ p, inputs p → prior p fact ∧ actual u p) ∧
        (∀ t, (∀ p, inputs p → actual t p) → actual t fact)) := by
  intro exhaustive
  exact absent (exhaustive_single_root_explanation_preserves_every_actual_fact
    ranked root necessary exhaustive w v effect occurs)

end WaslFasl.Q23TotalExplanation

namespace WaslFasl.Q25Acquisition

-- The determination of the object and its actuality for the perceiver
-- occupy distinct roles in the complete cognitive form.
def CompleteForm (determined actualForPerceiver : Prop) : Prop :=
  determined ∧ actualForPerceiver

theorem complete_form_requires_actual_determination
    {determined actualForPerceiver : Prop}
    (image : CompleteForm determined actualForPerceiver) :
    actualForPerceiver := image.2

theorem complete_form_cannot_precede_its_actuality
    {determined actualForPerceiver : Prop}
    (notActual : ¬ actualForPerceiver) :
    ¬ CompleteForm determined actualForPerceiver :=
  fun image => notActual image.2

theorem preserving_object_determination_cannot_supply_an_absent_form
    {determined actualForPerceiver : Prop}
    (objectDetermined : determined) (notActual : ¬ actualForPerceiver) :
    determined ∧ ¬ CompleteForm determined actualForPerceiver :=
  ⟨objectDetermined, complete_form_cannot_precede_its_actuality notActual⟩

theorem identity_preserves_actuality_for_the_perceiver
    {Token : Type} {available acquired : Token}
    (actualForPerceiver : Token → Prop)
    (prior : ¬ actualForPerceiver available)
    (complete : actualForPerceiver acquired) :
    available ≠ acquired := by
  intro same
  exact prior (same.symm ▸ complete)

theorem fourfold_exhaustion {Preparation Complete : Prop}
    (p : Preparation ∨ ¬ Preparation) (c : Complete ∨ ¬ Complete) :
    (Preparation ∧ Complete) ∨ (Preparation ∧ ¬ Complete) ∨
    (¬ Preparation ∧ Complete) ∨ (¬ Preparation ∧ ¬ Complete) := by
  cases p with
  | inl hp =>
    cases c with
    | inl hc => exact Or.inl ⟨hp, hc⟩
    | inr hc => exact Or.inr (Or.inl ⟨hp, hc⟩)
  | inr hp =>
    cases c with
    | inl hc => exact Or.inr (Or.inr (Or.inl ⟨hp, hc⟩))
    | inr hc => exact Or.inr (Or.inr (Or.inr ⟨hp, hc⟩))

theorem exhaustive_reductio_selects_preparation
    {Preparation Determined Actual : Prop}
    (p : Preparation ∨ ¬ Preparation)
    (c : CompleteForm Determined Actual ∨ ¬ CompleteForm Determined Actual)
    (preparation : Preparation) (notActual : ¬ Actual) :
    Preparation ∧ ¬ CompleteForm Determined Actual := by
  cases fourfold_exhaustion p c with
  | inl both => exact False.elim (notActual both.2.2)
  | inr rest =>
    cases rest with
    | inl selected => exact selected
    | inr other =>
      cases other with
      | inl supplied => exact False.elim (supplied.1 preparation)
      | inr neither => exact False.elim (neither.1 preparation)

-- Retaining the very same content is consistent with the new form's
-- actuality arising only at the new acquisition.
theorem same_content_can_be_preserved_without_prior_complete_form :
    ∃ (content : Bool → Unit) (actual : Bool → Prop),
      content false = content true ∧
      ¬ CompleteForm True (actual false) ∧
      CompleteForm True (actual true) := by
  refine ⟨fun _ => (), fun b => b = true, rfl, ?_, ⟨True.intro, rfl⟩⟩
  intro prior
  exact Bool.noConfusion prior.2

end WaslFasl.Q25Acquisition

namespace WaslFasl.ConclusiveRevisionAudit

theorem prior_criterion_excludes_reverse_grounding
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    {criterion correctness : A} (basis : prior criterion correctness) :
    ¬ prior correctness criterion := by
  intro reverse
  exact irrefl criterion (trans criterion correctness criterion basis reverse)

theorem surviving_criterion_refutes_constitution
    {W A : Type} (present : W → A → Prop)
    {criterion totality : A} {w : W}
    (holds : present w criterion) (absent : ¬ present w totality) :
    ¬ (∀ v, present v criterion → present v totality) := by
  intro depends
  exact absent (depends w holds)

theorem actual_discrimination_refutes_identity
    {A : Type} (predicate : A → Prop) {first second : A}
    (affirm : predicate first) (deny : ¬ predicate second) :
    ¬ first = second := by
  intro same
  exact deny (same ▸ affirm)

theorem exhausted_negative_branch_yields_positive
    {P : Prop} (split : P ∨ ¬ P) (refutation : ¬ ¬ P) : P := by
  cases split with
  | inl positive => exact positive
  | inr negative => exact False.elim (refutation negative)

end WaslFasl.ConclusiveRevisionAudit

namespace WaslFasl.FoundationCutReconstruction

variable {Node Rule : Type}

def Step (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (accepted : Node → Prop) (node : Node) : Prop :=
  origin node ∨ ∃ rule, result rule = node ∧
    (∀ p, premise rule p → accepted p)

def Closed (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (accepted : Node → Prop) : Prop :=
  ∀ node, Step origin premise result accepted node → accepted node

def Least (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (node : Node) : Prop :=
  ∀ accepted, Closed origin premise result accepted → accepted node

theorem least_closed (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) : Closed origin premise result (Least origin premise result) := by
  intro node step accepted closed
  cases step with
  | inl basis => exact closed node (Or.inl basis)
  | inr transferred =>
    obtain ⟨rule, same, all⟩ := transferred
    exact closed node (Or.inr ⟨rule, same, fun p member => all p member accepted closed⟩)

-- The least closure satisfies the local equations in both directions,
-- including arbitrary (not necessarily finite) simultaneous premises.
theorem least_is_exact_solution (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (node : Node) :
    Least origin premise result node ↔
      Step origin premise result (Least origin premise result) node := by
  constructor
  · intro entailed
    apply entailed
    intro item step
    cases step with
    | inl basis => exact Or.inl basis
    | inr transferred =>
      obtain ⟨rule, same, all⟩ := transferred
      exact Or.inr ⟨rule, same, fun p member => least_closed origin premise result p (all p member)⟩
  · exact least_closed origin premise result node

-- A cut blocks every rule entering it and contains no independent origin.
-- Its complement preserves all the stated material.
theorem cut_complement_is_closed
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (cut : Node → Prop)
    (noOrigin : ∀ n, cut n → ¬ origin n)
    (boundary : ∀ r, cut (result r) → ∃ p, premise r p ∧ cut p) :
    Closed origin premise result (fun n => ¬ cut n) := by
  intro n step inside
  cases step with
  | inl basis => exact noOrigin n inside basis
  | inr transferred =>
    obtain ⟨r, same, all⟩ := transferred
    obtain ⟨p, member, insideP⟩ := boundary r (same.symm ▸ inside)
    exact all p member insideP

-- Stronger than mere closure: even exact local equations admit a smaller
-- solution with all independently generated rights retained.
theorem origin_free_cut_refutes_unique_actual_solution
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (actual cut : Node → Prop)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (noOrigin : ∀ n, cut n → ¬ origin n)
    (boundary : ∀ r, cut (result r) → ∃ p, premise r p ∧ cut p)
    {target : Node} (holds : actual target) (inside : cut target) :
    ∃ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step origin premise result alternate n) ∧
      (∀ n, alternate n → actual n) ∧ actual target ∧ ¬ alternate target := by
  refine ⟨Least origin premise result, least_is_exact_solution origin premise result, ?_, holds, ?_⟩
  · intro n member
    exact member actual (fun x hx => (exactActual x).mpr hx)
  · intro member
    exact member (fun n => ¬ cut n)
      (cut_complement_is_closed origin premise result cut noOrigin boundary) inside

end WaslFasl.FoundationCutReconstruction

namespace WaslFasl.CollectiveCriterionReconstruction

-- The collective idealist hypothesis is tested with its own constitutive
-- hierarchy, not merely the independence of a particular report.
theorem collective_priority_cycle_refutes_grounding
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    {criterion verdict totality : A}
    (criterionPrior : prior criterion verdict)
    (verdictConstitutes : prior verdict totality) :
    ¬ prior totality criterion := by
  intro grounded
  exact irrefl criterion
    (trans criterion totality criterion
      (trans criterion verdict totality criterionPrior verdictConstitutes) grounded)

end WaslFasl.CollectiveCriterionReconstruction

namespace WaslFasl.RealizationWitnessReconstruction

open WaslFasl.Q9QuantifiedReconstruction

-- Arbitrary auxiliary witnesses and different conceptual interpretations
-- do not change the bipolar result when the whole representation is pure.
theorem pure_witness_representation_preserves_both_poles
    {Atom Individual Witness : Type}
    (values : Witness → Atom → Prop)
    (theory : Witness → Formula Atom Individual → Prop)
    (admissible : Prop → Prop)
    (pure : ∀ i f, theory i f → Pure f)
    (representation : ∀ r, admissible r ↔ ∃ i, Models (values i) r (theory i))
    (inhabited : ∃ r, admissible r) :
    admissible True ∧ admissible False := by
  obtain ⟨r, admitted⟩ := inhabited
  obtain ⟨i, model⟩ := (representation r).mp admitted
  have both := both_poles_preserve_quantified_theory (values i) r model (pure i)
  exact ⟨(representation True).mpr ⟨i, both.1⟩,
    (representation False).mpr ⟨i, both.2⟩⟩

theorem represented_subject_has_absence_witness
    {Atom Individual Witness World Subject : Type}
    (values : Witness → Atom → Prop)
    (theory : Subject → Witness → Formula Atom Individual → Prop)
    (present : World → Subject → Prop)
    (pure : ∀ s i f, theory s i f → Pure f)
    (representation : ∀ s r,
      (∃ w, present w s ↔ r) ↔ ∃ i, Models (values i) r (theory s i))
    (world : World) :
    ∀ s, ∃ w, ¬ present w s := by
  intro s
  have both := pure_witness_representation_preserves_both_poles
    values (theory s) (fun r => ∃ w, present w s ↔ r) (pure s)
    (representation s) ⟨present world s, world, Iff.rfl⟩
  obtain ⟨w, agreement⟩ := both.2
  exact ⟨w, agreement.mp⟩

end WaslFasl.RealizationWitnessReconstruction

namespace WaslFasl.MultipleRootReconstruction

-- A variable effect forces a variable origin in any complete well-founded
-- sufficient account, even when there are multiple roots and joint premises.
theorem variation_reaches_variable_origin
    {World Fact : Type} (actual : World → Fact → Prop)
    (prior : Fact → Fact → Prop) (ranked : WellFounded prior)
    (origin : Fact → Prop) (first second : World)
    (decideSecond : DecidablePred (actual second))
    (decideGap : ∀ inputs : Fact → Prop,
      Decidable (∃ p, inputs p ∧ ¬ actual second p))
    (exhaustive : ∀ fact, actual first fact →
      origin fact ∨ ∃ inputs : Fact → Prop,
        (∀ p, inputs p → prior p fact ∧ actual first p) ∧
        ((∀ p, inputs p → actual second p) → actual second fact)) :
    ∀ fact, actual first fact → ¬ actual second fact →
      ∃ root, origin root ∧ actual first root ∧ ¬ actual second root := by
  intro fact
  induction fact using ranked.induction with
  | h fact earlier =>
    intro holds absent
    cases exhaustive fact holds with
    | inl basis => exact ⟨fact, basis, holds, absent⟩
    | inr derived =>
      obtain ⟨inputs, previous, sufficient⟩ := derived
      cases decideGap inputs with
      | isTrue gap =>
        obtain ⟨p, member, missing⟩ := gap
        obtain ⟨precedes, occurs⟩ := previous p member
        exact earlier p precedes occurs missing
      | isFalse noGap =>
        exfalso
        apply absent
        apply sufficient
        intro p member
        cases decideSecond p with
        | isTrue occurs => exact occurs
        | isFalse missing => exact False.elim (noGap ⟨p, member, missing⟩)

end WaslFasl.MultipleRootReconstruction

namespace WaslFasl.BookRecoveryAudit

open WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes

-- No hypothesis that the particular proposition is decidable or stable.
-- The established object calculus supplies the two cuts.
theorem q18_recovery (p : Prop) :
    PredicateSequent.{0} [] [(¬ ¬ p) → p] :=
  .impRight (.propositional (lk_step_eight Not Or p))

theorem q18_equivalence (p : Prop) :
    PredicateSequent.{0} [] [(¬ ¬ p) ↔ p] :=
  .iffRight (.propositional (lk_step_eight Not Or p))
    (.propositional (.negRight (.negLeft (.identity p))))

theorem q18_for_every_subject {A : Type} (p : A → Prop) :
    PredicateSequent.{0} [] [∀ x, (¬ ¬ p x) ↔ p x] :=
  .forallRight (fun x => q18_equivalence (p x))

-- Q9: the object calculus turns denial of universal presence into an
-- absence witness in the very same resource domain.
theorem q9_denied_necessity_has_witness {A : Type} (p : A → Prop) :
    PredicateSequent.{0} [] [(¬ (∀ x, True → p x)) → ∃ x, True ∧ ¬ p x] :=
  lk_counterexample_from_denied_universal (fun _ => True) p

end WaslFasl.BookRecoveryAudit

namespace WaslFasl.FoundationCutReconstruction

-- Requiring both directions of every local equation, rather than mere
-- closure, does not strengthen consequence from the given material.
theorem least_iff_all_exact_solutions {Node Rule : Type}
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node) :
    Least origin premise result target ↔
      (∀ accepted : Node → Prop,
        (∀ n, accepted n ↔ Step origin premise result accepted n) →
        accepted target) := by
  constructor
  · intro least accepted equations
    exact least accepted (fun n step => (equations n).mpr step)
  · intro exactConsequence
    exact exactConsequence (Least origin premise result)
      (least_is_exact_solution origin premise result)

end WaslFasl.FoundationCutReconstruction

namespace WaslFasl.FoundationCutReconstruction

open WaslFasl.PreliminariesTwoAudit

-- The least exact solution is precisely the domain generated by proof trees.
theorem least_iff_joint_derivation {Node Rule : Type}
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node) :
    Least origin premise result target ↔ JointDerivation origin premise result target := by
  constructor
  · intro least
    apply least
    intro n step
    cases step with
    | inl h => exact .grounded h
    | inr h =>
      obtain ⟨r, same, all⟩ := h
      cases same
      exact .transferred r all
  · intro derivation accepted closed
    induction derivation with
    | grounded basis => exact closed _ (Or.inl basis)
    | transferred rule _ inherited =>
      exact closed _ (Or.inr ⟨rule, rfl, inherited⟩)

-- Pointwise agreement with every exact solution is sufficient for a genuine
-- derivation, without an assumption of finite premises or finite height.
theorem exact_determination_iff_joint_derivation {Node Rule : Type}
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node) :
    (∀ accepted : Node → Prop,
      (∀ n, accepted n ↔ Step origin premise result accepted n) →
      accepted target) ↔ JointDerivation origin premise result target := by
  exact (least_iff_all_exact_solutions origin premise result target).symm.trans
    (least_iff_joint_derivation origin premise result target)

-- Every member of a uniquely determined exact solution is generated
-- from the material; the least solution provides the test.
theorem unique_exact_solution_is_generated {Node Rule : Type}
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (actual : Node → Prop)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (unique : ∀ other : Node → Prop,
      (∀ n, other n ↔ Step origin premise result other n) →
      ∀ n, actual n → other n) :
    ∀ n, actual n ↔ JointDerivation origin premise result n := by
  intro n
  constructor
  · intro h
    exact (least_iff_joint_derivation origin premise result n).mp
      (unique (Least origin premise result)
        (least_is_exact_solution origin premise result) n h)
  · intro derivation
    exact (least_iff_joint_derivation origin premise result n).mpr derivation
      actual (fun item step => (exactActual item).mpr step)

theorem unique_exact_solution_has_reaching_ground {Node Rule : Type}
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (actual : Node → Prop)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (unique : ∀ other : Node → Prop,
      (∀ n, other n ↔ Step origin premise result other n) →
      ∀ n, actual n → other n)
    (nonempty : ∀ rule, ∃ input, premise rule input) :
    ∀ n, actual n → ∃ basis, origin basis ∧ Reaches (JointLink premise result) basis n := by
  intro n h
  exact joint_consequence_has_reaching_ground nonempty
    (joint_consequence_iff_derivation.mpr
      ((unique_exact_solution_is_generated origin premise result actual exactActual unique n).mp h))

end WaslFasl.FoundationCutReconstruction

namespace WaslFasl.ExplicitDivisionAudit

-- Split each of the two predicates in each retained branch. The four leaves
-- are exactly the conjunctions of the original predicates and their negations.
theorem four_leaves {p q : Prop} (first : p ∨ ¬ p) (second : q ∨ ¬ q) :
    ((p ∧ q) ∨ (p ∧ ¬ q)) ∨ ((¬ p ∧ q) ∨ (¬ p ∧ ¬ q)) := by
  cases first with
  | inl hp =>
    cases second with
    | inl hq => exact Or.inl (Or.inl ⟨hp, hq⟩)
    | inr nq => exact Or.inl (Or.inr ⟨hp, nq⟩)
  | inr np =>
    cases second with
    | inl hq => exact Or.inr (Or.inl ⟨np, hq⟩)
    | inr nq => exact Or.inr (Or.inr ⟨np, nq⟩)

theorem no_outside_four_leaves {p q : Prop} (first : p ∨ ¬ p) (second : q ∨ ¬ q) :
    ¬ (¬ (p ∧ q) ∧ ¬ (p ∧ ¬ q) ∧ ¬ (¬ p ∧ q) ∧ ¬ (¬ p ∧ ¬ q)) := by
  intro outside
  rcases four_leaves first second with (a | b) | (c | d)
  · exact outside.1 a
  · exact outside.2.1 b
  · exact outside.2.2.1 c
  · exact outside.2.2.2 d

theorem eligible_and_not_complete_from_four_leaves {p q : Prop}
    (first : p ∨ ¬ p) (second : q ∨ ¬ q)
    (eligible : p) (noPriorCompletion : ¬ q) : p ∧ ¬ q := by
  rcases four_leaves first second with (a | b) | (c | d)
  · exact False.elim (noPriorCompletion a.2)
  · exact b
  · exact False.elim (c.1 eligible)
  · exact False.elim (d.1 eligible)

-- Prior 3: the least footprint generated by the dependencies actually used.
inductive UsedFootprint {A : Type} (used : A → Prop) (depends : A → A → Prop) : A → Prop where
  | direct {a} : used a → UsedFootprint used depends a
  | prerequisite {a b} : UsedFootprint used depends a → depends a b →
      UsedFootprint used depends b

theorem footprint_contains_every_used_dependency {A : Type}
    (used : A → Prop) (depends : A → A → Prop) (complete : A → Prop)
    (direct : ∀ a, used a → complete a)
    (closed : ∀ a b, complete a → depends a b → complete b) :
    ∀ a, UsedFootprint used depends a → complete a := by
  intro a member
  induction member with
  | direct h => exact direct _ h
  | prerequisite _ edge inherited => exact closed _ _ inherited edge

theorem no_outside_used_footprint {A : Type} (used : A → Prop)
    (depends : A → A → Prop) (complete : A → Prop)
    (direct : ∀ a, used a → complete a)
    (closed : ∀ a b, complete a → depends a b → complete b) :
    ¬ ∃ a, UsedFootprint used depends a ∧ ¬ complete a := by
  rintro ⟨a, member, outside⟩
  exact outside (footprint_contains_every_used_dependency used depends complete direct closed a member)

end WaslFasl.ExplicitDivisionAudit

namespace WaslFasl.MultipleRootReconstruction

-- Both directions of the stability test: stable actual roots suffice
-- for stable actual effects, and roots are included among the actual facts.
theorem stability_of_all_actual_facts_iff_stability_of_actual_origins
    {World Fact : Type} (actual : World → Fact → Prop)
    (prior : Fact → Fact → Prop) (ranked : WellFounded prior)
    (origin : Fact → Prop) (first second : World)
    (exhaustive : ∀ fact, actual first fact →
      origin fact ∨ ∃ inputs : Fact → Prop,
        (∀ p, inputs p → prior p fact ∧ actual first p) ∧
        ((∀ p, inputs p → actual second p) → actual second fact)) :
    (∀ f, actual first f → actual second f) ↔
      (∀ f, origin f → actual first f → actual second f) := by
  constructor
  · intro all f _ present
    exact all f present
  · intro roots f
    induction f using ranked.induction with
    | h f earlier =>
      intro present
      cases exhaustive f present with
      | inl basis => exact roots f basis present
      | inr derived =>
        obtain ⟨inputs, previous, sufficient⟩ := derived
        apply sufficient
        intro p member
        obtain ⟨precedes, occurs⟩ := previous p member
        exact earlier p precedes occurs

end WaslFasl.MultipleRootReconstruction

namespace WaslFasl.ArityAndErasureAudit

-- Arbitrarily long finite lists of argument types, with the actual
-- arguments retained in their order and in their own types.
def Slots : List Type → Type
  | [] => Unit
  | A :: tail => A × Slots tail

def BinaryReading (A : Type) (tail : List Type)
    (relation : Slots (A :: tail) → Prop) : A → Slots tail → Prop :=
  fun a rest => relation (a, rest)

theorem binary_reading_preserves_each_application
    (A : Type) (tail : List Type) (relation : Slots (A :: tail) → Prop)
    (args : Slots (A :: tail)) :
    BinaryReading A tail relation args.1 args.2 ↔ relation args := by
  cases args
  exact Iff.rfl

theorem binary_reading_preserves_universal_application
    (A : Type) (tail : List Type) (relation : Slots (A :: tail) → Prop) :
    (∀ args, relation args) ↔
      (∀ a rest, BinaryReading A tail relation a rest) := by
  constructor
  · intro all a rest
    exact all (a, rest)
  · intro all args
    exact (binary_reading_preserves_each_application A tail relation args).mp
      (all args.1 args.2)

theorem binary_reading_preserves_existential_application
    (A : Type) (tail : List Type) (relation : Slots (A :: tail) → Prop) :
    (∃ args, relation args) ↔
      (∃ a rest, BinaryReading A tail relation a rest) := by
  constructor
  · rintro ⟨args, h⟩
    exact ⟨args.1, args.2, (binary_reading_preserves_each_application A tail relation args).mpr h⟩
  · rintro ⟨a, rest, h⟩
    exact ⟨(a, rest), h⟩

-- A presentation with no argument cannot furnish an argument position.
-- Every other finite presentation admits the lossless binary reading.
theorem no_third_arity_shape (shape : List Type) :
    shape = [] ∨ ∃ (A : Type) (tail : List Type), shape = A :: tail := by
  cases shape with
  | nil => exact Or.inl rfl
  | cons A tail => exact Or.inr ⟨A, tail, rfl⟩

-- A proof calculus extended with names for already established materials.
-- Names never add a rule; erasure recovers the original proof object.
inductive PriorProof {Claim Rule : Type}
    (base : Claim → Prop) (premise : Rule → Claim → Prop)
    (result : Rule → Claim) : Claim → Prop where
  | given {c} : base c → PriorProof base premise result c
  | inferred (r : Rule) :
      (∀ c, premise r c → PriorProof base premise result c) →
      PriorProof base premise result (result r)

inductive NamedProof {Claim Rule Name : Type}
    (base : Claim → Prop) (premise : Rule → Claim → Prop)
    (result : Rule → Claim) (material : Name → Claim) : Claim → Prop where
  | given {c} : base c → NamedProof base premise result material c
  | inferred (r : Rule) :
      (∀ c, premise r c → NamedProof base premise result material c) →
      NamedProof base premise result material (result r)
  | named (n : Name) : NamedProof base premise result material (material n)

theorem erase_established_names {Claim Rule Name : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {material : Name → Claim}
    (established : ∀ n, PriorProof base premise result (material n))
    {c : Claim} (proof : NamedProof base premise result material c) :
    PriorProof base premise result c := by
  induction proof with
  | given h => exact .given h
  | inferred r _ inherited => exact .inferred r inherited
  | named n => exact established n

theorem old_proof_survives_introduction_of_names {Claim Rule Name : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} (material : Name → Claim)
    {c : Claim} (proof : PriorProof base premise result c) :
    NamedProof base premise result material c := by
  induction proof with
  | given h => exact .given h
  | inferred r _ inherited => exact .inferred r inherited

theorem established_names_are_conservative {Claim Rule Name : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {material : Name → Claim}
    (established : ∀ n, PriorProof base premise result (material n))
    (c : Claim) :
    NamedProof base premise result material c ↔ PriorProof base premise result c :=
  ⟨erase_established_names established, old_proof_survives_introduction_of_names material⟩

-- Splitting the two roles independently covers every removal of a role,
-- including preservation of neither, without supposing distinct individuals.
theorem two_roles_have_no_third_status {p q : Prop}
    (splitP : p ∨ ¬ p) (splitQ : q ∨ ¬ q) :
    ((p ∧ q) ∨ (p ∧ ¬ q)) ∨ ((¬ p ∧ q) ∨ (¬ p ∧ ¬ q)) :=
  WaslFasl.ExplicitDivisionAudit.four_leaves splitP splitQ

theorem removal_of_any_role_refutes_same_relation {R p q : Prop}
    (left : R → p) (right : R → q)
    (splitP : p ∨ ¬ p) (splitQ : q ∨ ¬ q) (holds : R) :
    (p ∧ q) ∧ ¬ (p ∧ ¬ q) ∧ ¬ (¬ p ∧ q) ∧ ¬ (¬ p ∧ ¬ q) := by
  have hp := left holds
  have hq := right holds
  refine ⟨?_, fun h => h.2 hq, fun h => h.1 hp, fun h => h.1 hp⟩
  rcases two_roles_have_no_third_status splitP splitQ with (a | b) | (c | d)
  · exact a
  · exact False.elim (b.2 hq)
  · exact False.elim (c.1 hp)
  · exact False.elim (d.1 hp)

end WaslFasl.ArityAndErasureAudit

namespace WaslFasl.JudgmentStructureAudit

def Correct (fact : Prop) : Bool → Prop
  | true => fact
  | false => ¬ fact

structure Context where
  fact : Prop
  first : Bool
  second : Bool

-- Two reports concerning the very same subject, predicate, and respect.
-- Soundness of both reports excludes opposing signs.
def goal (x : Context) : Prop :=
  Correct x.fact x.first → Correct x.fact x.second → x.first = x.second

def testFirst (x : Context) : Prop := x.first = true
def testSecond (x : Context) : Prop := x.second = true

theorem sign_split (b : Bool) : b = true ∨ ¬ b = true := by
  cases b with
  | false => exact Or.inr (fun h => nomatch h)
  | true => exact Or.inl rfl

theorem false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

theorem splitFirst (x : Context) (_h : ¬ goal x) :
    testFirst x ∨ ¬ testFirst x := sign_split x.first

theorem splitSecondYes (x : Context) (_h : (¬ goal x) ∧ testFirst x) :
    testSecond x ∨ ¬ testSecond x := sign_split x.second

theorem splitSecondNo (x : Context) (_h : (¬ goal x) ∧ ¬ testFirst x) :
    testSecond x ∨ ¬ testSecond x := sign_split x.second

theorem refuteBothAffirm (x : Context)
    (h : ((¬ goal x) ∧ testFirst x) ∧ testSecond x) : False := by
  apply h.1.1
  intro _ _
  exact h.1.2.trans h.2.symm

theorem refuteAffirmDeny (x : Context)
    (h : ((¬ goal x) ∧ testFirst x) ∧ ¬ testSecond x) : False := by
  apply h.1.1
  intro a b
  have firstSign : x.first = true := h.1.2
  have secondSign : x.second = false := false_of_not_true x.second h.2
  rw [firstSign] at a
  rw [secondSign] at b
  exact False.elim (b a)

theorem refuteDenyAffirm (x : Context)
    (h : ((¬ goal x) ∧ ¬ testFirst x) ∧ testSecond x) : False := by
  apply h.1.1
  intro a b
  have firstSign : x.first = false := false_of_not_true x.first h.1.2
  have secondSign : x.second = true := h.2
  rw [firstSign] at a
  rw [secondSign] at b
  exact False.elim (a b)

theorem refuteBothDeny (x : Context)
    (h : ((¬ goal x) ∧ ¬ testFirst x) ∧ ¬ testSecond x) : False := by
  apply h.1.1
  intro _ _
  exact (false_of_not_true x.first h.1.2).trans
    (false_of_not_true x.second h.2).symm

theorem recover (x : Context) (nn : ¬ ¬ goal x) : goal x := by
  intro a b
  by_cases eq : x.first = x.second
  · exact eq
  · exact False.elim (nn (fun g => eq (g a b)))

theorem correct_reports_agree (x : Context) : goal x := by
  apply recover
  intro denied
  cases splitFirst x denied with
  | inl a =>
    cases splitSecondYes x ⟨denied, a⟩ with
    | inl b => exact refuteBothAffirm x ⟨⟨denied, a⟩, b⟩
    | inr b => exact refuteAffirmDeny x ⟨⟨denied, a⟩, b⟩
  | inr a =>
    cases splitSecondNo x ⟨denied, a⟩ with
    | inl b => exact refuteDenyAffirm x ⟨⟨denied, a⟩, b⟩
    | inr b => exact refuteBothDeny x ⟨⟨denied, a⟩, b⟩

-- A system of accurate reports cannot remain accurate after permitting
-- actual contrary reports about the same judgment.
theorem noncontradiction_is_constitutive_of_correct_reports
    {Address : Type} (truth : Address → Prop)
    (reports : Address → Bool → Prop)
    (accurate : ∀ address sign, reports address sign → Correct (truth address) sign) :
    ∀ address, ¬ (reports address true ∧ reports address false) := by
  intro address both
  have eq := correct_reports_agree
    ⟨truth address, true, false⟩
    (accurate address true both.1) (accurate address false both.2)
  exact Bool.noConfusion eq

-- The same judgment admits no joint proof of a proposition and its denial.
-- This principle does not require either proposition to be true everywhere.
theorem same_judgment_no_both (p : Prop) : ¬ (p ∧ ¬ p) :=
  fun h => h.2 h.1

theorem reductio_uses_same_judgment_exclusion {p q : Prop}
    (hypotheticalAffirm : p → q) (hypotheticalDeny : p → ¬ q) :
    ¬ p := fun h => same_judgment_no_both q ⟨hypotheticalAffirm h, hypotheticalDeny h⟩

theorem correctness_at_each_resource_preserves_exclusion
    {Resource Address : Type} (truth : Resource → Address → Prop)
    (reports : Resource → Address → Bool → Prop)
    (accurate : ∀ r a sign, reports r a sign → Correct (truth r a) sign) :
    ∀ r a, ¬ (reports r a true ∧ reports r a false) :=
  fun r => noncontradiction_is_constitutive_of_correct_reports (truth r) (reports r) (accurate r)

end WaslFasl.JudgmentStructureAudit

namespace WaslFasl.NumericalExtentAudit

open WaslFasl.PreliminariesMinusOneAudit.DefenceRoutes

def FiniteCover (A : Type) : Prop :=
  ∃ xs : List A, ∀ a : A, a ∈ xs

def FreshBeyond (A : Type) : Prop :=
  ∀ xs : List A, ∃ a : A, ¬ a ∈ xs

def Distinct {A : Type} : List A → Prop
  | [] => True
  | a :: xs => (¬ a ∈ xs) ∧ Distinct xs

def Continuation {A : Type} (next : A → A → Prop) : Prop :=
  ∀ a, ∃ b, next a b

theorem fresh_refutes_finite_cover {A : Type} (fresh : FreshBeyond A) :
    ¬ FiniteCover A := by
  intro bound
  obtain ⟨xs, covers⟩ := bound
  obtain ⟨a, outside⟩ := fresh xs
  exact outside (covers a)

theorem no_cover_refutes_each_complete_list {A : Type} (unbounded : ¬ FiniteCover A)
    (xs : List A) : ¬ (∀ a : A, True → a ∈ xs) := by
  intro covers
  exact unbounded ⟨xs, fun a => covers a True.intro⟩

-- The witness step is a closed derivation in the book's established calculus.
theorem missing_member_in_book_calculus {A : Type} (xs : List A) :
    PredicateSequent.{0} [] [(¬ (∀ a : A, True → a ∈ xs)) →
      ∃ a : A, True ∧ ¬ a ∈ xs] :=
  lk_counterexample_from_denied_universal (fun _ => True) (fun a => a ∈ xs)

-- The semantic reading makes the previously established propositional
-- split explicit; no global classical axiom is introduced.
theorem unbounded_iff_fresh {A : Type} (split : ∀ p : Prop, p ∨ ¬ p) :
    (¬ FiniteCover A) ↔ FreshBeyond A := by
  constructor
  · intro unbounded xs
    cases split (∃ a : A, ¬ a ∈ xs) with
    | inl witness => exact witness
    | inr denied =>
      exfalso
      apply unbounded
      refine ⟨xs, ?_⟩
      intro a
      cases split (a ∈ xs) with
      | inl member => exact member
      | inr outside => exact False.elim (denied ⟨a, outside⟩)
  · exact fresh_refutes_finite_cover

-- Arbitrarily many distinct actual members can be selected finitely.
-- This induction uses no chosen temporal or causal successor relation.
theorem every_finite_number_of_distinct_members {A : Type}
    (fresh : FreshBeyond A) :
    ∀ n : Nat, ∃ xs : List A, Distinct xs ∧ xs.length = n := by
  intro n
  induction n with
  | zero => exact ⟨[], True.intro, rfl⟩
  | succ n ih =>
    obtain ⟨xs, distinct, len⟩ := ih
    obtain ⟨a, outside⟩ := fresh xs
    refine ⟨a :: xs, ⟨outside, distinct⟩, ?_⟩
    exact congrArg Nat.succ len

theorem cardinal_extent_unaffected_by_transition {A : Type}
    (_first _second : A → A → Prop) (unbounded : ¬ FiniteCover A) :
    ¬ FiniteCover A := unbounded

theorem no_outside_cardinality_and_continuation {A : Type}
    (next : A → A → Prop)
    (numberSplit : FiniteCover A ∨ ¬ FiniteCover A)
    (orderSplit : Continuation next ∨ ¬ Continuation next) :
    ¬ (¬ (FiniteCover A ∧ Continuation next) ∧
       ¬ (FiniteCover A ∧ ¬ Continuation next) ∧
       ¬ (¬ FiniteCover A ∧ Continuation next) ∧
       ¬ (¬ FiniteCover A ∧ ¬ Continuation next)) :=
  WaslFasl.ExplicitDivisionAudit.no_outside_four_leaves numberSplit orderSplit

theorem nonsequential_unbounded_domain_has_no_finite_cover {A : Type}
    (next : A → A → Prop) (unbounded : ¬ FiniteCover A)
    (noContinuation : ¬ Continuation next) :
    (¬ FiniteCover A) ∧ (¬ Continuation next) := by
  exact ⟨unbounded, noContinuation⟩

end WaslFasl.NumericalExtentAudit

namespace WaslFasl.ConnectionFourteenAudit

def Invariant {Stage State : Type} (state : Stage → State) : Prop :=
  ∀ a b, state a = state b

def VariableState {Stage State : Type} (state : Stage → State) : Prop :=
  ∃ a b, state a ≠ state b

theorem variability_refutes_invariance {Stage State : Type} (state : Stage → State)
    (varies : VariableState state) : ¬ Invariant state := by
  intro fixed
  obtain ⟨a, b, different⟩ := varies
  exact different (fixed a b)

theorem denied_variability_implies_invariance {Stage State : Type}
    (state : Stage → State) (split : ∀ a b, state a = state b ∨ state a ≠ state b)
    (noVariation : ¬ VariableState state) : Invariant state := by
  intro a b
  cases split a b with
  | inl same => exact same
  | inr different => exact False.elim (noVariation ⟨a, b, different⟩)

theorem no_outside_intrinsic_and_relational_variation
    {Stage State RelationState : Type} (state : Stage → State)
    (relationState : Stage → RelationState)
    (first : VariableState state ∨ ¬ VariableState state)
    (second : VariableState relationState ∨ ¬ VariableState relationState) :
    ¬ (¬ (VariableState state ∧ VariableState relationState) ∧
       ¬ (VariableState state ∧ ¬ VariableState relationState) ∧
       ¬ (¬ VariableState state ∧ VariableState relationState) ∧
       ¬ (¬ VariableState state ∧ ¬ VariableState relationState)) :=
  WaslFasl.ExplicitDivisionAudit.no_outside_four_leaves first second

theorem actual_source_may_be_invariant_with_variable_relation :
    ∃ (actual : Bool → Prop) (intrinsic relationState : Bool → Bool),
      (∀ s, actual s) ∧ Invariant intrinsic ∧ VariableState relationState := by
  refine ⟨fun _ => True, fun _ => false, fun s => s, ?_, ?_, ?_⟩
  · intro s
    exact True.intro
  · intro a b
    rfl
  · exact ⟨false, true, Bool.noConfusion⟩

theorem actual_source_cannot_strictly_ground_all_actuality
    {A : Type} (actual : A → Prop) (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a) :
    ¬ ∃ source, actual source ∧ (∀ item, actual item → prior source item) := by
  intro total
  obtain ⟨source, present, universal⟩ := total
  exact irrefl source (universal source present)

theorem effective_universal_source_impossible
    {A : Type} (actual : A → Prop) (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (efficacy : ∀ source item, prior source item → actual item → actual source)
    (inhabited : ∃ item, actual item) :
    ¬ ∃ source, ∀ item, actual item → prior source item := by
  intro total
  obtain ⟨source, universal⟩ := total
  obtain ⟨item, present⟩ := inhabited
  have sourcePresent := efficacy source item (universal item present) present
  exact irrefl source (universal source sourcePresent)

theorem a_distinct_actual_ground_need_not_precede_itself :
    ∃ (actual : Bool → Prop) (prior : Bool → Bool → Prop),
      (∀ a, actual a) ∧ (∀ a, ¬ prior a a) ∧
      (∀ a b c, prior a b → prior b c → prior a c) ∧ prior false true := by
  refine ⟨fun _ => True, fun a b => a = false ∧ b = true, ?_, ?_, ?_, ⟨rfl, rfl⟩⟩
  · intro a
    exact True.intro
  · intro a both
    exact Bool.noConfusion (both.1.symm.trans both.2)
  · intro a b c ab bc
    exact False.elim (Bool.noConfusion (ab.2.symm.trans bc.1))

theorem no_outside_actual_and_total_source {A : Type}
    (actual : A → Prop) (prior : A → A → Prop) (source : A)
    (first : actual source ∨ ¬ actual source)
    (second : (∀ item, actual item → prior source item) ∨
      ¬ (∀ item, actual item → prior source item)) :
    ¬ (¬ (actual source ∧ (∀ item, actual item → prior source item)) ∧
       ¬ (actual source ∧ ¬ (∀ item, actual item → prior source item)) ∧
       ¬ (¬ actual source ∧ (∀ item, actual item → prior source item)) ∧
       ¬ (¬ actual source ∧ ¬ (∀ item, actual item → prior source item))) :=
  WaslFasl.ExplicitDivisionAudit.no_outside_four_leaves first second

theorem no_actuality_without_source_actuality_for_strict_ground
    {A : Type} (actual : A → Prop) (prior : A → A → Prop)
    (efficacy : ∀ a b, prior a b → actual b → actual a)
    {a b : A} (missing : ¬ actual a) (effect : actual b) :
    ¬ prior a b := by
  intro edge
  exact missing (efficacy a b edge effect)

end WaslFasl.ConnectionFourteenAudit

namespace WaslFasl.SelectedOriginAudit

open WaslFasl.FoundationCutReconstruction

def Without {Node : Type} (origin : Node → Prop) (target : Node) : Node → Prop :=
  fun n => origin n ∧ n ≠ target

-- Delete only the selected independent base; retain every other base and rule.
-- The cut proof admits even rules with arbitrary simultaneous premises.
theorem selected_origin_removal {Node Rule : Type}
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (actual : Node → Prop) (target : Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (boundary : ∀ r, result r = target → premise r target) :
    ∃ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step (Without origin target) premise result alternate n) ∧
      (∀ n, origin n → n ≠ target → alternate n) ∧
      (∀ n, alternate n → actual n) ∧ ¬ alternate target := by
  let reduced := Without origin target
  have preserves : Closed reduced premise result actual := by
    intro n step
    apply (exactActual n).mpr
    rcases step with basis | ⟨r, same, all⟩
    · exact Or.inl basis.1
    · exact Or.inr ⟨r, same, all⟩
  have noBasis : ∀ n, n = target → ¬ reduced n := by
    intro n same basis
    exact basis.2 same
  have blocked : ∀ r, result r = target → ∃ p, premise r p ∧ p = target := by
    intro r same
    exact ⟨target, boundary r same, rfl⟩
  have complement := cut_complement_is_closed reduced premise result
    (fun n => n = target) noBasis blocked
  refine ⟨Least reduced premise result, least_is_exact_solution reduced premise result,
    ?_, ?_, ?_⟩
  · intro n basis different
    exact least_closed reduced premise result n (Or.inl ⟨basis, different⟩)
  · intro n member
    exact member actual preserves
  · intro member
    exact member (fun n => n ≠ target) complement rfl

theorem selected_origin_has_both_solution_witnesses {Node Rule : Type}
    (origin : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (actual : Node → Prop) (target : Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (basis : origin target)
    (boundary : ∀ r, result r = target → premise r target) :
    actual target ∧ ∃ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step (Without origin target) premise result alternate n) ∧
      (∀ n, origin n → n ≠ target → alternate n) ∧
      (∀ n, alternate n → actual n) ∧ ¬ alternate target := by
  exact ⟨(exactActual target).mpr (Or.inl basis),
    selected_origin_removal origin premise result actual target exactActual boundary⟩

-- In a family of actual exact solutions, a root with no incoming rule
-- is present in every resource exactly when it is in every resource's base.
theorem independent_root_presence_iff_basis {World Node Rule : Type}
    (origin actual : World → Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node)
    (exactActual : ∀ w n, actual w n ↔ Step (origin w) premise result (actual w) n)
    (noIncoming : ∀ r, result r ≠ target) :
    ∀ w, actual w target ↔ origin w target := by
  intro w
  constructor
  · intro present
    rcases (exactActual w target).mp present with basis | ⟨r, same, _⟩
    · exact basis
    · exact False.elim (noIncoming r same)
  · intro basis
    exact (exactActual w target).mpr (Or.inl basis)

theorem independent_root_necessity_iff_common_basis {World Node Rule : Type}
    (origin actual : World → Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node)
    (exactActual : ∀ w n, actual w n ↔ Step (origin w) premise result (actual w) n)
    (noIncoming : ∀ r, result r ≠ target) :
    (∀ w, actual w target) ↔ (∀ w, origin w target) := by
  constructor
  · intro all w
    exact (independent_root_presence_iff_basis origin actual premise result target exactActual noIncoming w).mp (all w)
  · intro all w
    exact (independent_root_presence_iff_basis origin actual premise result target exactActual noIncoming w).mpr (all w)

end WaslFasl.SelectedOriginAudit


namespace WaslFasl.NineTwentyThreeDivision

open WaslFasl.FoundationCutReconstruction
open WaslFasl.SelectedOriginAudit

def PositiveNecessity {W : Type} (holds : W → Prop) : Prop := ∀ w, holds w
def NegativeNecessity {W : Type} (holds : W → Prop) : Prop := ∀ w, ¬ holds w

theorem no_outside_modal_division {W : Type} (holds : W → Prop)
    (first : PositiveNecessity holds ∨ ¬ PositiveNecessity holds)
    (second : NegativeNecessity holds ∨ ¬ NegativeNecessity holds) :
    ¬ (¬ (PositiveNecessity holds ∧ NegativeNecessity holds) ∧
       ¬ (PositiveNecessity holds ∧ ¬ NegativeNecessity holds) ∧
       ¬ (¬ PositiveNecessity holds ∧ NegativeNecessity holds) ∧
       ¬ (¬ PositiveNecessity holds ∧ ¬ NegativeNecessity holds)) :=
  WaslFasl.ExplicitDivisionAudit.no_outside_four_leaves first second

theorem both_modal_necessities_impossible {W : Type} (holds : W → Prop)
    (w : W) : ¬ (PositiveNecessity holds ∧ NegativeNecessity holds) :=
  fun h => h.2 w (h.1 w)

theorem witnesses_refute_three_modal_leaves {W : Type} (holds : W → Prop)
    (first : PositiveNecessity holds ∨ ¬ PositiveNecessity holds)
    (second : NegativeNecessity holds ∨ ¬ NegativeNecessity holds)
    {a b : W} (positive : holds a) (negative : ¬ holds b) :
    ¬ PositiveNecessity holds ∧ ¬ NegativeNecessity holds := by
  rcases WaslFasl.ExplicitDivisionAudit.four_leaves first second with (ab | an) | (nb | nn)
  · exact False.elim (ab.2 a positive)
  · exact False.elim (negative (an.1 b))
  · exact False.elim (nb.2 a positive)
  · exact nn

theorem witnesses_transfer_through_same_subject {W R : Type}
    (holds : W → Prop) (represented : R → Prop)
    (realize : ∀ r, ∃ w, holds w ↔ represented r)
    {a b : R} (positive : represented a) (negative : ¬ represented b) :
    (∃ w, holds w) ∧ (∃ w, ¬ holds w) := by
  obtain ⟨w, eqw⟩ := realize a
  obtain ⟨v, eqv⟩ := realize b
  exact ⟨⟨w, eqw.mpr positive⟩, ⟨v, fun h => negative (eqv.mp h)⟩⟩

theorem realized_poles_exclude_necessities {W R : Type}
    (holds : W → Prop) (represented : R → Prop)
    (realize : ∀ r, ∃ w, holds w ↔ represented r)
    {a b : R} (positive : represented a) (negative : ¬ represented b) :
    ¬ PositiveNecessity holds ∧ ¬ NegativeNecessity holds := by
  obtain ⟨⟨w, hw⟩, ⟨v, hv⟩⟩ :=
    witnesses_transfer_through_same_subject holds represented realize positive negative
  exact ⟨fun h => hv (h v), fun h => h w hw⟩

-- A rule need not mention the selected origin if some other premise
-- already fails in the actual solution. Only active rules matter.
theorem active_boundary_removal {Node Rule : Type}
    (origin actual : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (blocked : ∀ r, result r = target →
      ¬ (∀ p, premise r p → actual p ∧ p ≠ target)) :
    ∃ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step (Without origin target) premise result alternate n) ∧
      (∀ n, origin n → n ≠ target → alternate n) ∧
      (∀ n, alternate n → actual n) ∧ ¬ alternate target := by
  let reduced := Without origin target
  have closed : Closed reduced premise result (fun n => actual n ∧ n ≠ target) := by
    intro n step
    rcases step with basis | ⟨r, same, all⟩
    · exact ⟨(exactActual n).mpr (Or.inl basis.1), basis.2⟩
    · refine ⟨(exactActual n).mpr (Or.inr ⟨r, same, fun p hp => (all p hp).1⟩), ?_⟩
      intro equal
      exact blocked r (same.trans equal) all
  refine ⟨Least reduced premise result, least_is_exact_solution reduced premise result,
    ?_, ?_, ?_⟩
  · intro n basis different
    exact least_closed reduced premise result n (Or.inl ⟨basis, different⟩)
  · intro n member
    exact (member _ closed).1
  · intro member
    exact (member _ closed).2 rfl

-- Converse in the exact reduced solution itself, without finite rules.
theorem reduced_root_absence_iff_no_supported_rule {Node Rule : Type}
    (origin alternate : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node)
    (equations : ∀ n, alternate n ↔ Step (Without origin target) premise result alternate n) :
    ¬ alternate target ↔
      ¬ ∃ r, result r = target ∧ ∀ p, premise r p → alternate p := by
  constructor
  · intro missing supports
    exact missing ((equations target).mpr (Or.inr supports))
  · intro noRule present
    rcases (equations target).mp present with basis | supports
    · exact basis.2 rfl
    · exact noRule supports

theorem no_outside_basis_and_support {Node Rule : Type}
    (origin accepted : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (target : Node)
    (first : origin target ∨ ¬ origin target)
    (second : (∃ r, result r = target ∧ ∀ p, premise r p → accepted p) ∨
      ¬ (∃ r, result r = target ∧ ∀ p, premise r p → accepted p)) :
    ¬ (¬ (origin target ∧ (∃ r, result r = target ∧ ∀ p, premise r p → accepted p)) ∧
       ¬ (origin target ∧ ¬ (∃ r, result r = target ∧ ∀ p, premise r p → accepted p)) ∧
       ¬ (¬ origin target ∧ (∃ r, result r = target ∧ ∀ p, premise r p → accepted p)) ∧
       ¬ (¬ origin target ∧ ¬ (∃ r, result r = target ∧ ∀ p, premise r p → accepted p))) :=
  WaslFasl.ExplicitDivisionAudit.no_outside_four_leaves first second

end WaslFasl.NineTwentyThreeDivision


namespace WaslFasl.OnticWitnessAudit

open WaslFasl.FoundationCutReconstruction
open WaslFasl.SelectedOriginAudit

inductive Node where
  | base
  | gate
  | effect

def basis (w : Bool) : Node → Prop
  | .base => True
  | .gate => w = true
  | .effect => False

def occurs (w : Bool) : Node → Prop
  | .base => True
  | .gate => w = true
  | .effect => w = true

def inputs (_ : Unit) : Node → Prop
  | .base => True
  | .gate => True
  | .effect => False

def output (_ : Unit) : Node := .effect

theorem all_ontic_resources_satisfy_exact_equations (w : Bool) (n : Node) :
    occurs w n ↔ Step (basis w) inputs output (occurs w) n := by
  cases n with
  | base =>
    exact ⟨fun _ => Or.inl True.intro, fun _ => True.intro⟩
  | gate =>
    constructor
    · intro holds
      exact Or.inl holds
    · intro step
      rcases step with holds | ⟨r, same, _⟩
      · exact holds
      · exact False.elim (Node.noConfusion same)
  | effect =>
    constructor
    · intro holds
      apply Or.inr
      refine ⟨(), rfl, ?_⟩
      intro p member
      cases p with
      | base => exact True.intro
      | gate => exact holds
      | effect => exact False.elim member
    · intro step
      rcases step with impossible | ⟨r, _, all⟩
      · exact False.elim impossible
      · exact all .gate True.intro

theorem fixed_origin_and_variable_joint_effect :
    (∀ w, occurs w .base) ∧ occurs true .effect ∧ ¬ occurs false .effect ∧
      (∀ r, output r ≠ .base) := by
  exact ⟨fun _ => True.intro, rfl, Bool.noConfusion,
    fun _ same => Node.noConfusion same⟩

theorem exact_reduced_solution_preserves_other_origins_but_not_base :
    ∃ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step (Without (basis true) .base) inputs output alternate n) ∧
      (∀ n, basis true n → n ≠ .base → alternate n) ∧
      (∀ n, alternate n → occurs true n) ∧ ¬ alternate .base := by
  apply WaslFasl.NineTwentyThreeDivision.active_boundary_removal
    (basis true) (occurs true) inputs output .base
    (all_ontic_resources_satisfy_exact_equations true)
  intro r same _
  exact Node.noConfusion same

theorem exact_reduced_witness_does_not_force_ontic_correspondence :
    ∃ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step (Without (basis true) .base) inputs output alternate n) ∧
      (∀ n, basis true n → n ≠ .base → alternate n) ∧
      (∀ n, alternate n → occurs true n) ∧ ¬ alternate .base ∧
      ¬ (∃ w : Bool, ∀ n, occurs w n ↔ alternate n) := by
  obtain ⟨alternate, equations, preserves, subset, missing⟩ :=
    exact_reduced_solution_preserves_other_origins_but_not_base
  refine ⟨alternate, equations, preserves, subset, missing, ?_⟩
  intro ⟨w, agrees⟩
  exact missing ((agrees .base).mp True.intro)

-- A reduced witness of this kind cannot prove the universal transport rule.
theorem transport_rule_refuted_in_joint_equation_model :
    ¬ (∀ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step (Without (basis true) .base) inputs output alternate n) →
      (∃ w : Bool, ∀ n, occurs w n ↔ alternate n)) := by
  intro transport
  obtain ⟨alternate, eqs, _, _, _, excluded⟩ :=
    exact_reduced_witness_does_not_force_ontic_correspondence
  exact excluded (transport alternate eqs)

end WaslFasl.OnticWitnessAudit

namespace WaslFasl.EverySufficientBasisAudit

open WaslFasl.FoundationCutReconstruction

-- Every resource that retains a sufficient basis and the very same rules
-- retains its consequence, whether or not the whole rule graph is ranked.
theorem no_sufficient_basis_wholly_present
    {Node Rule : Type} (support : Node → Prop)
    (premise : Rule → Node → Prop) (result : Rule → Node)
    (later : Node → Prop)
    (preservesRules : ∀ r, (∀ p, premise r p → later p) → later (result r))
    {effect : Node} (derived : Least support premise result effect)
    (absent : ¬ later effect) :
    ¬ (∀ n, support n → later n) := by
  intro all
  apply absent
  apply derived later
  intro n step
  rcases step with basis | ⟨r, same, premises⟩
  · exact all n basis
  · exact same ▸ preservesRules r premises

theorem every_sufficient_basis_has_missing_origin
    {Node Rule : Type} (support : Node → Prop)
    (premise : Rule → Node → Prop) (result : Rule → Node)
    (later : Node → Prop)
    (preservesRules : ∀ r, (∀ p, premise r p → later p) → later (result r))
    (split : ∀ q : Prop, q ∨ ¬ q)
    {effect : Node} (derived : Least support premise result effect)
    (absent : ¬ later effect) :
    ∃ n, support n ∧ ¬ later n := by
  cases split (∃ n, support n ∧ ¬ later n) with
  | inl witness => exact witness
  | inr denied =>
    exfalso
    apply no_sufficient_basis_wholly_present support premise result later
      preservesRules derived absent
    intro n basis
    cases split (later n) with
    | inl holds => exact holds
    | inr missing => exact False.elim (denied ⟨n, basis, missing⟩)

-- The quantifier ranges over every sufficient collection of actual roots,
-- not merely one selected chain; the missing root is distinct from a fixed root.
theorem every_sufficient_basis_has_distinct_variable_origin
    {World Node Rule : Type}
    (origin : Node → Prop) (actual : World → Node → Prop)
    (premise : Rule → Node → Prop) (result : Rule → Node)
    (first second : World) (fixed effect : Node)
    (preservesRules : ∀ r, (∀ p, premise r p → actual second p) → actual second (result r))
    (split : ∀ q : Prop, q ∨ ¬ q)
    (stable : ∀ w, actual w fixed) (absent : ¬ actual second effect) :
    ∀ support : Node → Prop,
      (∀ n, support n → origin n ∧ actual first n) →
      Least support premise result effect →
      ∃ n, support n ∧ origin n ∧ actual first n ∧ ¬ actual second n ∧ n ≠ fixed := by
  intro support included derived
  obtain ⟨n, member, missing⟩ :=
    every_sufficient_basis_has_missing_origin support premise result (actual second)
      preservesRules split derived absent
  obtain ⟨basis, present⟩ := included n member
  refine ⟨n, member, basis, present, missing, ?_⟩
  intro same
  exact missing (same.symm ▸ stable second)

theorem stable_origins_cannot_derive_variable_effect
    {World Node Rule : Type}
    (origin : Node → Prop) (actual : World → Node → Prop)
    (premise : Rule → Node → Prop) (result : Rule → Node)
    (second : World) (effect : Node)
    (preservesRules : ∀ r, (∀ p, premise r p → actual second p) → actual second (result r))
    (absent : ¬ actual second effect) :
    ¬ Least (fun n => origin n ∧ ∀ w, actual w n) premise result effect := by
  intro derived
  exact no_sufficient_basis_wholly_present _ premise result (actual second)
    preservesRules derived absent (fun _ h => h.2 second)

end WaslFasl.EverySufficientBasisAudit

namespace WaslFasl.FirstTenAudit

open WaslFasl.FoundationCutReconstruction
open WaslFasl.PreliminariesTwoAudit

-- Arbitrarily indexed, heterogeneously typed inputs, without finiteness.
theorem two_roles_recover_each_input {I : Type} {A : I → Type}
    (first : I) (a b : ∀ i, A i)
    (split : ∀ i : I, i = first ∨ i ≠ first)
    (head : a first = b first)
    (rest : ∀ i, i ≠ first → a i = b i) :
    ∀ i, a i = b i := by
  intro i
  cases split i with
  | inl same => cases same; exact head
  | inr different => exact rest i different

theorem indexed_relation_preserves_two_roles {I : Type} {A : I → Type}
    (first : I) (a b : ∀ i, A i) (relation : (∀ i, A i) → Prop)
    (split : ∀ i : I, i = first ∨ i ≠ first)
    (head : a first = b first)
    (rest : ∀ i, i ≠ first → a i = b i)
    (congruent : ∀ x y, (∀ i, x i = y i) → (relation x ↔ relation y)) :
    relation a ↔ relation b :=
  congruent a b (two_roles_recover_each_input first a b split head rest)

theorem all_indexed_inputs_iff_two_roles {I : Type}
    (first : I) (holds : I → Prop)
    (split : ∀ i : I, i = first ∨ i ≠ first) :
    (∀ i, holds i) ↔ (holds first ∧ ∀ i, i ≠ first → holds i) := by
  constructor
  · intro all
    exact ⟨all first, fun i _ => all i⟩
  · intro h i
    cases split i with
    | inl same => exact same.symm ▸ h.1
    | inr different => exact h.2 i different

theorem some_indexed_input_iff_two_roles {I : Type}
    (first : I) (holds : I → Prop)
    (split : ∀ i : I, i = first ∨ i ≠ first) :
    (∃ i, holds i) ↔ (holds first ∨ ∃ i, i ≠ first ∧ holds i) := by
  constructor
  · rintro ⟨i, hi⟩
    cases split i with
    | inl same => exact Or.inl (same ▸ hi)
    | inr different => exact Or.inr ⟨i, different, hi⟩
  · intro h
    cases h with
    | inl hf => exact ⟨first, hf⟩
    | inr hr =>
      obtain ⟨i, _, hi⟩ := hr
      exact ⟨i, hi⟩

-- Preservation of content cannot alone constitute a complete acquired form.
theorem prior_content_cannot_suffice_for_complete_acquisition
    {Resource : Type} (content acquisition complete : Resource → Prop)
    (before : Resource)
    (formRequiresAct : ∀ r, complete r → acquisition r)
    (priorContent : content before) (noPriorAcquisition : ¬ acquisition before) :
    ¬ (∀ r, content r → complete r) := by
  intro sufficient
  exact noPriorAcquisition (formRequiresAct before (sufficient before priorContent))

-- A relative barrier only tests rules whose premises are all actual.
-- This handles arbitrary collections of actual facts and arbitrary rule arity.
def RelativeBarrier {Node Rule : Type}
    (origin actual cut : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) : Prop :=
  (∀ n, cut n → actual n ∧ ¬ origin n) ∧
  (∀ r, cut (result r) → (∀ p, premise r p → actual p) →
    ∃ p, premise r p ∧ cut p)

theorem relative_barrier_complement_closed {Node Rule : Type}
    (origin actual cut : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (barrier : RelativeBarrier origin actual cut premise result) :
    Closed origin premise result (fun n => actual n ∧ ¬ cut n) := by
  intro n step
  rcases step with basis | ⟨r, same, all⟩
  · exact ⟨(exactActual n).mpr (Or.inl basis),
      fun inside => (barrier.1 n inside).2 basis⟩
  · have allActual : ∀ p, premise r p → actual p :=
      fun p hp => (all p hp).1
    refine ⟨(exactActual n).mpr (Or.inr ⟨r, same, allActual⟩), ?_⟩
    intro inside
    obtain ⟨q, member, insideQ⟩ := barrier.2 r (same.symm ▸ inside) allActual
    exact (all q member).2 insideQ

theorem relative_barrier_excludes_generated_fact {Node Rule : Type}
    (origin actual cut : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (barrier : RelativeBarrier origin actual cut premise result)
    {target : Node} (inside : cut target) :
    ¬ Least origin premise result target := by
  intro generated
  exact (generated _ (relative_barrier_complement_closed origin actual cut premise result exactActual barrier)).2 inside

theorem nongenerated_actual_facts_form_relative_barrier {Node Rule : Type}
    (origin actual : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    RelativeBarrier origin actual (fun n => actual n ∧ ¬ Least origin premise result n) premise result := by
  constructor
  · intro n inside
    refine ⟨inside.1, ?_⟩
    intro basis
    exact inside.2 (least_closed origin premise result n (Or.inl basis))
  · intro r inside allActual
    cases split (∃ p, premise r p ∧ (actual p ∧ ¬ Least origin premise result p)) with
    | inl witness => exact witness
    | inr denied =>
      exfalso
      apply inside.2
      apply least_closed origin premise result
      refine Or.inr ⟨r, rfl, ?_⟩
      intro q hq
      cases split (Least origin premise result q) with
      | inl generated => exact generated
      | inr missing => exact False.elim (denied ⟨q, hq, allActual q hq, missing⟩)

theorem generated_fact_iff_no_relative_barrier {Node Rule : Type}
    (origin actual : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (split : ∀ q : Prop, q ∨ ¬ q)
    {target : Node} (present : actual target) :
    Least origin premise result target ↔
      (∀ cut : Node → Prop, RelativeBarrier origin actual cut premise result → ¬ cut target) := by
  constructor
  · intro generated cut barrier inside
    exact relative_barrier_excludes_generated_fact origin actual cut premise result exactActual barrier inside generated
  · intro excludes
    cases split (Least origin premise result target) with
    | inl generated => exact generated
    | inr missing =>
      exact False.elim (excludes _
        (nongenerated_actual_facts_form_relative_barrier origin actual premise result split)
        ⟨present, missing⟩)

theorem no_relative_barrier_yields_reaching_origin {Node Rule : Type}
    (origin actual : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (split : ∀ q : Prop, q ∨ ¬ q)
    (nonempty : ∀ r, ∃ p, premise r p)
    {target : Node} (present : actual target)
    (excludes : ∀ cut : Node → Prop, RelativeBarrier origin actual cut premise result → ¬ cut target) :
    ∃ basis, origin basis ∧ Reaches (JointLink premise result) basis target := by
  have least := (generated_fact_iff_no_relative_barrier origin actual premise result exactActual split present).mpr excludes
  exact joint_consequence_has_reaching_ground nonempty
    (joint_consequence_iff_derivation.mpr
      ((least_iff_joint_derivation origin premise result target).mp least))

theorem relative_barrier_yields_exact_opposite_witnesses {Node Rule : Type}
    (origin actual cut : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node)
    (exactActual : ∀ n, actual n ↔ Step origin premise result actual n)
    (barrier : RelativeBarrier origin actual cut premise result)
    {target : Node} (inside : cut target) :
    actual target ∧ ∃ alternate : Node → Prop,
      (∀ n, alternate n ↔ Step origin premise result alternate n) ∧
      (∀ n, alternate n → actual n) ∧ ¬ alternate target := by
  refine ⟨(barrier.1 target inside).1, Least origin premise result,
    least_is_exact_solution origin premise result, ?_, ?_⟩
  · intro n generated
    exact generated actual (fun x step => (exactActual x).mpr step)
  · exact relative_barrier_excludes_generated_fact origin actual cut premise result exactActual barrier inside

-- A verdict is wholly determined by the recorded material iff every pair
-- of resources with the same material has the same truth value.
theorem criterion_factorization_iff_invariance {Resource Material : Type}
    (material : Resource → Material) (verdict : Resource → Prop) :
    (∃ test : Material → Prop, ∀ r, verdict r ↔ test (material r)) ↔
    (∀ r s, material r = material s → (verdict r ↔ verdict s)) := by
  constructor
  · rintro ⟨test, exactTest⟩ r s same
    constructor
    · intro yes
      exact (exactTest s).mpr (same ▸ (exactTest r).mp yes)
    · intro yes
      exact (exactTest r).mpr (same.symm ▸ (exactTest s).mp yes)
  · intro invariant
    refine ⟨fun m => ∃ r, material r = m ∧ verdict r, ?_⟩
    intro r
    constructor
    · intro yes
      exact ⟨r, rfl, yes⟩
    · rintro ⟨s, same, yes⟩
      exact (invariant s r same).mp yes

theorem collective_material_disagreement_refutes_factorization
    {Resource Material : Type} (material : Resource → Material)
    (verdict : Resource → Prop) (first second : Resource)
    (same : material first = material second)
    (yes : verdict first) (no : ¬ verdict second) :
    ¬ (∃ test : Material → Prop, ∀ r, verdict r ↔ test (material r)) := by
  intro factors
  exact no (((criterion_factorization_iff_invariance material verdict).mp factors first second same).mp yes)

theorem distinct_bearers_require_distinct_bearer_indexed_instances
    {Bearer Instance : Type} (owner : Instance → Bearer)
    (a b : Bearer) (i j : Instance) (different : a ≠ b)
    (ownsI : owner i = a) (ownsJ : owner j = b) : i ≠ j := by
  intro same
  exact different (ownsI.symm.trans ((congrArg owner same).trans ownsJ))

end WaslFasl.FirstTenAudit

namespace WaslFasl.ConnectionsOneToFiveAudit

-- W1: the same determinate judgment has opposite obtaining states.
theorem distinct_judgment_stages {Stage : Type} (obtains : Stage → Prop)
    (before after : Stage) (notBefore : ¬ obtains before) (atAfter : obtains after) :
    before ≠ after := by
  intro same
  exact notBefore (same.symm ▸ atAfter)

theorem actual_transition_refutes_universal_immutability {Stage : Type}
    (obtains : Stage → Prop) (prior : Stage → Stage → Prop)
    (before after : Stage) (ordered : prior before after)
    (notBefore : ¬ obtains before) (atAfter : obtains after) :
    ¬ (∀ x y, prior x y → (obtains x ↔ obtains y)) := by
  intro fixed
  exact notBefore ((fixed before after ordered).mpr atAfter)

-- A rank relation alone need not give a missing earlier obtaining.
theorem rank_without_change_countermodel :
    ∃ obtains : Bool → Prop, obtains true ∧ obtains false := by
  exact ⟨fun _ => True, True.intro, True.intro⟩

-- W2: arbitrary bounds; no numerical or successor assumptions.
theorem no_cover_iff_every_bound_misses {Item Bound : Type}
    (member : Item → Prop) (covers : Bound → Item → Prop)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    (¬ ∃ b, ∀ x, member x → covers b x) ↔
      (∀ b, ∃ x, member x ∧ ¬ covers b x) := by
  constructor
  · intro unbounded b
    cases split (∃ x, member x ∧ ¬ covers b x) with
    | inl witness => exact witness
    | inr denied =>
      exfalso
      apply unbounded
      refine ⟨b, ?_⟩
      intro x hx
      cases split (covers b x) with
      | inl yes => exact yes
      | inr no => exact False.elim (denied ⟨x, hx, no⟩)
  · intro witnesses bounded
    obtain ⟨b, all⟩ := bounded
    obtain ⟨x, hx, outside⟩ := witnesses b
    exact outside (all x hx)

-- W3: one conserved bearer, with presence and loss in the same respects.
theorem preserved_bearer_distinct_from_forms {Node : Type}
    (earlier later : Node → Prop) (bearer lost gained : Node)
    (hasEarlier : earlier bearer) (hasLater : later bearer)
    (lostAbsent : ¬ later lost) (gainedAbsent : ¬ earlier gained) :
    bearer ≠ lost ∧ bearer ≠ gained := by
  constructor
  · intro same
    exact lostAbsent (same ▸ hasLater)
  · intro same
    exact gainedAbsent (same ▸ hasEarlier)

-- A single relation can connect two distinct endpoints.
theorem related_endpoints_without_identity :
    ∃ linked : Bool → Bool → Prop, linked false true ∧ false ≠ true := by
  exact ⟨fun x y => x = false ∧ y = true, ⟨rfl, rfl⟩, by decide⟩

-- W4: shared intentional content defeats individuation by a single act.
theorem shared_content_refutes_injective_individuation {Act Content : Type}
    (content : Act → Content) (a b : Act) (different : a ≠ b)
    (sameContent : content a = content b) :
    ¬ (∀ x y, content x = content y → x = y) := by
  intro individuates
  exact different (individuates a b sameContent)

theorem shared_content_without_external_witness :
    ∃ (content : Bool → Unit) (external : Unit → Prop),
      false ≠ true ∧ content false = content true ∧
        ¬ ∃ c, external c := by
  refine ⟨fun _ => (), fun _ => False, by decide, rfl, ?_⟩
  intro h
  obtain ⟨c, absent⟩ := h
  exact absent

-- W5: a real difference in a fixed predicate refutes identity.
theorem same_respect_difference_refutes_identity {Node : Type}
    (fact : Node → Prop) (a b : Node) (present : fact a)
    (absent : ¬ fact b) : a ≠ b := by
  intro same
  exact absent (same ▸ present)

theorem different_appearances_without_distinct_referents :
    ∃ ref : Bool → Unit, false ≠ true ∧ ref false = ref true := by
  exact ⟨fun _ => (), by decide, rfl⟩

end WaslFasl.ConnectionsOneToFiveAudit

namespace WaslFasl.DialecticalObligationAudit

theorem identity_of_reference {R : Type} (D : R → R → Prop)
    (w : ∃ a b, D a b ∧ a ≠ b) : ¬ ∀ a b, D a b → a = b := by
  intro h
  obtain ⟨a,b,d,n⟩ := w
  exact n (h a b d)

theorem complete_cause {W : Type} (B E : W → Prop)
    (h : ∀ w, B w → E w) : ¬ ∃ w, B w ∧ ¬ E w := by
  intro c
  obtain ⟨w,b,n⟩ := c
  exact n (h w b)

theorem consistent_basis {W : Type} (B M : W → Prop)
    (w : ∃ x, B x) (h : ∀ x, B x → M x) :
    ¬ ∀ x, B x → ¬ M x := by
  intro n
  obtain ⟨x,b⟩ := w
  exact n x b (h x b)

theorem cut_basis {W : Type} (B T M : W → Prop)
    (i : ∀ x, B x → T x) (h : ∀ x, B x → M x)
    (n : ∀ x, B x → T x → ¬ M x) : ¬ ∃ x, B x := by
  intro w
  obtain ⟨x,b⟩ := w
  exact n x b (i x b) (h x b)

theorem no_consistent_reply {W : Type} (B T M : W → Prop)
    (h : ∀ x, B x → M x) (n : ∀ x, B x → T x → ¬ M x) :
    ¬ ∃ x, B x ∧ T x := by
  intro w
  obtain ⟨x,b,t⟩ := w
  exact n x b t (h x b)

theorem effect_deficiency {W : Type} (E L D : W → Prop)
    (h : ∀ x, E x → L x) (k : ∀ x, L x → D x) :
    ∀ x, E x → D x := by
  intro x e
  exact k x (h x e)

theorem common_identity {R : Type} (s t a : R)
    (n : s ≠ t) : ¬ (s = a ∧ t = a) := by
  intro h
  exact n (h.1.trans h.2.symm)

theorem strict_no_cycle {N : Type} (before : N → N → Prop)
    (i : ∀ n, ¬ before n n)
    (t : ∀ a b c, before a b → before b c → before a c) :
    ∀ a b, before a b → ¬ before b a := by
  intro a b ab ba
  exact i a (t a b a ab ba)

theorem strict_order_unbounded :
    (∀ n : Nat, ∃ m : Nat, n < m) ∧
    (∀ n : Nat, ¬ n < n) ∧
    (∀ a b c : Nat, a < b → b < c → a < c) := by
  exact ⟨fun n => ⟨n+1, Nat.lt_succ_self n⟩, Nat.lt_irrefl, fun _ _ _ h k => Nat.lt_trans h k⟩

theorem fixed_basis {W : Type} (B E : W → Prop)
    (h : ∀ w, B w → E w) (b : ∀ w, B w) :
    ¬ ∃ w, ¬ E w := by
  intro c
  obtain ⟨w,n⟩ := c
  exact n (h w (b w))

theorem distinct_encoding {R C : Type} (encode : R → C) (decode : C → R)
    (h : ∀ a, decode (encode a) = a) {a b : R} (n : a ≠ b) :
    encode a ≠ encode b := by
  intro e
  exact n ((h a).symm.trans ((congrArg decode e).trans (h b)))

theorem identity_division {R : Type} (a b : R)
    (s : (a = b) ∨ ¬ (a = b)) :
    ¬ (¬ (a = b) ∧ ¬ (¬ (a = b))) := by
  intro n
  cases s with
  | inl h => exact n.1 h
  | inr h => exact n.2 h

theorem shared_observation {W : Type} (O A : W → Prop) (w : W)
    (o : O w) (n : ¬ A w) : ¬ ∀ v, O v → A v := by
  intro h
  exact n (h w o)

theorem soundness {W : Type} (P C : W → Prop) (D : Prop)
    (s : D → ∀ w, P w → C w) (c : ∃ w, P w ∧ ¬ C w) : ¬ D := by
  intro d
  obtain ⟨w,p,n⟩ := c
  exact n (s d w p)

theorem complete_order {W : Type} (B E : W → Prop) (h : ∀ w, B w → E w)
    (w : W) (n : ¬ E w) : ¬ B w := by
  intro b
  exact n (h w b)

theorem report_multiplicity {R : Type} (reports : R → Prop)
    (O : Bool → R → Prop) (same : ∀ r, O false r ↔ reports r) :
    ¬ ∀ w : Bool, (∀ r, O w r ↔ reports r) → w = true := by
  intro h
  have impossible : false = true := h false same
  cases impossible

end WaslFasl.DialecticalObligationAudit

namespace WaslFasl.FirstTenObjections

open WaslFasl.FoundationCutReconstruction
open WaslFasl.FirstTenAudit

theorem mutual_implication_with_strict_reverse_is_not_enough_for_cycle
    {A : Type} (prior : A → A → Prop) (a b : A)
    (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    (forward : prior a b) : ¬ prior b a := by
  intro reverse
  exact irrefl a (trans a b a forward reverse)

theorem generated_actual_fact_cannot_lie_in_relative_barrier
    {Node Rule : Type} (origin actual : Node → Prop)
    (premise : Rule → Node → Prop) (result : Rule → Node)
    (equations : ∀ n, actual n ↔ Step origin premise result actual n)
    {target : Node} (generated : Least origin premise result target) :
    ¬ ∃ cut, RelativeBarrier origin actual cut premise result ∧ cut target := by
  rintro ⟨cut, barrier, inside⟩
  exact relative_barrier_excludes_generated_fact origin actual cut premise result
    equations barrier inside generated

theorem absence_from_every_origin_free_barrier_forces_generation
    {Node Rule : Type} (origin actual : Node → Prop)
    (premise : Rule → Node → Prop) (result : Rule → Node)
    (equations : ∀ n, actual n ↔ Step origin premise result actual n)
    (split : ∀ q : Prop, q ∨ ¬ q)
    {target : Node} (present : actual target)
    (noBarrier : ¬ ∃ cut, RelativeBarrier origin actual cut premise result ∧ cut target) :
    Least origin premise result target := by
  apply (generated_fact_iff_no_relative_barrier origin actual premise result equations split present).mpr
  intro cut barrier inside
  exact noBarrier ⟨cut, barrier, inside⟩

theorem same_material_disagreement_excludes_all_transformed_tests
    {Resource Material View : Type}
    (material : Resource → Material) (transform : Material → View)
    (test : View → Prop) (verdict : Resource → Prop)
    (a b : Resource) (same : material a = material b)
    (yes : verdict a) (no : ¬ verdict b) :
    ¬ (∀ r, verdict r ↔ test (transform (material r))) := by
  intro exactTest
  exact collective_material_disagreement_refutes_factorization material verdict a b same yes no
    ⟨fun m => test (transform m), exactTest⟩

theorem paired_inputs_preserve_determined_verdict
    {R A B : Type} (first : R → A) (second : R → B)
    (verdict : R → Prop) (test : A → B → Prop)
    (exactTest : ∀ r, verdict r ↔ test (first r) (second r))
    (a b : R) (sameFirst : first a = first b)
    (sameSecond : second a = second b) :
    verdict a ↔ verdict b := by
  constructor
  · intro yes
    apply (exactTest b).mpr
    rw [← sameFirst, ← sameSecond]
    exact (exactTest a).mp yes
  · intro yes
    apply (exactTest a).mpr
    rw [sameFirst, sameSecond]
    exact (exactTest b).mp yes

end WaslFasl.FirstTenObjections

namespace WaslFasl.Q23PriorRepair

open WaslFasl.FoundationCutReconstruction

-- Irreflexivity makes the denial of a distinct strict predecessor exactly
-- the denial of any strict predecessor, without positing a self-ground.
theorem no_distinct_prior_iff_no_prior {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a) (s : A)
    (split : ∀ a, a = s ∨ a ≠ s) :
    (¬ ∃ a, a ≠ s ∧ prior a s) ↔ (¬ ∃ a, prior a s) := by
  constructor
  · intro independent
    rintro ⟨a, earlier⟩
    cases split a with
    | inl same =>
      exact irrefl s (same ▸ earlier)
    | inr distinct => exact independent ⟨a, distinct, earlier⟩
  · intro noPrior
    rintro ⟨a, _, earlier⟩
    exact noPrior ⟨a, earlier⟩

-- The actual domain with just the selected subject removed is closed
-- under every rule, provided no rule can reach it from the retained facts.
theorem complement_in_actual_is_closed {Node Rule : Type}
    (material actual : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (s : Node)
    (contained : ∀ n, material n → actual n)
    (omits : ¬ material s)
    (preserves : ∀ r, (∀ p, premise r p → actual p) → actual (result r))
    (blocked : ∀ r, result r = s → ¬ (∀ p, premise r p → actual p ∧ p ≠ s)) :
    Closed material premise result (fun n => actual n ∧ n ≠ s) := by
  intro n step
  rcases step with basis | ⟨r, eq, all⟩
  · refine ⟨contained n basis, ?_⟩
    intro same
    exact omits (same ▸ basis)
  · refine ⟨eq ▸ preserves r (fun p hp => (all p hp).1), ?_⟩
    intro same
    exact blocked r (eq.trans same) all

theorem no_derivation_from_other_actual_material {Node Rule : Type}
    (material actual : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (s : Node)
    (contained : ∀ n, material n → actual n)
    (omits : ¬ material s)
    (preserves : ∀ r, (∀ p, premise r p → actual p) → actual (result r))
    (blocked : ∀ r, result r = s → ¬ (∀ p, premise r p → actual p ∧ p ≠ s)) :
    ¬ Least material premise result s := by
  intro derives
  have retained := derives _ (complement_in_actual_is_closed material actual premise result
    s contained omits preserves blocked)
  exact retained.2 rfl

-- Exact characterization, for every subset of the actual facts, of what
-- the rules can entail about a subject with no active incoming rule.
theorem isolated_subject_derivable_iff_explicit_material {Node Rule : Type}
    (material actual : Node → Prop) (premise : Rule → Node → Prop)
    (result : Rule → Node) (s : Node)
    (contained : ∀ n, material n → actual n)
    (preserves : ∀ r, (∀ p, premise r p → actual p) → actual (result r))
    (blocked : ∀ r, result r = s → ¬ (∀ p, premise r p → actual p ∧ p ≠ s))
    (split : material s ∨ ¬ material s) :
    Least material premise result s ↔ material s := by
  constructor
  · intro derived
    cases split with
    | inl given => exact given
    | inr omitted =>
      exfalso
      exact no_derivation_from_other_actual_material material actual premise result s
        contained omitted preserves blocked derived
  · intro given
    exact least_closed material premise result s (Or.inl given)

end WaslFasl.Q23PriorRepair

namespace WaslFasl.TenTwentyJointAudit

theorem three_modes_exhaustive (p q : Prop)
    (dp : p ∨ ¬ p) (dq : q ∨ ¬ q) (incompatible : ¬ (p ∧ q)) :
    (p ∧ ¬ q) ∨ (¬ p ∧ q) ∨ (¬ p ∧ ¬ q) := by
  cases dp with
  | inl hp =>
    cases dq with
    | inl hq => exact False.elim (incompatible ⟨hp, hq⟩)
    | inr hq => exact Or.inl ⟨hp, hq⟩
  | inr hp =>
    cases dq with
    | inl hq => exact Or.inr (Or.inl ⟨hp, hq⟩)
    | inr hq => exact Or.inr (Or.inr ⟨hp, hq⟩)

theorem no_fourth_mode (p q : Prop)
    (dp : p ∨ ¬ p) (dq : q ∨ ¬ q) (incompatible : ¬ (p ∧ q))
    (outside : ¬ (p ∧ ¬ q) ∧ ¬ (¬ p ∧ q) ∧ ¬ (¬ p ∧ ¬ q)) : False := by
  rcases three_modes_exhaustive p q dp dq incompatible with a | b | c
  · exact outside.1 a
  · exact outside.2.1 b
  · exact outside.2.2 c

theorem same_respect_withdrawal_refutes_predication {R : Type}
    (actual predicated : R → Prop)
    (sound : ∀ r, predicated r → actual r)
    (r : R) (withdrawn : ¬ actual r) : ¬ predicated r := by
  intro h
  exact withdrawn (sound r h)

theorem actual_relation_requires_effect {R : Type}
    (source effect relation : R → Prop)
    (right : ∀ r, relation r → effect r)
    (r : R) (hs : source r) (he : ¬ effect r) :
    source r ∧ ¬ relation r ∧ ¬ (∀ w, source w → effect w) := by
  exact ⟨hs, fun hr => he (right r hr), fun h => he (h r hs)⟩

theorem conditional_impossibility_iff {R : Type} (guard fact : R → Prop)
    (split : ∀ r, fact r ∨ ¬ fact r) :
    (∀ r, guard r → fact r) ↔ (∀ r, ¬ (guard r ∧ ¬ fact r)) := by
  constructor
  · intro h r pair
    exact pair.2 (h r pair.1)
  · intro h r hg
    cases split r with
    | inl yes => exact yes
    | inr no => exact False.elim (h r ⟨hg, no⟩)

theorem conditional_impossibility_does_not_force_unconditional {R : Type}
    (guard fact : R → Prop) (r : R)
    (conditional : ∀ w, guard w → fact w) (absent : ¬ fact r) :
    ¬ guard r ∧ ¬ (∀ w, fact w) :=
  ⟨fun g => absent (conditional r g), fun all => absent (all r)⟩

theorem no_positive_attribute_of_pure_absence {A : Type} (has : A → Prop)
    (pure : ∀ a, ¬ has a) : ¬ ∃ a, has a := by
  rintro ⟨a, ha⟩
  exact pure a ha

theorem occurrence_with_bearer_excludes_bearerless_occurrence {A : Type}
    (occurs : Prop) (bears : A → Prop)
    (condition : occurs → ∃ a, bears a)
    (actual : occurs) : ¬ (∀ a, ¬ bears a) := by
  intro no
  obtain ⟨a, h⟩ := condition actual
  exact no a h

theorem specified_relation_excludes_withdrawal_of_all_grounds {A : Type}
    (relation : Prop) (grounds : A → Prop)
    (specified : relation → ∃ a, grounds a)
    (h : relation) : ¬ (∀ a, ¬ grounds a) :=
  occurrence_with_bearer_excludes_bearerless_occurrence relation grounds specified h

theorem contradictory_pair_cannot_change_content {A : Type}
    (content : A → A) (affirm denial : A)
    (same : content affirm = content denial) :
    ¬ (content affirm ≠ content denial) := by
  intro different
  exact different same

theorem universal_recovery_gives_division
    (recover : ∀ p : Prop, ¬ ¬ p → p) (p : Prop) : p ∨ ¬ p := by
  apply recover
  intro no
  have np : ¬ p := fun hp => no (Or.inl hp)
  exact no (Or.inr np)

theorem division_gives_recovery
    (divide : ∀ p : Prop, p ∨ ¬ p) (p : Prop) (h : ¬ ¬ p) : p := by
  cases divide p with
  | inl yes => exact yes
  | inr no => exact False.elim (h no)

theorem condition_and_sufficiency_distinguished {R : Type}
    (condition effect : R → Prop)
    (necessary : ∀ r, effect r → condition r)
    (r : R) (hc : condition r) (he : ¬ effect r) :
    (∀ w, effect w → condition w) ∧ ¬ (∀ w, condition w → effect w) :=
  ⟨necessary, fun sufficient => he (sufficient r hc)⟩

theorem strict_mutual_priority_impossible {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (a b : A) (ab : prior a b) : ¬ prior b a :=
  fun ba => irrefl a (trans a b a ab ba)

theorem conjunctive_condition_cannot_lose_member {R I : Type}
    (effect : R → Prop) (member : R → I → Prop)
    (necessary : ∀ r, effect r → ∀ i, member r i)
    (r : R) (i : I) (missing : ¬ member r i) : ¬ effect r :=
  fun h => missing (necessary r h i)

theorem alternative_condition_cannot_lose_all_members {R I : Type}
    (effect : R → Prop) (member : R → I → Prop)
    (necessary : ∀ r, effect r → ∃ i, member r i)
    (r : R) (missing : ∀ i, ¬ member r i) : ¬ effect r := by
  intro h
  obtain ⟨i, hi⟩ := necessary r h
  exact missing i hi

end WaslFasl.TenTwentyJointAudit

namespace WaslFasl.ObligationsSecondPass

theorem rank_deficit {A : Type} (absolute : A → Prop) (a : A)
    (unique : ∀ x, absolute x → x = a) :
    ∀ x, x ≠ a → ¬ absolute x := by
  intro x different abs
  exact different (unique x abs)

theorem no_reply_erases_rank_deficit {W A : Type}
    (absolute : W → A → Prop) (base reply : W → Prop) (a : A)
    (unique : ∀ w, base w → ∀ x, absolute w x → x = a)
    (other : A) (different : other ≠ a)
    (erases : ∀ w, base w → reply w → absolute w other) :
    ¬ ∃ w, base w ∧ reply w := by
  intro contrary
  obtain ⟨w,b,t⟩ := contrary
  exact rank_deficit (absolute w) a (unique w b) other different (erases w b t)

def shift (n : Nat) : Nat := Nat.succ n

theorem shift_injective : ∀ a b, shift a = shift b → a = b :=
  fun _ _ h => Nat.succ.inj h

theorem shift_surjective : ∀ m : Nat, m ≠ 0 → ∃ a : Nat, shift a = m := by
  intro m
  exact Nat.casesOn (motive := fun k => k ≠ 0 → ∃ a : Nat, shift a = k) m
    (fun no => False.elim (no rfl))
    (fun n _ => ⟨n, rfl⟩)

open WaslFasl.FoundationCutReconstruction

theorem originless_exact_equations :
    (∀ n : Nat, (True : Prop) ↔
      Step (fun _ : Nat => False) (fun r p : Nat => p = r.succ) id (fun _ => True) n) ∧
    (∀ n : Nat, (False : Prop) ↔
      Step (fun _ : Nat => False) (fun r p : Nat => p = r.succ) id (fun _ => False) n) := by
  constructor
  · intro n
    constructor
    · intro _
      exact Or.inr ⟨n, rfl, fun _ _ => True.intro⟩
    · intro _
      exact True.intro
  · intro n
    constructor
    · intro impossible
      exact False.elim impossible
    · intro step
      rcases step with impossible | ⟨r, _, all⟩
      · exact impossible
      · exact all r.succ rfl

-- Semantic first-order expressions. Old atoms include equality and arbitrary
-- old relation interpretations applied to terms; target atoms use the new
-- unary predicate. Quantifier semantics reassigns the bound variable.
inductive ScopedFormula (D : Type) where
  | old : ((Nat → D) → Prop) → ScopedFormula D
  | target : ((Nat → D) → D) → ScopedFormula D
  | bottom : ScopedFormula D
  | both : ScopedFormula D → ScopedFormula D → ScopedFormula D
  | either : ScopedFormula D → ScopedFormula D → ScopedFormula D
  | implies : ScopedFormula D → ScopedFormula D → ScopedFormula D
  | all : ScopedFormula D → ScopedFormula D
  | exists_ : ScopedFormula D → ScopedFormula D

def push {D : Type} (d : D) (e : Nat → D) : Nat → D
  | 0 => d
  | n+1 => e n

def truth {D : Type} (P : D → Prop) (e : Nat → D) : ScopedFormula D → Prop
  | .old a => a e
  | .target t => P (t e)
  | .bottom => False
  | .both a b => truth P e a ∧ truth P e b
  | .either a b => truth P e a ∨ truth P e b
  | .implies a b => truth P e a → truth P e b
  | .all a => ∀ d, truth P (push d e) a
  | .exists_ a => ∃ d, truth P (push d e) a

def OldOnly {D : Type} : ScopedFormula D → Prop
  | .old _ => True
  | .target _ => False
  | .bottom => True
  | .both a b | .either a b | .implies a b => OldOnly a ∧ OldOnly b
  | .all a | .exists_ a => OldOnly a

theorem quantified_invariance {D : Type} (f : ScopedFormula D) (h : OldOnly f)
    (P Q : D → Prop) (e : Nat → D) : truth P e f ↔ truth Q e f := by
  induction f generalizing e with
  | old _ => exact Iff.rfl
  | target _ => exact False.elim h
  | bottom => exact Iff.rfl
  | both _ _ left right =>
    exact ⟨fun v => ⟨(left h.1 e).mp v.1, (right h.2 e).mp v.2⟩,
      fun v => ⟨(left h.1 e).mpr v.1, (right h.2 e).mpr v.2⟩⟩
  | either _ _ left right =>
    exact ⟨Or.imp (left h.1 e).mp (right h.2 e).mp,
      Or.imp (left h.1 e).mpr (right h.2 e).mpr⟩
  | implies _ _ left right =>
    exact ⟨fun v a => (right h.2 e).mp (v ((left h.1 e).mpr a)),
      fun v a => (right h.2 e).mpr (v ((left h.1 e).mp a))⟩
  | all _ inner =>
    exact ⟨fun v d => (inner h (push d e)).mp (v d),
      fun v d => (inner h (push d e)).mpr (v d)⟩
  | exists_ _ inner =>
    constructor
    · intro v
      obtain ⟨d, a⟩ := v
      exact ⟨d, (inner h (push d e)).mp a⟩
    · intro v
      obtain ⟨d, a⟩ := v
      exact ⟨d, (inner h (push d e)).mpr a⟩

def Satisfies {D : Type} (Γ : ScopedFormula D → Prop) (P : D → Prop)
    (e : Nat → D) : Prop := ∀ f, Γ f → truth P e f

theorem arbitrary_expansions {D : Type} (Γ : ScopedFormula D → Prop)
    (P : D → Prop) (e : Nat → D) (base : Satisfies Γ P e)
    (free : ∀ f, Γ f → OldOnly f) :
    ∀ Q : D → Prop, Satisfies Γ Q e := by
  intro Q f member
  exact (quantified_invariance f (free f member) P Q e).mp (base f member)

theorem existence_does_not_designate {D : Type} (Γ : ScopedFormula D → Prop)
    (P : D → Prop) (e : Nat → D) (base : Satisfies Γ P e)
    (free : ∀ f, Γ f → OldOnly f) (designated other : D)
    (different : designated ≠ other) :
    ∃ Q : D → Prop, Satisfies Γ Q e ∧ (∃ d, Q d) ∧ ¬ Q designated := by
  refine ⟨fun d => d = other, arbitrary_expansions Γ P e base free _, ⟨other,rfl⟩, ?_⟩
  exact different

-- Arbitrarily many predicates of the full observation bundle preserve
-- both worlds if the bundle itself is identical. No finiteness assumption.
theorem bundle_preserves_negative {W O I : Type}
    (observe : W → O) (extra : I → O → Prop) (target : W → Prop)
    (first second : W) (same : observe first = observe second)
    (all : ∀ i, extra i (observe first)) (absent : ¬ target second) :
    (∀ i, extra i (observe second)) ∧
      ¬ (∀ w, (∀ i, extra i (observe w)) → target w) := by
  have preserved : ∀ i, extra i (observe second) := by
    intro i
    exact same ▸ all i
  exact ⟨preserved, fun entails => absent (entails second preserved)⟩

theorem bundle_preserves_positive {W O I : Type}
    (observe : W → O) (extra : I → O → Prop) (target : W → Prop)
    (first : W) (all : ∀ i, extra i (observe first)) (holds : target first) :
    ¬ (∀ w, (∀ i, extra i (observe w)) → ¬ target w) := by
  intro denies
  exact denies first all holds

end WaslFasl.ObligationsSecondPass

namespace WaslFasl.AllLimitDirections

-- One arbitrary subject/respect, with all candidate limits of that respect.
-- Neither the type of limits nor the stopping predicate has any order or
-- numerical restriction. Intrinsic limits are a subclass of those candidates.
structure Context where
  Bound : Type
  Stage : Type
  stops : Bound → Prop
  intrinsic : Bound → Prop
  attained : Stage → Prop
  stageFinite : Stage → Prop
  next : Stage → Stage → Prop
  split : ∀ p : Prop, p ∨ ¬ p

def FiniteExtent (x : Context) : Prop := ∃ b, x.stops b
def Unrestricted (x : Context) : Prop := ∀ b, x.intrinsic b → ¬ x.stops b
def Potential (x : Context) : Prop :=
  (∃ s, x.attained s) ∧
  (∀ s, x.attained s → x.stageFinite s ∧ ∃ t, x.next s t)
def Resumption (x : Context) : Prop :=
  (∀ s, x.attained s → x.stageFinite s) ∧
  (∀ s, x.attained s → ∃ t, x.next s t) ∧
  ¬ (∃ s, x.attained s ∧ ¬ ∃ t, x.next s t)

inductive Polarity where
  | affirmative
  | negative

def infinityForm : Polarity := .negative
def holds (x : Context) : Polarity → Prop
  | .affirmative => FiniteExtent x
  | .negative => ¬ FiniteExtent x

theorem negative_form (x : Context) :
    infinityForm = Polarity.negative ∧
    (holds x infinityForm ↔ ¬ FiniteExtent x) := ⟨rfl, Iff.rfl⟩

theorem resumption_of_potential (x : Context) : Potential x → Resumption x := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact (h.2 s hs).1
  · intro s hs
    exact (h.2 s hs).2
  · intro last
    obtain ⟨s, hs, absent⟩ := last
    exact absent ((h.2 s hs).2)

theorem unlimited_of_no_final_limit (x : Context) :
    ¬ FiniteExtent x → Unrestricted x := by
  intro nonfinite b _ stops
  exact nonfinite ⟨b, stops⟩

theorem no_final_limit_iff_each_candidate_fails (x : Context) :
    (¬ FiniteExtent x) ↔ (∀ b, ¬ x.stops b) := by
  constructor
  · intro h b stop
    exact h ⟨b, stop⟩
  · intro h finite
    obtain ⟨b, stop⟩ := finite
    exact h b stop

theorem intrinsic_stop_refutes_infinity (x : Context) (b : x.Bound)
    (_ : x.intrinsic b) (stop : x.stops b) :
    ¬ holds x infinityForm := by
  intro h
  exact h ⟨b, stop⟩

def goal (x : Context) : Prop :=
  (infinityForm = Polarity.negative ∧
    (holds x infinityForm ↔ ¬ FiniteExtent x)) ∧
  ((¬ FiniteExtent x → Unrestricted x) ∧ (Potential x → Resumption x))

def test (x : Context) : Prop := FiniteExtent x

theorem split (x : Context) : (¬ goal x) → (test x ∨ ¬ test x) :=
  fun _ => x.split (test x)

theorem coverage (x : Context) (h : ¬ goal x) :
    (¬ goal x ∧ test x) ∨ (¬ goal x ∧ ¬ test x) := by
  cases split x h with
  | inl yes => exact Or.inl ⟨h, yes⟩
  | inr no => exact Or.inr ⟨h, no⟩

theorem no_outside (x : Context) (h : ¬ goal x) :
    ¬ ¬ ((¬ goal x ∧ test x) ∨ (¬ goal x ∧ ¬ test x)) :=
  fun outside => outside (coverage x h)

theorem refute_yes (x : Context) : ((¬ goal x) ∧ test x) → False := by
  intro h
  apply h.1
  refine ⟨negative_form x, ?_, resumption_of_potential x⟩
  intro n
  exact False.elim (n h.2)

theorem refute_no (x : Context) : ((¬ goal x) ∧ ¬ test x) → False := by
  intro h
  apply h.1
  refine ⟨negative_form x, ?_, resumption_of_potential x⟩
  intro _ b _ stop
  exact h.2 ⟨b, stop⟩

theorem recovery (x : Context) : (¬ ¬ goal x) → goal x := by
  intro h
  cases x.split (goal x) with
  | inl yes => exact yes
  | inr no => exact False.elim (h no)

theorem proof (x : Context) : goal x := by
  apply recovery x
  intro h
  cases coverage x h with
  | inl yes => exact refute_yes x yes
  | inr no => exact refute_no x no

-- A stop in a different respect never supplies this respect's stop predicate.
theorem transfer_requires_same_respect {Respect Bound : Type}
    (stops : Respect → Bound → Prop) (first second : Respect) (b : Bound)
    (n : ¬ stops first b) (h : stops second b) : first ≠ second := by
  intro same
  exact n (same.symm ▸ h)

end WaslFasl.AllLimitDirections

namespace WaslFasl.ObligationsThirdPass
open WaslFasl.ObligationsSecondPass

def Joint {D : Type} (G H : ScopedFormula D → Prop) : ScopedFormula D → Prop :=
  fun f => G f ∨ H f

def Sound {D : Type}
    (derive : (ScopedFormula D → Prop) → ScopedFormula D → Prop) : Prop :=
  ∀ G f, derive G f → ∀ P e, Satisfies G P e → truth P e f

theorem old_theory_no_designated_derivation {D : Type}
    (derive : (ScopedFormula D → Prop) → ScopedFormula D → Prop)
    (sound : Sound derive) (G : ScopedFormula D → Prop)
    (P : D → Prop) (e : Nat → D) (base : Satisfies G P e)
    (free : ∀ f, G f → OldOnly f) (t : (Nat → D) → D) :
    ¬ derive G (.target t) := by
  intro h
  exact sound G (.target t) h (fun _ => False) e
    (arbitrary_expansions G P e base free _)

theorem joint_bridge_cut {D : Type}
    (derive : (ScopedFormula D → Prop) → ScopedFormula D → Prop)
    (sound : Sound derive) (G H : ScopedFormula D → Prop)
    (P : D → Prop) (e : Nat → D) (base : Satisfies G P e)
    (free : ∀ f, G f → OldOnly f) (t : (Nat → D) → D)
    (produces : derive (Joint G H) (.target t)) :
    ¬ (∀ f, H f → derive G f) := by
  intro all
  have zero : Satisfies G (fun _ => False) e :=
    arbitrary_expansions G P e base free _
  apply sound (Joint G H) (.target t) produces (fun _ => False) e
  intro f member
  cases member with
  | inl g => exact zero f g
  | inr h => exact sound G f (all f h) (fun _ => False) e zero

theorem joint_bridge_missing {D : Type}
    (derive : (ScopedFormula D → Prop) → ScopedFormula D → Prop)
    (sound : Sound derive) (G H : ScopedFormula D → Prop)
    (P : D → Prop) (e : Nat → D) (base : Satisfies G P e)
    (free : ∀ f, G f → OldOnly f) (t : (Nat → D) → D)
    (produces : derive (Joint G H) (.target t))
    (split : ∀ q : Prop, q ∨ ¬ q) :
    ∃ f, H f ∧ ¬ derive G f := by
  cases split (∃ f, H f ∧ ¬ derive G f) with
  | inl h => exact h
  | inr no =>
    exfalso
    apply joint_bridge_cut derive sound G H P e base free t produces
    intro f h
    cases split (derive G f) with
    | inl d => exact d
    | inr nd => exact False.elim (no ⟨f,h,nd⟩)

theorem existential_bridge_not_entailed {D : Type}
    (G : ScopedFormula D → Prop) (P : D → Prop) (e : Nat → D)
    (base : Satisfies G P e) (free : ∀ f, G f → OldOnly f)
    (N : ScopedFormula D) (norm : G N) :
    ¬ (∀ Q : D → Prop, Satisfies G Q e → truth Q e N → ∃ d, Q d) := by
  intro bridge
  have zero : Satisfies G (fun _ => False) e :=
    arbitrary_expansions G P e base free _
  obtain ⟨_, impossible⟩ := bridge (fun _ => False) zero (zero N norm)
  exact impossible

theorem attribute_partition {A : Type} (inside condition : A → Prop)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    ∀ s, inside s ∨ (¬ inside s ∧ condition s) ∨ (¬ inside s ∧ ¬ condition s) := by
  intro s
  cases split (inside s) with
  | inl i => exact Or.inl i
  | inr ni =>
    cases split (condition s) with
    | inl c => exact Or.inr (Or.inl ⟨ni,c⟩)
    | inr nc => exact Or.inr (Or.inr ⟨ni,nc⟩)

theorem no_constitutive_distinct_attribute {A : Type} (w : A)
    (inside condition dependent : A → Prop)
    (independent : ∀ s, s ≠ w → ¬ dependent s)
    (inner : ∀ s, inside s → dependent s)
    (perfection : ∀ s, condition s → dependent s)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    ¬ ∃ s, s ≠ w ∧ (inside s ∨ condition s) := by
  intro contrary
  obtain ⟨s, distinct, required⟩ := contrary
  have no := independent s distinct
  cases attribute_partition inside condition split s with
  | inl i => exact no (inner s i)
  | inr rest =>
    cases rest with
    | inl pair => exact no (perfection s pair.2)
    | inr pair =>
      cases required with
      | inl i => exact pair.1 i
      | inr c => exact pair.2 c

theorem detailed_family_not_simple {R C : Type}
    (encode : R → C) (decode : C → R)
    (recover : ∀ r, decode (encode r) = r)
    (distinct : ∃ a b : R, a ≠ b) :
    ¬ (∀ a b, encode a = encode b) := by
  intro simple
  obtain ⟨a,b,ne⟩ := distinct
  exact ne ((recover a).symm.trans ((congrArg decode (simple a b)).trans (recover b)))

theorem report_bundle_productive_bridge {W I : Type}
    (base target : W → Prop) (addition : I → W → Prop)
    (w : W) (observed : base w) (absent : ¬ target w)
    (produces : ∀ v, base v → (∀ i, addition i v) → target v)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    ∃ i, ¬ (∀ v, base v → addition i v) := by
  cases split (∃ i, ¬ (∀ v, base v → addition i v)) with
  | inl h => exact h
  | inr no =>
    exfalso
    apply absent
    apply produces w observed
    intro i
    cases split (∀ v, base v → addition i v) with
    | inl h => exact h w observed
    | inr nh => exact False.elim (no ⟨i,nh⟩)

end WaslFasl.ObligationsThirdPass

namespace WaslFasl.RecordedChangeAudit

-- Historical observations: the same anchored written assertion occurs
-- zero times before the verified revision and once afterwards.
-- The workflow verifies both real Word snapshots and their parent relation.
def occurs : Bool → Nat
  | false => 0
  | true => 1

def Earlier (a b : Bool) : Prop := a = false ∧ b = true
def Changed (a b : Bool) : Prop :=
  Earlier a b ∧ occurs a = 0 ∧ occurs b > 0

theorem actual_earlier_absence : occurs false = 0 := rfl
theorem actual_later_presence : occurs true > 0 := by decide

theorem changed_has_distinct_terms (a b : Bool) (h : Changed a b) : a ≠ b := by
  intro same
  have z : occurs b = 0 := same ▸ h.2.1
  exact (Nat.ne_of_gt h.2.2) z

structure Context where
  split : ∀ p : Prop, p ∨ ¬ p

def goal (_ : Context) : Prop :=
  (∃ a b, Changed a b ∧ a ≠ b) ∧
  (∀ a b, Changed a b → a ≠ b)

def test (_ : Context) : Prop := occurs false > 0

theorem split (x : Context) : (¬ goal x) → (test x ∨ ¬ test x) :=
  fun _ => x.split (test x)

theorem coverage (x : Context) (h : ¬ goal x) :
    (¬ goal x ∧ test x) ∨ (¬ goal x ∧ ¬ test x) := by
  cases split x h with
  | inl yes => exact Or.inl ⟨h, yes⟩
  | inr no => exact Or.inr ⟨h, no⟩

theorem no_outside (x : Context) (h : ¬ goal x) :
    ¬ ¬ ((¬ goal x ∧ test x) ∨ (¬ goal x ∧ ¬ test x)) :=
  fun outside => outside (coverage x h)

theorem refute_yes (x : Context) : ((¬ goal x) ∧ test x) → False := by
  intro h
  exact (Nat.ne_of_gt h.2) actual_earlier_absence

theorem refute_no (x : Context) : ((¬ goal x) ∧ ¬ test x) → False := by
  intro h
  have change : Changed false true :=
    ⟨⟨rfl, rfl⟩, actual_earlier_absence, actual_later_presence⟩
  exact h.1 ⟨⟨false, true, change, changed_has_distinct_terms _ _ change⟩,
    changed_has_distinct_terms⟩

theorem recovery (x : Context) : (¬ ¬ goal x) → goal x := by
  intro h
  cases x.split (goal x) with
  | inl yes => exact yes
  | inr no => exact False.elim (h no)

theorem proof (x : Context) : goal x := by
  apply recovery x
  intro h
  cases coverage x h with
  | inl yes => exact refute_yes x yes
  | inr no => exact refute_no x no

end WaslFasl.RecordedChangeAudit

namespace WaslFasl.SubjectAndContentAudit

-- The same numerically identified subject of opposite indexed predications
-- supplies an actual common bearer; mere relatedness does not supply it.
theorem common_subject_from_identified_predications {S : Type}
    (prior later : S → Prop) (a b : S) (same : a = b)
    (p : prior a) (q : later b) : ∃ s, prior s ∧ later s := by
  exact ⟨a, p, same.symm ▸ q⟩

theorem no_common_subject_refutes_same_subject {S : Type}
    (prior later : S → Prop) (a b : S) (p : prior a) (q : later b)
    (none : ¬ ∃ s, prior s ∧ later s) : a ≠ b := by
  intro same
  exact none (common_subject_from_identified_predications prior later a b same p q)

theorem content_predication_preserved {A C : Type}
    (content : A → C) (predicate : C → Prop) (a b : A)
    (same : content a = content b) :
    predicate (content a) ↔ predicate (content b) := by
  constructor
  · intro h
    exact same ▸ h
  · intro h
    exact same.symm ▸ h

theorem no_opposite_shared_content {A C : Type}
    (content : A → C) (predicate : C → Prop) (a b : A)
    (same : content a = content b) (positive : predicate (content a))
    (negative : ¬ predicate (content b)) : False :=
  negative ((content_predication_preserved content predicate a b same).mp positive)

-- Truthful opposite discriminants on the same respect separate actual
-- image tokens, or external referents when the predicate is on referents.
theorem separated_predication_separates_target {A S : Type}
    (target : A → S) (predicate : S → Prop) (a b : A)
    (positive : predicate (target a)) (negative : ¬ predicate (target b)) :
    target a ≠ target b := by
  intro same
  exact negative (same ▸ positive)

theorem same_target_preserves_every_predicate {A S : Type}
    (target : A → S) (a b : A) (same : target a = target b) :
    ∀ predicate : S → Prop, predicate (target a) ↔ predicate (target b) :=
  fun predicate => content_predication_preserved target predicate a b same

theorem any_distinct_targets_have_a_discriminant {A S : Type}
    (target : A → S) (a b : A) (different : target a ≠ target b) :
    ∃ predicate : S → Prop, predicate (target a) ∧ ¬ predicate (target b) := by
  refine ⟨fun x => x = target a, rfl, ?_⟩
  intro same
  exact different same.symm

theorem distinction_iff_discriminant {A S : Type}
    (target : A → S) (a b : A) :
    (target a ≠ target b) ↔
    ∃ predicate : S → Prop, predicate (target a) ∧ ¬ predicate (target b) := by
  constructor
  · exact any_distinct_targets_have_a_discriminant target a b
  · intro h
    obtain ⟨predicate, positive, negative⟩ := h
    exact separated_predication_separates_target target predicate a b positive negative

end WaslFasl.SubjectAndContentAudit

namespace WaslFasl.ObligationsFourthPass

theorem no_prior_basis_without_prior_difference
    {Fact : Type} (first second earlier : Fact → Prop)
    (preserved : ∀ a, earlier a → first a → second a)
    (effect : Prop) (absent : ¬ effect)
    (basis : Fact → Prop)
    (prior : ∀ a, basis a → earlier a ∧ first a)
    (sufficient : (∀ a, basis a → second a) → effect) : False := by
  apply absent
  apply sufficient
  intro a b
  exact preserved a (prior a b).1 (prior a b).2

theorem fixed_choice_completion {W : Type} (completion effect : W → Prop)
    (sufficient : ∀ w, completion w → effect w)
    (second : W) (absent : ¬ effect second) :
    ¬ completion second := by
  intro full
  exact absent (sufficient second full)

-- Explicit consistency of the *specified* rank base, not of a larger
-- theological system. No conclusion about external existence.
theorem rank_base_consistent :
    ∃ absolute existsAt : Bool → Prop,
      existsAt true ∧ absolute true ∧ existsAt false ∧ false ≠ true ∧
      (∀ x, absolute x → x = true) ∧ ¬ absolute false :=
  ⟨fun x => x = true, fun _ => True, True.intro, rfl, True.intro,
    fun h => Bool.noConfusion h, fun _ h => h, fun h => Bool.noConfusion h⟩

theorem issued_due_perfection_deficit {W K : Type}
    (issued limited : W → Prop) (due has : W → K → Prop)
    (issuedLimited : ∀ w, issued w → limited w)
    (excluded : ∀ w k, limited w → due w k → ¬ has w k) :
    ∀ w k, issued w → due w k → due w k ∧ ¬ has w k := by
  intro w k i d
  exact ⟨d, excluded w k (issuedLimited w i) d⟩

theorem complete_designation_incompatible_with_denial {A : Type}
    (property : A → Prop) (standsBySelf : A → Prop)
    (inheres : ∀ a, property a → ¬ standsBySelf a)
    (witness : ∃ a, property a) :
    ¬ (∀ a, property a → standsBySelf a) := by
  intro all
  obtain ⟨a,h⟩ := witness
  exact inheres a h (all a h)

theorem actual_ground_independence {A : Type} (prior : A → A → Prop) (a : A)
    (irrefl : ∀ x, ¬ prior x x)
    (independent : ∀ x, x ≠ a → ¬ prior x a)
    (split : ∀ x, x = a ∨ x ≠ a) :
    ¬ ∃ x, prior x a := by
  intro h
  obtain ⟨x,g⟩ := h
  cases split x with
  | inl e =>
    cases e
    exact irrefl a g
  | inr n => exact independent x n g

open WaslFasl.ObligationsSecondPass

theorem full_observational_context_underdetermined {D : Type}
    (G : ScopedFormula D → Prop) (P : D → Prop) (e : Nat → D)
    (base : Satisfies G P e) (free : ∀ f, G f → OldOnly f)
    (designated : D) :
    (∃ Q : D → Prop, Satisfies G Q e ∧ Q designated) ∧
    (∃ Q : D → Prop, Satisfies G Q e ∧ ¬ Q designated) := by
  exact ⟨⟨fun _ => True, arbitrary_expansions G P e base free _, True.intro⟩,
    ⟨fun _ => False, arbitrary_expansions G P e base free _, fun h => h⟩⟩

theorem two_sided_preserved_totality {W : Type}
    (effect positiveTotal negativeTotal : W → Prop)
    (positive : ∀ w, positiveTotal w → effect w)
    (negative : ∀ w, negativeTotal w → ¬ effect w) :
    ¬ ∃ w, (effect w ∧ negativeTotal w) ∨ (¬ effect w ∧ positiveTotal w) := by
  intro h
  obtain ⟨w, alternative⟩ := h
  cases alternative with
  | inl a => exact negative w a.2 a.1
  | inr a => exact a.1 (positive w a.2)

theorem combined_descriptions_preserve_division {W O I : Type}
    (observe : W → O) (description : I → O → Prop)
    (target : W → Prop) (first second : W)
    (same : observe first = observe second)
    (all : ∀ i, description i (observe first)) (absent : ¬ target second) :
    ¬ (∀ w, (∀ i, description i (observe w)) → target w) := by
  intro entails
  apply absent
  apply entails second
  intro i
  exact same ▸ all i

end WaslFasl.ObligationsFourthPass

namespace WaslFasl.CarrierAndCriterionReconstruction

-- Local actual common carriers propagate along any finite path, even in
-- a branching graph. No global bearer is assumed.
inductive Path {Stage : Type} (edge : Stage → Stage → Prop) : Stage → Stage → Prop
  | refl (s : Stage) : Path edge s s
  | step {a b c : Stage} : Path edge a b → edge b c → Path edge a c

theorem adjacent_carriers_agree {Stage Bearer : Type}
    (edge : Stage → Stage → Prop) (carries : Stage → Bearer → Prop)
    (owner : Stage → Bearer)
    (actualOwner : ∀ s, carries s (owner s))
    (unique : ∀ s a b, carries s a → carries s b → a = b)
    (joint : ∀ a b, edge a b → ∃ x, carries a x ∧ carries b x)
    {a b : Stage} (h : edge a b) :
    owner a = owner b := by
  obtain ⟨x, ha, hb⟩ := joint a b h
  exact (unique a _ _ (actualOwner a) ha).trans
    (unique b _ _ hb (actualOwner b))

theorem path_carriers_agree {Stage Bearer : Type}
    (edge : Stage → Stage → Prop) (carries : Stage → Bearer → Prop)
    (owner : Stage → Bearer)
    (actualOwner : ∀ s, carries s (owner s))
    (unique : ∀ s a b, carries s a → carries s b → a = b)
    (joint : ∀ a b, edge a b → ∃ x, carries a x ∧ carries b x)
    {a b : Stage} (h : Path edge a b) :
    owner a = owner b := by
  induction h with
  | refl => rfl
  | step _ link ih =>
    exact ih.trans (adjacent_carriers_agree edge carries owner actualOwner unique joint link)

theorem one_carrier_for_every_reachable_stage {Stage Bearer : Type}
    (edge : Stage → Stage → Prop) (carries : Stage → Bearer → Prop)
    (owner : Stage → Bearer)
    (actualOwner : ∀ s, carries s (owner s))
    (unique : ∀ s a b, carries s a → carries s b → a = b)
    (joint : ∀ a b, edge a b → ∃ x, carries a x ∧ carries b x)
    (root : Stage) :
    ∃ x, ∀ s, Path edge root s → carries s x := by
  refine ⟨owner root, ?_⟩
  intro s h
  have eq := path_carriers_agree edge carries owner actualOwner unique joint h
  exact eq.symm ▸ actualOwner s

theorem unique_common_carrier_for_reachable_stages {Stage Bearer : Type}
    (edge : Stage → Stage → Prop) (carries : Stage → Bearer → Prop)
    (unique : ∀ s a b, carries s a → carries s b → a = b)
    (root : Stage) {x y : Bearer}
    (hx : ∀ s, Path edge root s → carries s x)
    (hy : ∀ s, Path edge root s → carries s y) : x = y :=
  unique root x y (hx root (.refl root)) (hy root (.refl root))

-- A change in an actual binary relation has these exhaustive alternatives:
-- both endpoints were present already, or at least one endpoint was absent.
theorem actual_relation_endpoint_division {Stage Obj : Type}
    (present : Stage → Obj → Prop) (rel : Stage → Obj → Obj → Prop)
    (requires : ∀ s a b, rel s a b → present s a ∧ present s b)
    (split : ∀ p : Prop, p ∨ ¬ p)
    (first second : Stage) (a b : Obj)
    (absent : ¬ rel first a b) (later : rel second a b) :
    (present first a ∧ present first b ∧ present second a ∧ present second b ∧
      ¬ rel first a b ∧ rel second a b) ∨
    ((¬ present first a ∨ ¬ present first b) ∧ present second a ∧ present second b) := by
  obtain ⟨ha, hb⟩ := requires second a b later
  cases split (present first a) with
  | inl pa =>
    cases split (present first b) with
    | inl pb => exact Or.inl ⟨pa, pb, ha, hb, absent, later⟩
    | inr nb => exact Or.inr ⟨Or.inr nb, ha, hb⟩
  | inr na => exact Or.inr ⟨Or.inl na, ha, hb⟩

-- A criterion strictly prior to an act cannot be constituted by any
-- collection that itself strictly requires that act.
theorem criterion_excludes_every_dependent_collection {A : Type}
    (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (criterion act : A) (necessary : prior criterion act) :
    ∀ total, prior act total → ¬ prior total criterion := by
  intro total depends reverse
  exact irrefl criterion
    (trans criterion total criterion (trans criterion act total necessary depends) reverse)

theorem criterion_excludes_all_such_joint_materials {A : Type}
    (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (criterion : A) (acts : A → Prop)
    (necessary : ∀ act, acts act → prior criterion act) :
    ∀ total, (∃ act, acts act ∧ prior act total) → ¬ prior total criterion := by
  intro total h
  obtain ⟨act, member, depends⟩ := h
  exact criterion_excludes_every_dependent_collection prior irrefl trans criterion act
    (necessary act member) total depends

theorem criterion_collective_split {A : Type}
    (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (split : ∀ p : Prop, p ∨ ¬ p)
    (criterion act total : A) (necessary : prior criterion act)
    (depends : prior act total) :
    (prior total criterion ∨ ¬ prior total criterion) ∧
    ¬ (prior total criterion) := by
  refine ⟨split (prior total criterion), ?_⟩
  exact criterion_excludes_every_dependent_collection prior irrefl trans criterion act
    necessary total depends

-- Mental-only common content remains compatible with distinct acts and
-- strict priority of the common content over each act.
def mentalRank : Option Bool → Nat
  | none => 0
  | some _ => 1

theorem shared_mental_content_with_strict_priority :
    ∃ (mental : Option Bool → Prop) (content : Bool → Option Bool),
      (∀ a, mental a) ∧
      content false = content true ∧
      false ≠ true ∧
      (∀ a, mentalRank (content a) < mentalRank (some a)) ∧
      (∀ a, ¬ ∃ x, ¬ mental x ∧ mentalRank x < mentalRank (some a)) := by
  refine ⟨fun _ => True, fun _ => none, fun _ => True.intro, rfl, by decide, ?_, ?_⟩
  · intro a
    exact Nat.zero_lt_succ 0
  · intro _ h
    obtain ⟨_, external, _⟩ := h
    exact external True.intro

end WaslFasl.CarrierAndCriterionReconstruction

namespace WaslFasl.ObligationsFifthPass

theorem joint_description_not_unique {A I : Type}
    (description : I → A → Prop) (s l r : A)
    (left : ∀ i, description i l) (right : ∀ i, description i r)
    (distinct : l ≠ r) :
    ¬ (∀ a, (∀ i, description i a) → a = s) := by
  intro unique
  exact distinct ((unique l left).trans (unique r right).symm)

open WaslFasl.FoundationCutReconstruction

theorem originless_all_and_none {N R : Type} (premise : R → N → Prop)
    (result : R → N) (incoming : ∀ n, ∃ r, result r = n)
    (nonempty : ∀ r, ∃ n, premise r n) :
    (∀ n, True ↔ Step (fun _ : N => False) premise result (fun _ => True) n) ∧
    (∀ n, False ↔ Step (fun _ : N => False) premise result (fun _ => False) n) := by
  constructor
  · intro n
    constructor
    · intro _
      obtain ⟨r, hr⟩ := incoming n
      exact Or.inr ⟨r, hr, fun _ _ => True.intro⟩
    · intro _
      exact True.intro
  · intro n
    constructor
    · intro no
      exact False.elim no
    · intro st
      cases st with
      | inl no => exact no
      | inr h =>
        obtain ⟨r, _, all⟩ := h
        obtain ⟨a, ha⟩ := nonempty r
        exact all a ha

theorem originless_least_empty {N R : Type} (premise : R → N → Prop)
    (result : R → N) (nonempty : ∀ r, ∃ n, premise r n) :
    ∀ n, ¬ Least (fun _ : N => False) premise result n := by
  intro n holds
  apply holds (fun _ => False)
  intro x st
  cases st with
  | inl no => exact no
  | inr h =>
    obtain ⟨r, _, all⟩ := h
    obtain ⟨a, ha⟩ := nonempty r
    exact all a ha

theorem pairwise_discrimination_forces_distinct_content {R C : Type}
    (content : R → C)
    (separation : ∀ a b, a ≠ b → ∃ test : C → Prop, test (content a) ∧ ¬ test (content b))
    {a b : R} (different : a ≠ b) :
    content a ≠ content b := by
  intro equal
  obtain ⟨test, yes, no⟩ := separation a b different
  exact no (equal ▸ yes)

theorem pairwise_discrimination_refutes_uniformity {R C : Type}
    (content : R → C)
    (separation : ∀ a b, a ≠ b → ∃ test : C → Prop, test (content a) ∧ ¬ test (content b))
    (distinct : ∃ a b : R, a ≠ b) :
    ¬ (∀ a b, content a = content b) := by
  intro uniform
  obtain ⟨a,b,different⟩ := distinct
  exact pairwise_discrimination_forces_distinct_content content separation different (uniform a b)

open WaslFasl.ObligationsSecondPass
open WaslFasl.ObligationsThirdPass

theorem free_joint_theory_no_target {D : Type}
    (derive : (ScopedFormula D → Prop) → ScopedFormula D → Prop)
    (sound : Sound derive) (G H : ScopedFormula D → Prop)
    (P : D → Prop) (e : Nat → D)
    (base : Satisfies (Joint G H) P e)
    (freeG : ∀ f, G f → OldOnly f)
    (freeH : ∀ f, H f → OldOnly f) (t : (Nat → D) → D) :
    ¬ derive (Joint G H) (.target t) := by
  apply old_theory_no_designated_derivation derive sound (Joint G H) P e base
  intro f member
  cases member with
  | inl g => exact freeG f g
  | inr h => exact freeH f h

theorem productive_joint_theory_division {D : Type}
    (derive : (ScopedFormula D → Prop) → ScopedFormula D → Prop)
    (sound : Sound derive) (G H : ScopedFormula D → Prop)
    (freeG : ∀ f, G f → OldOnly f)
    (t : (Nat → D) → D) (produces : derive (Joint G H) (.target t))
    (split : ∀ q : Prop, q ∨ ¬ q) :
    (¬ ∃ (P : D → Prop) (e : Nat → D), Satisfies (Joint G H) P e) ∨
    (∃ f, H f ∧ ¬ OldOnly f) := by
  cases split (∃ (P : D → Prop) (e : Nat → D), Satisfies (Joint G H) P e) with
  | inr no => exact Or.inl no
  | inl yes =>
    obtain ⟨P,e,base⟩ := yes
    apply Or.inr
    cases split (∃ f, H f ∧ ¬ OldOnly f) with
    | inl w => exact w
    | inr no =>
      exfalso
      apply free_joint_theory_no_target derive sound G H P e base freeG _ t produces
      intro f h
      cases split (OldOnly f) with
      | inl yes => exact yes
      | inr neg => exact False.elim (no ⟨f,h,neg⟩)

-- Arbitrary independent source indices preserve all report-only conditions.
-- The external truth of their shared content is not one of those conditions.
theorem arbitrary_reports_allow_denial {I : Type}
    (reports : I → Prop) (independent : I → I → Prop)
    (conditions : (I → Prop) → (I → I → Prop) → Prop)
    (holds : conditions reports independent) :
    ∃ actual : Prop, conditions reports independent ∧ ¬ actual :=
  ⟨False, holds, fun f => f⟩

theorem arbitrary_reports_allow_affirmation {I : Type}
    (reports : I → Prop) (independent : I → I → Prop)
    (conditions : (I → Prop) → (I → I → Prop) → Prop)
    (holds : conditions reports independent) :
    ∃ actual : Prop, conditions reports independent ∧ actual :=
  ⟨True, holds, True.intro⟩

end WaslFasl.ObligationsFifthPass

namespace WaslFasl.Q9DeletionValidity
open WaslFasl.FoundationCutReconstruction
open WaslFasl.SelectedOriginAudit

-- Local configurations encode arbitrary tuples by their support.
-- Their local truth value is fixed independently of the domain.
structure Constraints (Node : Type) where
  Local : Type
  Obligation : Type
  Witness : Type
  Conflict : Type
  localSupport : Local → Node → Prop
  localOK : Local → Prop
  witnessSupport : Obligation → Witness → Node → Prop
  witnessOK : Obligation → Witness → Prop
  conflictSupport : Conflict → Node → Prop

def LocalValid {N : Type} (C : Constraints N) (A : N → Prop) : Prop :=
  ∀ i, (∀ n, C.localSupport i n → A n) → C.localOK i

def WitnessValid {N : Type} (C : Constraints N) (A : N → Prop) : Prop :=
  ∀ i, ∃ j, C.witnessOK i j ∧ (∀ n, C.witnessSupport i j n → A n)

def ConflictFree {N : Type} (C : Constraints N) (A : N → Prop) : Prop :=
  ∀ i, ¬ (∀ n, C.conflictSupport i n → A n)

def Valid {N R : Type} (C : Constraints N) (B : N → Prop)
    (premise : R → N → Prop) (result : R → N) (A : N → Prop) : Prop :=
  (∀ n, A n ↔ Step B premise result A n) ∧
    LocalValid C A ∧ WitnessValid C A ∧ ConflictFree C A

structure Resource {N R : Type} (C : Constraints N)
    (premise : R → N → Prop) (result : R → N) where
  basis : N → Prop
  actual : N → Prop
  nonempty : ∃ n, actual n
  valid : Valid C basis premise result actual

theorem local_restriction {N : Type} (C : Constraints N)
    {A L : N → Prop} (sub : ∀ n, L n → A n)
    (h : LocalValid C A) : LocalValid C L := by
  intro i all
  exact h i (fun n hn => sub n (all n hn))

theorem conflict_restriction {N : Type} (C : Constraints N)
    {A L : N → Prop} (sub : ∀ n, L n → A n)
    (h : ConflictFree C A) : ConflictFree C L := by
  intro i all
  exact h i (fun n hn => sub n (all n hn))

theorem reduced_solution_subset {N R : Type}
    (B A : N → Prop) (premise : R → N → Prop) (result : R → N)
    (s : N) (exactA : ∀ n, A n ↔ Step B premise result A n) :
    ∀ n, Least (Without B s) premise result n → A n := by
  intro n member
  apply member A
  intro x hx
  apply (exactA x).mpr
  rcases hx with b | r
  · exact Or.inl b.1
  · exact Or.inr r

theorem reduced_solution_valid_iff_witnesses {N R : Type}
    (C : Constraints N) (B A : N → Prop)
    (premise : R → N → Prop) (result : R → N) (s : N)
    (h : Valid C B premise result A) :
    Valid C (Without B s) premise result
      (Least (Without B s) premise result) ↔
    WitnessValid C (Least (Without B s) premise result) := by
  constructor
  · intro v
    exact v.2.2.1
  · intro witnesses
    have sub := reduced_solution_subset B A premise result s h.1
    exact ⟨least_is_exact_solution _ _ _,
      local_restriction C sub h.2.1, witnesses,
      conflict_restriction C sub h.2.2.2⟩

theorem witnesses_from_retained_origins {N R : Type}
    (C : Constraints N) (B : N → Prop)
    (premise : R → N → Prop) (result : R → N) (s : N)
    (h : WitnessValid C (Without B s)) :
    WitnessValid C (Least (Without B s) premise result) := by
  intro i
  obtain ⟨j, good, support⟩ := h i
  exact ⟨j, good, fun n hn =>
    least_closed _ _ _ n (Or.inl (support n hn))⟩

theorem deleted_resource {N R : Type} (C : Constraints N)
    (premise : R → N → Prop) (result : R → N)
    (w : Resource C premise result) (s : N)
    (other : ∃ u, w.basis u ∧ u ≠ s)
    (blocked : ∀ r, result r = s →
      ¬ (∀ p, premise r p → w.actual p ∧ p ≠ s))
    (witnesses : WitnessValid C (Least (Without w.basis s) premise result)) :
    ∃ v : Resource C premise result,
      (∀ n, v.actual n ↔ Least (Without w.basis s) premise result n) ∧
      ¬ v.actual s := by
  obtain ⟨u, hu, hne⟩ := other
  have valid := (reduced_solution_valid_iff_witnesses C w.basis w.actual
    premise result s w.valid).mpr witnesses
  have present : Least (Without w.basis s) premise result u :=
    least_closed _ _ _ u (Or.inl ⟨hu, hne⟩)
  have closed := WaslFasl.Q23PriorRepair.complement_in_actual_is_closed
    (Without w.basis s) w.actual premise result s
    (fun n b => (w.valid.1 n).mpr (Or.inl b.1))
    (fun b => b.2 rfl)
    (fun r all => (w.valid.1 (result r)).mpr (Or.inr ⟨r, rfl, all⟩))
    blocked
  refine ⟨⟨Without w.basis s, Least (Without w.basis s) premise result,
    ⟨u, present⟩, valid⟩, fun _ => Iff.rfl, ?_⟩
  intro member
  exact (member _ closed).2 rfl

-- A nonempty retained domain does not by itself retain a designated witness.
theorem mere_nonempty_does_not_preserve_witness :
    ∃ (P A L : Bool → Prop),
      (∀ n, L n → A n) ∧ (∃ n, L n) ∧
      (∃ n, A n ∧ P n) ∧ ¬ (∃ n, L n ∧ P n) := by
  refine ⟨fun n => n = true, fun _ => True, fun n => n = false,
    fun _ _ => True.intro, ⟨false, rfl⟩, ⟨true, True.intro, rfl⟩, ?_⟩
  rintro ⟨n, hn, hp⟩
  exact Bool.noConfusion (hn.symm.trans hp)

end WaslFasl.Q9DeletionValidity

namespace WaslFasl.TerminalConstitutionAudit

def ActualRoot {A : Type} (actual : A → Prop) (prior : A → A → Prop) (x : A) : Prop :=
  actual x ∧ ∀ y, actual y → ¬ prior y x

def Reaches {A : Type} (prior : A → A → Prop) (a b : A) : Prop :=
  a = b ∨ prior a b

theorem reaches_compose {A : Type} (prior : A → A → Prop)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    {a b c : A} (ab : Reaches prior a b) (bc : Reaches prior b c) :
    Reaches prior a c := by
  rcases ab with same | first
  · subst b
    exact bc
  · rcases bc with same | second
    · subst c
      exact Or.inr first
    · exact Or.inr (trans a b c first second)

theorem actual_terminal_ancestor {A : Type} (actual : A → Prop)
    (prior : A → A → Prop) (ranked : WellFounded prior)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    ∀ x, actual x → ∃ r, ActualRoot actual prior r ∧ Reaches prior r x := by
  intro x
  induction x using ranked.induction with
  | h x earlier =>
    intro hx
    cases split (∃ y, actual y ∧ prior y x) with
    | inl yes =>
      obtain ⟨y, hy, edge⟩ := yes
      obtain ⟨r, root, path⟩ := earlier y edge hy
      exact ⟨r, root, reaches_compose prior trans path (Or.inr edge)⟩
    | inr no =>
      exact ⟨x, ⟨hx, fun y hy edge => no ⟨y, hy, edge⟩⟩, Or.inl rfl⟩

theorem terminal_excludes_generated_kind {A : Type} (actual kind : A → Prop)
    (prior : A → A → Prop)
    (generated : ∀ x, actual x → kind x → ∃ y, actual y ∧ prior y x)
    {r : A} (root : ActualRoot actual prior r) : ¬ kind r := by
  intro h
  obtain ⟨y, hy, edge⟩ := generated r root.1 h
  exact root.2 y hy edge

theorem every_actual_item_reaches_origin_outside_two_generated_kinds
    {A : Type} (actual act image : A → Prop)
    (prior : A → A → Prop) (ranked : WellFounded prior)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (split : ∀ q : Prop, q ∨ ¬ q)
    (actPrior : ∀ x, actual x → act x → ∃ y, actual y ∧ prior y x)
    (imagePrior : ∀ x, actual x → image x → ∃ y, actual y ∧ prior y x)
    (x : A) (hx : actual x) :
    ∃ r, ActualRoot actual prior r ∧ Reaches prior r x ∧ ¬ act r ∧ ¬ image r := by
  obtain ⟨r, root, path⟩ := actual_terminal_ancestor actual prior ranked trans split x hx
  exact ⟨r, root, path, terminal_excludes_generated_kind actual act prior actPrior root,
    terminal_excludes_generated_kind actual image prior imagePrior root⟩

theorem actual_endpoints_share_terminal_origin_of_uniquely_rooted_whole
    {A : Type} (actual : A → Prop) (prior : A → A → Prop)
    (ranked : WellFounded prior)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (split : ∀ q : Prop, q ∨ ¬ q)
    (a b whole : A) (ha : actual a) (hb : actual b)
    (aw : Reaches prior a whole) (bw : Reaches prior b whole)
    (unique : ∀ r s, ActualRoot actual prior r → ActualRoot actual prior s →
      Reaches prior r whole → Reaches prior s whole → r = s) :
    ∃ r, ActualRoot actual prior r ∧ Reaches prior r a ∧ Reaches prior r b := by
  obtain ⟨r, rootR, ra⟩ := actual_terminal_ancestor actual prior ranked trans split a ha
  obtain ⟨s, rootS, sb⟩ := actual_terminal_ancestor actual prior ranked trans split b hb
  have eq := unique r s rootR rootS
    (reaches_compose prior trans ra aw) (reaches_compose prior trans sb bw)
  exact ⟨r, rootR, ra, eq.symm ▸ sb⟩

-- Actual succession, two actual bearers, and one ordered relation do not
-- require identity of the bearers across the two stages.
theorem ordered_replacement_without_common_bearer :
    ∃ (present : Bool → Bool → Prop) (earlier : Bool → Bool → Prop),
      (∀ stage, ∃ x, present stage x) ∧
      (∀ stage x y, present stage x → present stage y → x = y) ∧
      earlier false true ∧
      (∀ s, ¬ earlier s s) ∧
      (∀ s t u, earlier s t → earlier t u → earlier s u) ∧
      ¬ (∃ x, present false x ∧ present true x) := by
  refine ⟨fun stage x => x = stage, fun s t => s = false ∧ t = true,
    ?_, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro stage
    exact ⟨stage, rfl⟩
  · intro _ _ _ h k
    exact h.trans k.symm
  · intro s h
    exact Bool.noConfusion (h.1.symm.trans h.2)
  · intro s t u h k
    exact ⟨h.1, k.2⟩
  · intro h
    obtain ⟨x, hx, hy⟩ := h
    exact Bool.noConfusion (hx.symm.trans hy)

-- Even a terminal ancestor outside the two generated kinds does not make
-- the represented content itself nonmental. A primitive mental determinant
-- may be prior to both acts without being a complete image or an act.
theorem mental_primitive_compatible_with_nonact_nonimage :
    ∃ (mental act image : Bool → Prop) (prior : Bool → Bool → Prop),
      (∀ x, mental x) ∧ act true ∧ ¬ act false ∧ ¬ image false ∧
      prior false true ∧ (∀ x, ¬ prior x false) := by
  refine ⟨fun _ => True, fun x => x = true, fun _ => False,
    fun x y => x = false ∧ y = true, fun _ => True.intro, rfl,
    ?_, id, ⟨rfl, rfl⟩, ?_⟩
  · intro h
    exact Bool.noConfusion h
  · intro x h
    exact Bool.noConfusion h.2

end WaslFasl.TerminalConstitutionAudit

namespace WaslFasl.PredicationBridgeAudit

-- Real privation, rather than mere absence of an individual, presupposes
-- a subject actual in the respect of the privation (Q14). True positive
-- existential predication presupposes a subject actual in its own respect (Q8.5).
theorem same_subject_of_actual_privation_and_acquisition
    {Stage Subject Form : Type}
    (actual : Stage → Subject → Prop)
    (privation acquisition : Stage → Subject → Form → Prop)
    (privSubject : ∀ t s f, privation t s f → actual t s)
    (acqSubject : ∀ t s f, acquisition t s f → actual t s)
    (split : ∀ p : Prop, p ∨ ¬ p)
    (first second : Stage) (s : Subject) (f : Form)
    (lost : privation first s f) (gained : acquisition second s f) :
    actual first s ∧ actual second s := by
  cases split (actual first s) with
  | inl yes =>
    cases split (actual second s) with
    | inl later => exact ⟨yes, later⟩
    | inr no => exact False.elim (no (acqSubject second s f gained))
  | inr no => exact False.elim (no (privSubject first s f lost))

theorem bearerless_acquisition_conflicts_with_actual_privation_of_same_subject
    {Stage Subject Form : Type}
    (actual : Stage → Subject → Prop)
    (privation acquisition : Stage → Subject → Form → Prop)
    (privSubject : ∀ t s f, privation t s f → actual t s)
    (acqSubject : ∀ t s f, acquisition t s f → actual t s)
    (split : ∀ p : Prop, p ∨ ¬ p)
    (first second : Stage) (s : Subject) (f : Form)
    (lost : privation first s f) (gained : acquisition second s f) :
    ¬ (∀ x, ¬ (actual first x ∧ actual second x)) := by
  intro none
  exact none s (same_subject_of_actual_privation_and_acquisition
    actual privation acquisition privSubject acqSubject split first second s f lost gained)

-- The external origin of a mental activity and its intentional target are
-- different roles. A common external source, a determinate shared content,
-- distinct acts, and correct as well as incorrect predications can coexist
-- with a mental-only target.
theorem common_external_source_does_not_make_shared_content_external :
    ∃ (external : Bool → Prop) (source target : Bool → Bool)
      (criterion : Bool → Prop),
      (∀ a, external (source a)) ∧
      (∀ a, ¬ external (target a)) ∧
      (∀ a, source a ≠ target a) ∧
      target false = target true ∧ false ≠ true ∧
      criterion (target false) ∧ ¬ criterion (source false) := by
  refine ⟨fun x => x = false, fun _ => false, fun _ => true,
    fun x => x = true, ?_, ?_, ?_, rfl, by decide, rfl, by decide⟩
  · intro _
    rfl
  · intro _ h
    exact Bool.noConfusion h
  · intro _ h
    exact Bool.noConfusion h

-- In the same model one common actual cause may persist, without being
-- the bearer of either stage's form. Causal community does not establish
-- inherence in that cause.
theorem one_preserved_cause_does_not_entail_one_preserved_bearer :
    ∃ (actual : Bool → Bool → Prop) (bearer : Bool → Bool → Prop)
      (cause : Bool → Bool),
      (∀ stage, actual stage (cause stage)) ∧
      cause false = cause true ∧
      (∀ stage, ∃ s, actual stage s ∧ bearer stage s) ∧
      (∀ stage s, bearer stage s → actual stage s) ∧
      ¬ (∃ s, bearer false s ∧ bearer true s) := by
  refine ⟨fun _ _ => True, fun stage s => s = stage, fun _ => false,
    fun _ => True.intro, rfl, ?_, ?_, ?_⟩
  · intro stage
    exact ⟨stage, True.intro, rfl⟩
  · intro _ _ _
    exact True.intro
  · rintro ⟨s, first, second⟩
    exact Bool.noConfusion (first.symm.trans second)

end WaslFasl.PredicationBridgeAudit

namespace WaslFasl.CarrierContentBridgeRepair

def Common {S : Type} (first later : S → Prop) : Prop :=
  ∃ s, first s ∧ later s

-- The actual attribution to two uniquely specified carriers supplies
-- the criterion for common inherence, not just a shared relation or cause.
theorem common_iff_identity_of_unique_carriers {S : Type}
    (first later : S → Prop) (a b : S)
    (fa : first a) (lb : later b)
    (uf : ∀ x, first x → x = a)
    (ul : ∀ x, later x → x = b) :
    Common first later ↔ a = b := by
  constructor
  · rintro ⟨s, fs, ls⟩
    exact (uf s fs).symm.trans (ul s ls)
  · intro same
    exact ⟨a, fa, same.symm ▸ lb⟩

theorem no_common_iff_distinct_unique_carriers {S : Type}
    (first later : S → Prop) (a b : S)
    (fa : first a) (lb : later b)
    (uf : ∀ x, first x → x = a)
    (ul : ∀ x, later x → x = b) :
    (¬ Common first later) ↔ a ≠ b := by
  have equiv := common_iff_identity_of_unique_carriers first later a b fa lb uf ul
  constructor
  · intro none eq
    exact none (equiv.mpr eq)
  · intro different common
    exact different (equiv.mp common)

theorem common_carrier_exact_division {S : Type}
    (first later : S → Prop) (a b : S)
    (fa : first a) (lb : later b)
    (uf : ∀ x, first x → x = a)
    (ul : ∀ x, later x → x = b)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    (Common first later ∧ a = b) ∨ (¬ Common first later ∧ a ≠ b) := by
  cases split (Common first later) with
  | inl yes =>
    exact Or.inl ⟨yes, (common_iff_identity_of_unique_carriers first later a b fa lb uf ul).mp yes⟩
  | inr no =>
    exact Or.inr ⟨no, (no_common_iff_distinct_unique_carriers first later a b fa lb uf ul).mp no⟩

theorem no_outside_carrier_division {S : Type}
    (first later : S → Prop) (a b : S)
    (fa : first a) (lb : later b)
    (uf : ∀ x, first x → x = a)
    (ul : ∀ x, later x → x = b)
    (split : ∀ q : Prop, q ∨ ¬ q) :
    ¬ ¬ ((Common first later ∧ a = b) ∨ (¬ Common first later ∧ a ≠ b)) :=
  fun outside => outside (common_carrier_exact_division first later a b fa lb uf ul split)

-- A material profile fixes content iff its content is invariant on all
-- fibers; a right factor can be specified by its unique graph without choice.
theorem content_material_graph_iff_invariance {R M C : Type}
    (material : R → M) (content : R → C) :
    (∀ r s, material r = material s → content r = content s) ↔
      (∀ m c d, (∃ r, material r = m ∧ content r = c) →
        (∃ s, material s = m ∧ content s = d) → c = d) := by
  constructor
  · intro invariant m c d hc hd
    obtain ⟨r, rm, rc⟩ := hc
    obtain ⟨s, sm, sd⟩ := hd
    exact rc.symm.trans ((invariant r s (rm.trans sm.symm)).trans sd)
  · intro unique r s same
    exact unique (material r) (content r) (content s)
      ⟨r, rfl, rfl⟩ ⟨s, same.symm, rfl⟩

theorem distinct_contents_refute_determination_by_same_material
    {R M C : Type} (material : R → M) (content : R → C)
    (r s : R) (same : material r = material s)
    (different : content r ≠ content s) :
    ¬ (∀ x y, material x = material y → content x = content y) :=
  fun determines => different (determines r s same)

theorem content_discriminant_refutes_material_determination
    {R M C : Type} (material : R → M) (content : R → C)
    (fact : C → Prop) (r s : R)
    (same : material r = material s)
    (yes : fact (content r)) (no : ¬ fact (content s)) :
    ¬ (∀ x y, material x = material y → content x = content y) := by
  intro determines
  exact no (determines r s same ▸ yes)

theorem content_discriminant_refutes_material_verdict
    {R M C : Type} (material : R → M) (content : R → C)
    (fact : C → Prop) (r s : R)
    (same : material r = material s)
    (yes : fact (content r)) (no : ¬ fact (content s)) :
    ¬ (∃ test : M → Prop, ∀ x, fact (content x) ↔ test (material x)) := by
  intro factor
  obtain ⟨test, exactTest⟩ := factor
  exact no ((exactTest s).mpr (same ▸ (exactTest r).mp yes))

theorem material_verdict_iff_invariant_content_predication
    {R M C : Type} (material : R → M) (content : R → C)
    (fact : C → Prop) :
    (∃ test : M → Prop, ∀ r, fact (content r) ↔ test (material r)) ↔
    (∀ r s, material r = material s → (fact (content r) ↔ fact (content s))) :=
  WaslFasl.FirstTenAudit.criterion_factorization_iff_invariance material
    (fun r => fact (content r))

theorem calibrated_witness_refutes_denial_of_external_source
    {W S : Type} (valid : W → Prop) (source : W → S)
    (external applies : S → Prop)
    (calibration : ∀ w, valid w → external (source w) ∧ applies (source w))
    (w : W) (verified : valid w) :
    ¬ (∀ s, ¬ (external s ∧ applies s)) :=
  fun denied => denied (source w) (calibration w verified)

end WaslFasl.CarrierContentBridgeRepair

namespace WaslFasl.CarrierContentFollowup

-- A verified instance is a witness for exactly its calibrated source.
-- The binary division explicitly refutes both branches of the denial.
theorem calibrated_source_split {W S : Type}
    (source : W → S) (external applies : S → Prop)
    (split : ∀ q : Prop, q ∨ ¬ q) (w : W) :
    (external (source w) ∧ applies (source w)) ∨
    ¬ (external (source w) ∧ applies (source w)) :=
  split _

theorem calibrated_source_no_outside {W S : Type}
    (source : W → S) (external applies : S → Prop)
    (split : ∀ q : Prop, q ∨ ¬ q) (w : W) :
    ¬ ¬ ((external (source w) ∧ applies (source w)) ∨
    ¬ (external (source w) ∧ applies (source w))) :=
  fun outside => outside (calibrated_source_split source external applies split w)

theorem calibrated_source_present_branch {S : Type} (external applies : S → Prop)
    (s : S) (denied : ¬ ∃ x, external x ∧ applies x)
    (positive : external s ∧ applies s) : False :=
  denied ⟨s, positive⟩

theorem calibrated_source_absent_branch {W S : Type} (valid : W → Prop)
    (source : W → S) (external applies : S → Prop)
    (calibration : ∀ w, valid w → external (source w) ∧ applies (source w))
    (w : W) (verified : valid w)
    (negative : ¬ (external (source w) ∧ applies (source w))) : False :=
  negative (calibration w verified)

theorem calibrated_source_by_reductio {W S : Type} (valid : W → Prop)
    (source : W → S) (external applies : S → Prop)
    (calibration : ∀ w, valid w → external (source w) ∧ applies (source w))
    (split : ∀ q : Prop, q ∨ ¬ q)
    (w : W) (verified : valid w) :
    ∃ s, external s ∧ applies s := by
  cases split (∃ s, external s ∧ applies s) with
  | inl yes => exact yes
  | inr denied =>
    exfalso
    cases calibrated_source_split source external applies split w with
    | inl yes => exact calibrated_source_present_branch external applies (source w) denied yes
    | inr no => exact calibrated_source_absent_branch valid source external applies calibration w verified no

-- The identity of underlying objects does not identify their role-indexed
-- predications. The contradiction is on the full role-indexed subject.
theorem role_indexed_identity_conflicts_with_distinction {S R : Type}
    (s t : S) (a b : R) (different : a ≠ b) :
    (s, a) ≠ (t, b) := by
  intro eq
  exact different (congrArg Prod.snd eq)

theorem role_distinction_compatible_with_same_subject {S : Type} (s : S) :
    ∃ a b : S × Bool, a.1 = b.1 ∧ a ≠ b := by
  exact ⟨(s, false), (s, true), rfl,
    role_indexed_identity_conflicts_with_distinction s s false true (by decide)⟩

end WaslFasl.CarrierContentFollowup

namespace WaslFasl.BridgeMaterialHierarchy

-- An identified pair of carriers and a proof of common inherence
-- yield identity even when the underlying ranks differ.
theorem common_iff_no_disjointness {S : Type}
    (first later : S → Prop) (split : ∀ p : Prop, p ∨ ¬ p) :
    (∃ x, first x ∧ later x) ↔ ¬ (∀ x, first x → ¬ later x) := by
  constructor
  · rintro ⟨x, a, b⟩ disjoint
    exact disjoint x a b
  · intro no
    cases split (∃ x, first x ∧ later x) with
    | inl yes => exact yes
    | inr absent =>
      exact False.elim (no (fun x a b => absent ⟨x, a, b⟩))

def Determines {R M C : Type} (material : R → M) (content : R → C) : Prop :=
  ∀ r s, material r = material s → content r = content s

theorem refinement_preserves_determination {R M N C : Type}
    (coarse : R → M) (fine : R → N) (content : R → C)
    (projection : N → M) (refines : ∀ r, projection (fine r) = coarse r)
    (hDetermines : Determines coarse content) :
    Determines fine content := by
  intro r s same
  apply hDetermines r s
  exact (refines r).symm.trans ((congrArg projection same).trans (refines s))

theorem failure_of_refinement_refutes_coarse_sufficiency {R M N C : Type}
    (coarse : R → M) (fine : R → N) (content : R → C)
    (projection : N → M) (refines : ∀ r, projection (fine r) = coarse r)
    (fails : ¬ Determines fine content) :
    ¬ Determines coarse content :=
  fun hDetermines => fails (refinement_preserves_determination coarse fine content
    projection refines hDetermines)

-- Failure at a coarse profile does not propagate to a richer profile.
-- Both profiles and the contents may be wholly mental in the tested model.
theorem coarse_failure_compatible_with_mental_fine_sufficiency :
    ∃ (coarse : Bool → Unit) (fine content : Bool → Bool)
      (mental : Bool → Prop),
      (∀ r, mental (content r)) ∧
      (¬ Determines coarse content) ∧ Determines fine content := by
  refine ⟨fun _ => (), id, id, fun _ => True, fun _ => True.intro, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (h false true rfl)
  · intro _ _ same
    exact same

end WaslFasl.BridgeMaterialHierarchy

namespace WaslFasl.NumericalRestoration

-- The opponent's rule concerns restoration of a designated earlier
-- individual, not global injectivity of all descriptions.
theorem profile_restoration_refuted {A P : Type} (profile : A → P)
    (later : A → Prop) (s p q : A)
    (pLater : later p) (qLater : later q)
    (different : p ≠ q)
    (pMatches : profile p = profile s) (qMatches : profile q = profile s) :
    ¬ (∀ x, later x → profile x = profile s → x = s) := by
  intro restoration
  exact different ((restoration p pLater pMatches).trans
    (restoration q qLater qMatches).symm)

theorem designated_profile_not_unique {A : Type} (s p q : A)
    (different : p ≠ q) :
    ¬ (p = s ∧ q = s) := by
  intro both
  exact different (both.1.trans both.2.symm)

theorem designation_needs_additional_fact {A P : Type} (profile : A → P)
    (selected : A → Prop) (p q : A)
    (same : profile p = profile q) (yes : selected p) (no : ¬ selected q) :
    ¬ (∀ x y, profile x = profile y → selected x → selected y) := by
  intro invariant
  exact no (invariant p q same yes)

-- Finite chains with arbitrary intermediate nodes and arbitrary edge relation.
inductive Transport {A : Type} (edge : A → A → Prop) : A → A → Prop where
  | stay (a : A) : Transport edge a a
  | extend {a b c : A} : Transport edge a b → edge b c → Transport edge a c

-- Every chain leaving the earlier side contains a crossing edge.
theorem transport_chain_crosses_cut {A : Type} (edge : A → A → Prop)
    (before : A → Prop) (split : ∀ x, before x ∨ ¬ before x)
    {a b : A} (path : Transport edge a b) :
    before a → ¬ before b →
      ∃ x y, edge x y ∧ before x ∧ ¬ before y := by
  induction path with
  | stay =>
    intro yes no
    exact False.elim (no yes)
  | @extend b c path link ih =>
    intro yes no
    cases split b with
    | inl prior => exact ⟨b,c,link,prior,no⟩
    | inr after => exact ih yes after

theorem no_connected_restoration_without_crossing {A C : Type}
    (edge : A → A → Prop) (before : A → Prop) (middle : C → Prop)
    (split : ∀ x, before x ∨ ¬ before x)
    (carries : ∀ x y, edge x y → before x → ¬ before y → ∃ k, middle k)
    (absent : ∀ k, ¬ middle k)
    {a b : A} (early : before a) (late : ¬ before b) :
    ¬ Transport edge a b := by
  intro path
  obtain ⟨x,y,e,p,n⟩ := transport_chain_crosses_cut edge before split path early late
  obtain ⟨k,h⟩ := carries x y e p n
  exact absent k h

-- Audit: ordinary equality permits a gap in time-indexed existence, even
-- when no entity is present in the middle. Equality itself is not a path.
theorem identity_with_empty_middle :
    ∃ present : Nat → Unit → Prop,
      present 0 () ∧ (∀ x, ¬ present 1 x) ∧ present 2 () ∧ (() : Unit) = () := by
  refine ⟨fun n _ => n = 0 ∨ n = 2, Or.inl rfl, ?_, Or.inr rfl, rfl⟩
  intro x h
  cases h with
  | inl e => exact (by decide : (1 : Nat) ≠ 0) e
  | inr e => exact (by decide : (1 : Nat) ≠ 2) e

-- The mere absence of middle relata does not entail that every
-- two-place relation between earlier and later relata is absent.
theorem direct_relation_with_empty_middle :
    ∃ (present : Nat → Prop) (rel : Nat → Nat → Prop),
      present 0 ∧ ¬ present 1 ∧ present 2 ∧ rel 0 2 ∧
      (∀ x y, rel x y → present x ∧ present y) := by
  refine ⟨fun n => n = 0 ∨ n = 2, fun x y => x = 0 ∧ y = 2,
    Or.inl rfl, ?_, Or.inr rfl, ⟨rfl,rfl⟩, ?_⟩
  · intro h
    cases h with
    | inl e => exact (by decide : (1 : Nat) ≠ 0) e
    | inr e => exact (by decide : (1 : Nat) ≠ 2) e
  · intro x y h
    exact ⟨Or.inl h.1, Or.inr h.2⟩

end WaslFasl.NumericalRestoration

namespace WaslFasl.PrimitiveIdentitySymmetry

theorem exclusive_identity {A : Type} (s p q : A)
    (different : p ≠ q) (assigned : p = s) : q ≠ s := by
  intro other
  exact different (assigned.trans other.symm)

-- A test index may stand for any already specified unary, relational,
-- or quantified condition of the candidate occurrence.
inductive EvidenceFormula (I : Type) where
  | atom : I → EvidenceFormula I
  | bottom : EvidenceFormula I
  | both : EvidenceFormula I → EvidenceFormula I → EvidenceFormula I
  | either : EvidenceFormula I → EvidenceFormula I → EvidenceFormula I
  | implies : EvidenceFormula I → EvidenceFormula I → EvidenceFormula I

def eval {A I : Type} (test : I → A → Prop) (x : A) : EvidenceFormula I → Prop
  | .atom i => test i x
  | .bottom => False
  | .both f g => eval test x f ∧ eval test x g
  | .either f g => eval test x f ∨ eval test x g
  | .implies f g => eval test x f → eval test x g

theorem formula_invariance {A I : Type} (test : I → A → Prop) (p q : A)
    (symmetry : ∀ i, test i p ↔ test i q) (f : EvidenceFormula I) :
    eval test p f ↔ eval test q f := by
  induction f with
  | atom i => exact symmetry i
  | bottom => exact Iff.rfl
  | both f g hf hg =>
    exact ⟨fun h => ⟨hf.mp h.1, hg.mp h.2⟩,
      fun h => ⟨hf.mpr h.1, hg.mpr h.2⟩⟩
  | either f g hf hg =>
    exact ⟨Or.imp hf.mp hg.mp, Or.imp hf.mpr hg.mpr⟩
  | implies f g hf hg =>
    exact ⟨fun h a => hg.mp (h (hf.mpr a)),
      fun h a => hg.mpr (h (hf.mp a))⟩

-- Equality concerns numerical references, not occurrence labels.
-- The no-arbitrary-split premise is derived for every defined test.
theorem symmetric_definition_impossible {A R I : Type}
    (test : I → A → Prop) (referent : A → R) (s : R) (p q : A)
    (different : referent p ≠ referent q)
    (symmetry : ∀ i, test i p ↔ test i q)
    (assigned : referent p = s) :
    ¬ ∃ f : EvidenceFormula I, ∀ x, eval test x f ↔ referent x = s := by
  intro h
  obtain ⟨f, defines⟩ := h
  have hp : eval test p f := (defines p).mpr assigned
  have hq : eval test q f := (formula_invariance test p q symmetry f).mp hp
  exact different (assigned.trans ((defines q).mp hq).symm)

theorem separating_evidence {A R I : Type}
    (test : I → A → Prop) (referent : A → R) (s : R) (p q : A)
    (different : referent p ≠ referent q) (assigned : referent p = s)
    (f : EvidenceFormula I) (defines : ∀ x, eval test x f ↔ referent x = s)
    (split : ∀ x : Prop, x ∨ ¬ x) :
    ∃ i, ¬ (test i p ↔ test i q) := by
  cases split (∃ i, ¬ (test i p ↔ test i q)) with
  | inl yes => exact yes
  | inr no =>
    exfalso
    have sym : ∀ i, test i p ↔ test i q := by
      intro i
      cases split (test i p ↔ test i q) with
      | inl yes => exact yes
      | inr neq => exact False.elim (no ⟨i,neq⟩)
    exact symmetric_definition_impossible test referent s p q different sym assigned ⟨f,defines⟩

-- Audit only: none is the first occurrence; some false and some true
-- are two simultaneous later occurrences. Their numerical references
-- are not their occurrence labels.
def stage : Option Bool → Nat
  | none => 0
  | some _ => 2

def swapOccurrence : Option Bool → Option Bool
  | none => none
  | some b => some (!b)

def numericalRef : Option Bool → Bool
  | none => false
  | some b => b

theorem swap_involutive : ∀ x, swapOccurrence (swapOccurrence x) = x := by
  intro x
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

theorem swap_preserves_stage : ∀ x, stage (swapOccurrence x) = stage x := by
  intro x
  cases x <;> rfl

theorem swap_preserves_occurrence_equality (x y : Option Bool) :
    swapOccurrence x = swapOccurrence y ↔ x = y := by
  constructor
  · intro h
    exact (swap_involutive x).symm.trans
      ((congrArg swapOccurrence h).trans (swap_involutive y))
  · intro h
    exact congrArg swapOccurrence h

theorem no_middle_occurrence : ∀ x, stage x ≠ 1 := by
  intro x
  cases x with
  | none => decide
  | some b => change (2 : Nat) ≠ 1; decide

theorem primitive_reference_breaks_base_symmetry :
    swapOccurrence none = none ∧
    swapOccurrence (some false) = some true ∧
    (∀ x, stage (swapOccurrence x) = stage x) ∧
    (∀ x, stage x ≠ 1) ∧
    numericalRef (some false) = numericalRef none ∧
    numericalRef (some true) ≠ numericalRef none ∧
    numericalRef (some false) ≠ numericalRef (some true) := by
  exact ⟨rfl,rfl,swap_preserves_stage,no_middle_occurrence,rfl,by decide,by decide⟩

end WaslFasl.PrimitiveIdentitySymmetry

namespace WaslFasl.LocalIdentityDifference

-- The designation rule is tested only on later candidates, and genuine
-- identity is equality of references. An arbitrary family of conditions
-- includes any proposed local differentiator.
theorem repeated_local_material_cannot_designate
    {A R I : Type} (material : I → A → Prop)
    (candidate : A → Prop) (refers : A → R)
    (s : R) (p q : A)
    (hp : candidate p) (hq : candidate q)
    (distinct : refers p ≠ refers q)
    (same : ∀ i, material i p ↔ material i q)
    (identity : refers p = s) :
    ¬ ∃ required : I → Prop,
      ∀ x, candidate x → ((∀ i, required i → material i x) ↔ refers x = s) := by
  intro claim
  obtain ⟨required, defines⟩ := claim
  have allp := (defines p hp).mpr identity
  have allq : ∀ i, required i → material i q := by
    intro i r
    exact (same i).mp (allp i r)
  exact distinct (identity.trans ((defines q hq).mp allq).symm)

-- A condition first acquired after the original occurrence cannot be a
-- necessary condition for the original occurrence in its original respect.
theorem new_condition_not_original_requirement {T : Type}
    (original condition : T → Prop) (first : T)
    (actual : original first) (absent : ¬ condition first) :
    ¬ (∀ t, original t → condition t) := by
  intro necessary
  exact absent (necessary first actual)

-- Merely taking a local marker as unique does not determine whether its
-- bearer has the earlier reference. Two interpretations have the same
-- local marker and occurrence stages, but differ in the reference map.
open WaslFasl.PrimitiveIdentitySymmetry

def localMarker (x : Option Bool) : Prop := x = some false

def alternativeRef (x : Option Bool) : Bool := numericalRef (swapOccurrence x)

theorem marker_unique_at_later_stage :
    stage (some false) = 2 ∧ localMarker (some false) ∧
    (∀ x, localMarker x → x = some false) ∧ ¬ localMarker none := by
  exact ⟨rfl,rfl,fun _ h => h,by unfold localMarker; decide⟩

theorem same_unique_local_marker_allows_opposite_assignments :
    (∀ x, stage x ≠ 1) ∧
    numericalRef none = alternativeRef none ∧
    numericalRef (some false) = numericalRef none ∧
    alternativeRef (some false) ≠ alternativeRef none ∧
    numericalRef (some false) ≠ numericalRef (some true) ∧
    alternativeRef (some false) ≠ alternativeRef (some true) := by
  exact ⟨no_middle_occurrence,rfl,rfl,by decide,by decide,by decide⟩

-- Two different predicates can be extensionally equivalent at the
-- selected candidates without a derivation of one from the other.
theorem identity_predicate_alias_not_independent {A R : Type}
    (refers : A → R) (s : R) (alias : A → Prop)
    (equiv : ∀ x, alias x ↔ refers x = s)
    (p : A)
    (noIdentity : ¬ refers p = s) :
    ¬ alias p := by
  intro a
  exact noIdentity ((equiv p).mp a)

end WaslFasl.LocalIdentityDifference

namespace WaslFasl.DetachableIdentitySign

-- The candidate whose reference is the original must be specified;
-- mere existence of two signless candidates does not specify it.
theorem signless_symmetric_candidates_refute_uniform_designation
    {A R I : Type} (material : I → A → Prop)
    (sign : A → Prop) (refers : A → R) (s : R) (p q : A)
    (distinct : refers p ≠ refers q)
    (absentP : ¬ sign p) (absentQ : ¬ sign q)
    (same : ∀ i, material i p ↔ material i q)
    (restored : refers p = s) :
    ¬ (∀ x y, (∀ i, material i x ↔ material i y) →
      ¬ sign x → ¬ sign y → (refers x = s ↔ refers y = s)) := by
  intro invariant
  exact distinct (restored.trans ((invariant p q same absentP absentQ).mp restored).symm)

-- Detaching a sign can show that the sign is not necessary for identity.
-- This is distinct from detaching all materials of individuation.
theorem detachable_sign_not_necessary {A R : Type}
    (sign : A → Prop) (refers : A → R) (s : R)
    (witness : ∃ x, refers x = s ∧ ¬ sign x) :
    ¬ (∀ x, refers x = s → sign x) := by
  intro necessary
  obtain ⟨x,identical,absent⟩ := witness
  exact absent (necessary x identical)

-- Audit: a local sign may be absent from both later candidates while
-- their numerical references remain different and one is the old reference.
def ref (x : Option Bool) : Bool := x.getD false

def sign (w : Bool) (x : Option Bool) : Prop :=
  w = true ∧ x = some false

def stage (x : Option Bool) : Nat :=
  match x with
  | none => 0
  | some _ => 2

theorem detachable_sign_with_primitive_identity :
    (∀ x, stage x ≠ 1) ∧
    sign true (some false) ∧
    (∀ x, sign true x → x = some false) ∧
    ¬ sign false (some false) ∧
    ¬ sign false (some true) ∧
    ref (some false) = ref none ∧
    ref (some true) ≠ ref none ∧
    ref (some false) ≠ ref (some true) := by
  refine ⟨?_,⟨rfl,rfl⟩,fun _ h => h.2,?_,?_,rfl,?_,?_⟩
  · intro x
    cases x with
    | none => change (0 : Nat) ≠ 1; decide
    | some b => change (2 : Nat) ≠ 1; decide
  · intro h
    exact Bool.noConfusion h.1
  · intro h
    exact Bool.noConfusion h.1
  · change true ≠ false
    decide
  · change false ≠ true
    decide

-- Two independent modal questions: necessity and constitutive priority.
-- Necessity by itself cannot determine a separately specified priority.
theorem necessary_predicate_with_no_priority :
    ∃ (identity sign : Bool → Prop) (constitutive : Bool → Bool → Prop),
      (∀ x, identity x → sign x) ∧ identity true ∧
      ¬ constitutive true true := by
  exact ⟨fun x => x = true,fun x => x = true,fun _ _ => False,
    fun _ h => h,rfl,fun h => h⟩

end WaslFasl.DetachableIdentitySign

namespace WaslFasl.IndividuationMaterialAudit

-- The first premise of the proposed proof is congruence, not a new axiom.
theorem identity_preserves_individuation {A I : Type} (indiv : A → I)
    {s p : A} (same : p = s) : indiv p = indiv s :=
  congrArg indiv same

-- Genuine first origination is stronger than absence in the middle.
theorem fresh_material_excludes_identity {A I T : Type}
    (indiv : A → I) (present : T → I → Prop) (first : T) (s p : A)
    (old : present first (indiv s))
    (fresh : ¬ present first (indiv p)) : p ≠ s := by
  intro same
  exact fresh ((congrArg indiv same).symm ▸ old)

-- If material is truly individuating, the proposed "new is distinct"
-- premise at the disputed pair is equivalent to the desired inequality.
theorem distinct_material_iff_distinct_reference {A I : Type}
    (indiv : A → I) (s p : A)
    (individuates : ∀ x y, indiv x = indiv y → x = y) :
    indiv p ≠ indiv s ↔ p ≠ s := by
  constructor
  · intro different same
    exact different (congrArg indiv same)
  · intro different same
    exact different (individuates p s same)

-- Audit only: an injective material assignment and a complete empty
-- middle are consistent with the same reference at the two endpoints.
def materialPresent (t : Nat) (_ : Bool) : Prop := t = 0 ∨ t = 2

theorem gap_does_not_entail_fresh_material :
    (∀ i : Bool, ¬ materialPresent 1 i) ∧
    materialPresent 0 false ∧ materialPresent 2 false ∧
    (∀ x y : Bool, x = y → x = y) ∧
    ¬ ((¬ materialPresent 1 false) → (false : Bool) ≠ false) := by
  have absent : ∀ i : Bool, ¬ materialPresent 1 i := by
    intro i h
    change (1 : Nat) = 0 ∨ (1 : Nat) = 2 at h
    cases h with
    | inl e => exact (by decide : (1 : Nat) ≠ 0) e
    | inr e => exact (by decide : (1 : Nat) ≠ 2) e
  refine ⟨absent,Or.inl rfl,Or.inr rfl,fun _ _ h => h,?_⟩
  intro fresh
  exact fresh (absent false) rfl

end WaslFasl.IndividuationMaterialAudit

namespace WaslFasl.IndividuationDescent

def Gap {A T : Type} (present : T → A → Prop)
    (first middle last : T) (x : A) : Prop :=
  present first x ∧ ¬ present middle x ∧ present last x

theorem gap_transfers_to_material {A I T : Type}
    (present : T → A → Prop) (materialPresent : T → I → Prop)
    (indiv : A → I) (first middle last : T) (x : A)
    (required : ∀ t, present t x → materialPresent t (indiv x))
    (total : ¬ materialPresent middle (indiv x))
    (restored : Gap present first middle last x) :
    Gap materialPresent first middle last (indiv x) :=
  ⟨required first restored.1, total, required last restored.2.2⟩

-- A descending argument must also cover a minimal instance.
theorem gap_requires_terminal_case {A : Type}
    (prior : A → A → Prop) (gap : A → Prop)
    (wf : WellFounded prior)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (x : A) (hx : gap x) :
    ∃ y, gap y ∧ ∀ z, prior z y → ¬ gap z := by
  induction x using wf.induction with
  | h x ih =>
    cases split (∃ y, prior y x ∧ gap y) with
    | inl existsLower =>
      obtain ⟨y,hy,hg⟩ := existsLower
      exact ih y hy hg
    | inr noLower =>
      exact ⟨x,hx,fun z hz hg => noLower ⟨z,hz,hg⟩⟩

theorem universal_strict_descent_excludes_gap {A : Type}
    (prior : A → A → Prop) (gap : A → Prop)
    (wf : WellFounded prior)
    (everyGap : ∀ x, gap x → ∃ y, prior y x ∧ gap y) :
    ∀ x, ¬ gap x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    obtain ⟨y,hy,hg⟩ := everyGap x hx
    exact ih y hy hg

end WaslFasl.IndividuationDescent

namespace WaslFasl.PriorChoiceChain

-- Reachable root, rather than an unrelated witness of sufficiency.
theorem root_reached {A : Type} (occurs sufficient : A → Prop)
    (prior : A → A → Prop) (wf : WellFounded prior)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (division : ∀ c, occurs c → sufficient c ∨ ∃ p, prior p c ∧ occurs p) :
    ∀ c, occurs c → ∃ r, occurs r ∧ sufficient r ∧ (r = c ∨ prior r c) := by
  intro c
  induction c using wf.induction with
  | h c ih =>
    intro actual
    cases division c actual with
    | inl enough => exact ⟨c,actual,enough,Or.inl rfl⟩
    | inr preceding =>
      obtain ⟨p,hp,op⟩ := preceding
      obtain ⟨r,orr,sr,reach⟩ := ih p hp op
      cases reach with
      | inl eq => exact ⟨r,orr,sr,Or.inr (eq.symm ▸ hp)⟩
      | inr earlier => exact ⟨r,orr,sr,Or.inr (trans r p c earlier hp)⟩

def Fixed {W A : Type} (history : W → Prop) (actual : W → A → Prop)
    (x : A) : Prop := ∀ w, history w → actual w x

-- A completed local transfer composes with an invariant predecessor.
theorem fixed_predecessor_requires_sufficient_transfer {W A : Type}
    (history : W → Prop) (actual : W → A → Prop) (p c : A)
    (fixed : Fixed history actual p)
    (transfer : ∀ w, history w → actual w p → actual w c) :
    Fixed history actual c := by
  intro w hw
  exact transfer w hw (fixed w hw)

theorem every_chain_choice_is_fixed {W A : Type}
    (history : W → Prop) (actual : W → A → Prop) (observed : A → Prop)
    (prior : A → A → Prop) (wf : WellFounded prior)
    (division : ∀ c, observed c →
      Fixed history actual c ∨
        ∃ p, prior p c ∧ observed p ∧
          (∀ w, history w → actual w p → actual w c)) :
    ∀ c, observed c → Fixed history actual c := by
  intro c
  induction c using wf.induction with
  | h c ih =>
    intro hc
    cases division c hc with
    | inl fixed => exact fixed
    | inr previous =>
      obtain ⟨p,hp,op,transfer⟩ := previous
      exact fixed_predecessor_requires_sufficient_transfer history actual p c
        (ih p hp op) transfer

-- Audit: a fixed root and an actual prior link can coexist with a
-- varying successor; precedence itself is not sufficient transfer.
def actual (w : Bool) (n : Nat) : Prop :=
  n = 0 ∨ (n = 1 ∧ w = true)

theorem fixed_root_with_varying_successor :
    Fixed (fun _ : Bool => True) actual 0 ∧
    actual true 1 ∧ ¬ actual false 1 ∧
    (0 : Nat) < 1 ∧
    (∀ n, actual true n →
      Fixed (fun _ : Bool => True) actual n ∨
      ∃ p, p < n ∧ actual true p) := by
  refine ⟨fun _ _ => Or.inl rfl,Or.inr ⟨rfl,rfl⟩,?_,by decide,?_⟩
  · intro h
    cases h with
    | inl h => exact (by decide : (1 : Nat) ≠ 0) h
    | inr h => exact Bool.noConfusion h.2
  · intro n h
    cases h with
    | inl eq =>
      subst n
      exact Or.inl (fun _ _ => Or.inl rfl)
    | inr eq =>
      obtain ⟨en,_⟩ := eq
      subst n
      exact Or.inr ⟨0,by decide,Or.inl rfl⟩

end WaslFasl.PriorChoiceChain

namespace WaslFasl.ConcurrentSpecification

theorem self_specification_impossible {A : Type}
    (specifies : A → A → Prop) (wf : WellFounded specifies)
    (x : A) : ¬ specifies x x := by
  induction x using wf.induction with
  | h x ih =>
    intro loop
    exact ih x loop loop

theorem concurrent_root {A : Type} (occurs priorSufficient : A → Prop)
    (specifies : A → A → Prop) (wf : WellFounded specifies)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (dependent : ∀ x, occurs x → ¬ priorSufficient x →
      ∃ y, specifies y x ∧ occurs y) :
    ∀ x, occurs x → ∃ r, occurs r ∧ priorSufficient r := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    cases split (priorSufficient x) with
    | inl enough => exact ⟨x,hx,enough⟩
    | inr notEnough =>
      obtain ⟨y,hy,oy⟩ := dependent x hx notEnough
      exact ih y hy oy

-- A jointly sufficient collection is used, not a single predecessor.
theorem all_fixed_from_complete_transfer {A W : Type}
    (actual : W → A → Prop) (history : W → Prop) (observed : A → Prop)
    (prior : A → A → Prop) (wf : WellFounded prior)
    (explanation : ∀ x, observed x →
      ∃ basis : A → Prop,
        (∀ y, basis y → prior y x ∧ observed y) ∧
        (∀ w, history w → (∀ y, basis y → actual w y) → actual w x)) :
    ∀ x, observed x → ∀ w, history w → actual w x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx w hw
    obtain ⟨basis,rank,transfer⟩ := explanation x hx
    apply transfer w hw
    intro y hy
    exact ih y (rank y hy).1 (rank y hy).2 w hw

theorem first_unfixed_requires_missing_transfer {A : Type}
    (actual alternate : A → Prop) (prior : A → A → Prop)
    (wf : WellFounded prior) (split : ∀ P : Prop, P ∨ ¬ P)
    (x : A) (hx : actual x) (nx : ¬ alternate x) :
    ∃ z, actual z ∧ ¬ alternate z ∧
      ¬ ∃ basis : A → Prop,
        (∀ y, basis y → prior y z ∧ actual y) ∧
        ((∀ y, basis y → alternate y) → alternate z) := by
  have find : ∀ x, actual x → ¬ alternate x →
      ∃ z, actual z ∧ ¬ alternate z ∧
        (∀ y, prior y z → actual y → alternate y) := by
    intro c
    induction c using wf.induction with
    | h c ih =>
      intro hc nc
      cases split (∃ y, prior y c ∧ actual y ∧ ¬ alternate y) with
      | inl prev =>
        obtain ⟨y,hy,ay,ny⟩ := prev
        exact ih y hy ay ny
      | inr none =>
        refine ⟨c,hc,nc,?_⟩
        intro y hy ay
        cases split (alternate y) with
        | inl yes => exact yes
        | inr no => exact False.elim (none ⟨y,hy,ay,no⟩)
  obtain ⟨z,hz,nz,preserved⟩ := find x hx nx
  refine ⟨z,hz,nz,?_⟩
  intro sufficient
  obtain ⟨basis,rank,transfer⟩ := sufficient
  apply nz
  apply transfer
  intro y hy
  exact preserved y (rank y hy).1 (rank y hy).2

-- Audit: co-occurrence at one time need not be reflexive rank.
-- A fixed root can precede a varying concurrent event in rank.
def sameTime (_ : Bool) : Nat := 0
def specifies (x y : Bool) : Prop := x = false ∧ y = true
def actual (w x : Bool) : Prop := x = false ∨ w = true

theorem specifies_wf : WellFounded specifies := by
  have bottom : Acc specifies false := by
    constructor
    intro y hy
    exact False.elim (Bool.noConfusion hy.2)
  constructor
  intro x
  cases x with
  | false => exact bottom
  | true =>
    constructor
    intro y hy
    have eq := hy.1
    subst y
    exact bottom

theorem concurrent_root_does_not_fix_effect :
    WellFounded specifies ∧
    sameTime false = sameTime true ∧
    specifies false true ∧
    (∀ w, actual w false) ∧ actual true true ∧ ¬ actual false true ∧
    (∀ x, actual true x →
      (∀ w, actual w x) ∨ ∃ y, specifies y x ∧ actual true y) := by
  refine ⟨specifies_wf,rfl,⟨rfl,rfl⟩,fun _ => Or.inl rfl,Or.inr rfl,?_,?_⟩
  · intro h
    cases h with
    | inl e => exact Bool.noConfusion e
    | inr e => exact Bool.noConfusion e
  · intro x _
    cases x with
    | false => exact Or.inl (fun _ => Or.inl rfl)
    | true => exact Or.inr ⟨false,⟨rfl,rfl⟩,Or.inl rfl⟩

end WaslFasl.ConcurrentSpecification

namespace WaslFasl.CompletionDeficit

def Fixed {W A : Type} (history : W → Prop) (actual : W → A → Prop)
    (x : A) : Prop := ∀ w, history w → actual w x

-- Deficit is indexed by the event whose total cause is disputed.
theorem local_deficit_descends {W A : Type}
    (history : W → Prop) (actual : W → A → Prop)
    (prior : A → A → Prop) (basis : A → Prop) (x : A)
    (rank : ∀ y, basis y → prior y x)
    (transfer : ∀ w, history w →
      (∀ y, basis y → actual w y) → actual w x)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (deficit : ¬ Fixed history actual x) :
    ∃ y, prior y x ∧ basis y ∧ ¬ Fixed history actual y := by
  cases split (∃ y, prior y x ∧ basis y ∧ ¬ Fixed history actual y) with
  | inl witness => exact witness
  | inr none =>
    exfalso
    apply deficit
    intro w hw
    apply transfer w hw
    intro y bys
    cases split (Fixed history actual y) with
    | inl fixed => exact fixed w hw
    | inr missing => exact False.elim (none ⟨y,rank y bys,bys,missing⟩)

-- The proposed global descent premise is equivalent to its conclusion
-- when the order is well-founded. It does not derive the bridge.
theorem global_descent_equivalent {A : Type}
    (occurs : A → Prop) (sufficient : Prop) (prior : A → A → Prop)
    (wf : WellFounded prior) (split : sufficient ∨ ¬ sufficient) :
    (¬ sufficient → ∀ x, occurs x → ∃ y, prior y x ∧ occurs y) ↔
      ((∃ x, occurs x) → sufficient) := by
  constructor
  · intro descent witness
    cases split with
    | inl yes => exact yes
    | inr no =>
      have impossible : ∀ x, occurs x → False := by
        intro x
        induction x using wf.induction with
        | h x ih =>
          intro hx
          obtain ⟨y,hy,oy⟩ := descent no x hx
          exact ih y hy oy
      obtain ⟨x,hx⟩ := witness
      exact False.elim (impossible x hx)
  · intro conclusion no x hx
    exact False.elim (no (conclusion ⟨x,hx⟩))

open WaslFasl.ConcurrentSpecification

theorem effect_deficit_does_not_entail_root_deficit :
    (∀ w, actual w false) ∧ actual true true ∧ ¬ actual false true ∧
      ¬ (∀ x, actual true x → ∃ y, specifies y x ∧ actual true y) := by
  refine ⟨fun _ => Or.inl rfl,Or.inr rfl,?_,?_⟩
  · intro h
    cases h with
    | inl e => exact Bool.noConfusion e
    | inr e => exact Bool.noConfusion e
  · intro descent
    obtain ⟨y,hy,_⟩ := descent false (Or.inl rfl)
    exact Bool.noConfusion hy.2

end WaslFasl.CompletionDeficit

namespace WaslFasl.AuthorAspectAndMatter

-- The author's functional assignment, expressed without added axioms.
theorem wasl3_unity_of_aspect_implies_unity_of_bearer
    {Bearer Aspect : Type} (bearerOf : Aspect → Bearer)
    (a b : Bearer) (asp1 asp2 : Aspect)
    (h_b1 : bearerOf asp1 = a) (h_b2 : bearerOf asp2 = b)
    (h_same_aspect : asp1 = asp2) : a = b := by
  exact h_b1.symm.trans ((congrArg bearerOf h_same_aspect).trans h_b2)

-- An actual carrying relation has the asserted property exactly when
-- each aspect has at most one bearer. This makes the semantic premise visible.
theorem aspect_identity_entails_carrier_identity_iff_functional
    {Aspect Bearer : Type} (carries : Aspect → Bearer → Prop) :
    (∀ x y a b, carries x a → carries y b → x = y → a = b) ↔
    (∀ x a b, carries x a → carries x b → a = b) := by
  constructor
  · intro preserves x a b ha hb
    exact preserves x x a b ha hb rfl
  · intro functional x y a b ha hb same
    exact functional y a b (same ▸ ha) hb

theorem functional_aspect_reductio
    {Aspect Bearer : Type} (carries : Aspect → Bearer → Prop)
    (functional : ∀ x a b, carries x a → carries x b → a = b)
    (split : ∀ p : Prop, p ∨ ¬ p)
    (x y : Aspect) (a b : Bearer)
    (ha : carries x a) (hb : carries y b) (same : x = y) : a = b := by
  cases split (a = b) with
  | inl yes => exact yes
  | inr no => exact False.elim (no (functional y a b (same ▸ ha) hb))

theorem same_aspect_with_distinct_bearers_when_not_functional :
    ∃ (carries : Unit → Bool → Prop) (x : Unit) (a b : Bool),
      carries x a ∧ carries x b ∧ a ≠ b := by
  exact ⟨fun _ _ => True, (), false, true, True.intro, True.intro, by decide⟩

def UniqueMatch {Matter Object : Type}
    (Matches : Matter → Object → Prop) (k : Matter) : Prop :=
  ∀ o1 o2, Matches k o1 → Matches k o2 → o1 = o2

def TwoMatches {Matter Object : Type}
    (Matches : Matter → Object → Prop) (k : Matter) : Prop :=
  ∃ o1 o2, Matches k o1 ∧ Matches k o2 ∧ o1 ≠ o2

theorem wasl4_insufficiency_of_complete_matter
    {Matter Object : Type} (Matches : Matter → Object → Prop)
    (k : Matter) (split : ∀ p : Prop, p ∨ ¬ p)
    (h_not_sufficient : ¬ UniqueMatch Matches k) :
    ∃ k1 k2 o1 o2, k1 = k2 ∧ Matches k1 o1 ∧ Matches k2 o2 ∧ o1 ≠ o2 := by
  cases split (TwoMatches Matches k) with
  | inl yes =>
    obtain ⟨o1, o2, hm1, hm2, different⟩ := yes
    exact ⟨k, k, o1, o2, rfl, hm1, hm2, different⟩
  | inr no =>
    exfalso
    apply h_not_sufficient
    intro o1 o2 hm1 hm2
    cases split (o1 = o2) with
    | inl equal => exact equal
    | inr different => exact False.elim (no ⟨o1, o2, hm1, hm2, different⟩)

theorem nonunique_iff_two_matches
    {Matter Object : Type} (Matches : Matter → Object → Prop)
    (k : Matter) (split : ∀ p : Prop, p ∨ ¬ p) :
    (¬ UniqueMatch Matches k) ↔ TwoMatches Matches k := by
  constructor
  · intro notUnique
    cases split (TwoMatches Matches k) with
    | inl yes => exact yes
    | inr no =>
      exfalso
      apply notUnique
      intro a b ha hb
      cases split (a = b) with
      | inl equal => exact equal
      | inr different => exact False.elim (no ⟨a, b, ha, hb, different⟩)
  · rintro ⟨a, b, ha, hb, different⟩ unique
    exact different (unique a b ha hb)

-- Failure of existence is different from failure of at-most-one.
theorem empty_match_is_unique_but_has_no_target :
    ∃ Matches : Unit → Unit → Prop,
      UniqueMatch Matches () ∧ ¬ (∃ o, Matches () o) := by
  refine ⟨fun _ _ => False, ?_, ?_⟩
  · intro a b ha _
    exact False.elim ha
  · rintro ⟨_, impossible⟩
    exact impossible

-- Nonuniqueness alone does not select an external object.
theorem nonunique_matches_can_all_be_mental :
    ∃ (Matches : Unit → Bool → Prop) (mental : Bool → Prop),
      (¬ UniqueMatch Matches ()) ∧ TwoMatches Matches () ∧
      (∀ o, Matches () o → mental o) := by
  refine ⟨fun _ _ => True, fun _ => True, ?_, ?_, ?_⟩
  · intro unique
    exact Bool.noConfusion (unique false true True.intro True.intro)
  · exact ⟨false, true, True.intro, True.intro, by decide⟩
  · intro _ _
    exact True.intro

end WaslFasl.AuthorAspectAndMatter

namespace WaslFasl.RankPropagation

theorem ilzam_propagation_across_all_ranks {A : Type}
    (occurs necessary : A → Prop) (completes : A → A → Prop)
    (wf : WellFounded completes)
    (step : ∀ x, occurs x →
      (∀ y, completes y x → occurs y → necessary y) → necessary x) :
    ∀ x, occurs x → necessary x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx
    exact step x hx (fun y hy oy => ih y hy oy)

theorem propagation_step_equivalent {A : Type}
    (occurs necessary : A → Prop) (completes : A → A → Prop)
    (wf : WellFounded completes) :
    (∀ x, occurs x →
      (∀ y, completes y x → occurs y → necessary y) → necessary x) ↔
    (∀ x, occurs x → necessary x) := by
  constructor
  · exact ilzam_propagation_across_all_ranks occurs necessary completes wf
  · intro conclusion x hx _
    exact conclusion x hx

theorem base_follows_from_step {A : Type}
    (occurs necessary : A → Prop) (completes : A → A → Prop)
    (step : ∀ x, occurs x →
      (∀ y, completes y x → occurs y → necessary y) → necessary x)
    (x : A) (hx : occurs x) (minimal : ∀ y, ¬ completes y x) :
    necessary x := by
  exact step x hx (fun y hy _ => False.elim (minimal y hy))

open WaslFasl.ConcurrentSpecification

theorem necessary_roots_do_not_imply_propagation :
    WellFounded specifies ∧
    (∀ x, actual true x → (∀ y, ¬ specifies y x) → ∀ w, actual w x) ∧
    ¬ (∀ x, actual true x → ∀ w, actual w x) := by
  refine ⟨specifies_wf,?_,?_⟩
  · intro x _ minimal w
    cases x with
    | false => exact Or.inl rfl
    | true => exact False.elim (minimal false ⟨rfl,rfl⟩)
  · intro allFixed
    have absent := allFixed true (Or.inr rfl) false
    cases absent with
    | inl e => exact Bool.noConfusion e
    | inr e => exact Bool.noConfusion e

end WaslFasl.RankPropagation

namespace WaslFasl.AuthorRootPremiseAudit

-- Exact equivalence of the new exclusivity premise and the old uniqueness goal.
theorem exclusivity_iff_at_most_one_bearer
    {A B : Type} (Inheres : A → B → Prop)
    (split : ∀ p : Prop, p ∨ ¬ p) :
    (∀ asp a b, Inheres asp a → a ≠ b → ¬ Inheres asp b) ↔
    (∀ asp a b, Inheres asp a → Inheres asp b → a = b) := by
  constructor
  · intro exclusive asp a b ha hb
    cases split (a = b) with
    | inl same => exact same
    | inr diff => exact False.elim (exclusive asp a b ha diff hb)
  · intro unique asp a b ha diff hb
    exact diff (unique asp a b ha hb)

-- Q15 t6: the complete incidence includes its identified subject.
-- Identity of that incidence, rather than of an arbitrary shared aspect,
-- preserves the subject. This reuses the author's verified function lemma.
theorem identical_complete_inherence_preserves_subject
    {A B : Type} (x y : A × B) (same : x = y) :
    x.2 = y.2 :=
  WaslFasl.AuthorAspectAndMatter.wasl3_unity_of_aspect_implies_unity_of_bearer
    Prod.snd x.2 y.2 x y rfl rfl same

theorem distinct_subjects_exclude_identity_of_complete_inherence
    {A B : Type} (x y : A × B) (different : x.2 ≠ y.2) :
    x ≠ y :=
  fun same => different (identical_complete_inherence_preserves_subject x y same)

-- Q7 t13 and definition 7: a possible shared application refutes
-- uniqueness throughout the admitted range, not necessarily actual uniqueness.
theorem possible_shared_application_refutes_necessary_uniqueness
    {W M O : Type} (allowed : W → Prop) (Fits : W → M → O → Prop) (k : M)
    (shareable : ∃ w, allowed w ∧
      WaslFasl.AuthorAspectAndMatter.TwoMatches (Fits w) k) :
    ¬ (∀ w, allowed w →
      WaslFasl.AuthorAspectAndMatter.UniqueMatch (Fits w) k) := by
  intro necessary
  obtain ⟨w, ok, a, b, ha, hb, different⟩ := shareable
  exact different (necessary w ok a b ha hb)

-- Conjunctive completion preserves shareability when the very same
-- two candidates satisfy the entire collection, including infinite collections.
theorem common_witnesses_preserve_shareability_of_all_constraints
    {I O : Type} (Fits : I → O → Prop)
    (a b : O) (different : a ≠ b)
    (both : ∀ i, Fits i a ∧ Fits i b) :
    ∃ x y, (∀ i, Fits i x) ∧ (∀ i, Fits i y) ∧ x ≠ y := by
  exact ⟨a, b, fun i => (both i).1, fun i => (both i).2, different⟩

-- Audit only: two separately nonunique predicates can have a unique intersection.
theorem separately_shareable_constraints_can_have_unique_intersection :
    ∃ (P Q : Option Bool → Prop),
      (∃ a b, P a ∧ P b ∧ a ≠ b) ∧
      (∃ a b, Q a ∧ Q b ∧ a ≠ b) ∧
      (P none ∧ Q none) ∧
      (∀ a b, P a → Q a → P b → Q b → a = b) := by
  refine ⟨fun x => x ≠ some true, fun x => x ≠ some false, ?_, ?_, ?_, ?_⟩
  · exact ⟨none, some false, by decide, by decide, by decide⟩
  · exact ⟨none, some true, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · have onlyNone : ∀ x : Option Bool, x ≠ some true → x ≠ some false → x = none := by
      intro x hp hq
      cases x with
      | none => rfl
      | some b =>
        cases b with
        | false => exact False.elim (hq rfl)
        | true => exact False.elim (hp rfl)
    intro a b pa qa pb qb
    exact (onlyNone a pa qa).trans (onlyNone b pb qb).symm

-- Audit only: a universal in the sense of possible shareability can have
-- exactly one actual match, as the book's definition 7 expressly allows.
theorem possible_shareability_compatible_with_actual_unique_match :
    ∃ Fits : Bool → Unit → Bool → Prop,
      WaslFasl.AuthorAspectAndMatter.TwoMatches (Fits true) () ∧
      WaslFasl.AuthorAspectAndMatter.UniqueMatch (Fits false) () ∧
      Fits false () false := by
  refine ⟨fun w _ o => w = true ∨ o = false, ?_, ?_, Or.inr rfl⟩
  · exact ⟨false, true, Or.inl rfl, Or.inl rfl, by decide⟩
  · intro a b ha hb
    have onlyFalse : ∀ o : Bool, ((false : Bool) = true ∨ o = false) → o = false := by
      intro o ho
      cases ho with
      | inl impossible => exact False.elim (Bool.noConfusion impossible)
      | inr eq => exact eq
    exact (onlyFalse a ha).trans (onlyFalse b hb).symm

end WaslFasl.AuthorRootPremiseAudit

namespace WaslFasl.CausalStepAudit

theorem ilzam_causal_sufficiency_step {A : Type}
    (occurs necessary : A → Prop) (completes : A → A → Prop)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (missing : ∀ x, occurs x → ¬ necessary x →
      ∃ y, completes y x ∧ occurs y ∧ ¬ necessary y) :
    ∀ x, occurs x →
      (∀ y, completes y x → occurs y → necessary y) → necessary x := by
  intro x hx all
  cases split (necessary x) with
  | inl yes => exact yes
  | inr no =>
    obtain ⟨y,hy,oy,ny⟩ := missing x hx no
    exact False.elim (ny (all y hy oy))

theorem missing_complement_iff_step {A : Type}
    (occurs necessary : A → Prop) (completes : A → A → Prop)
    (split : ∀ P : Prop, P ∨ ¬ P) :
    (∀ x, occurs x → ¬ necessary x →
      ∃ y, completes y x ∧ occurs y ∧ ¬ necessary y) ↔
    (∀ x, occurs x →
      (∀ y, completes y x → occurs y → necessary y) → necessary x) := by
  constructor
  · exact ilzam_causal_sufficiency_step occurs necessary completes split
  · intro step x hx nx
    cases split (∃ y, completes y x ∧ occurs y ∧ ¬ necessary y) with
    | inl found => exact found
    | inr none =>
      exfalso
      apply nx
      apply step x hx
      intro y hy oy
      cases split (necessary y) with
      | inl yes => exact yes
      | inr no => exact False.elim (none ⟨y,hy,oy,no⟩)

theorem missing_complement_iff_determinism {A : Type}
    (occurs necessary : A → Prop) (completes : A → A → Prop)
    (wf : WellFounded completes) (split : ∀ P : Prop, P ∨ ¬ P) :
    (∀ x, occurs x → ¬ necessary x →
      ∃ y, completes y x ∧ occurs y ∧ ¬ necessary y) ↔
    (∀ x, occurs x → necessary x) := by
  exact (missing_complement_iff_step occurs necessary completes split).trans
    (WaslFasl.RankPropagation.propagation_step_equivalent occurs necessary completes wf)

end WaslFasl.CausalStepAudit

namespace WaslFasl.PriorWorldInvariance

def CanFailDespiteSamePrior {W A : Type}
    (same : W → W → A → Prop) (actual : W → A → Prop)
    (w : W) (x : A) : Prop :=
  ∃ v, same w v x ∧ actual w x ∧ ¬ actual v x

theorem ilzam_causal_necessitation_from_world_indifference {W A : Type}
    (same : W → W → A → Prop) (actual : W → A → Prop)
    (invariant : ∀ w v x, same w v x → (actual w x ↔ actual v x))
    (w : W) (x : A) :
    ¬ CanFailDespiteSamePrior same actual w x := by
  rintro ⟨v,hs,ha,hn⟩
  exact hn ((invariant w v x hs).mp ha)

theorem no_failure_iff_prior_invariance {W A : Type}
    (same : W → W → A → Prop) (actual : W → A → Prop)
    (symm : ∀ w v x, same w v x → same v w x)
    (split : ∀ P : Prop, P ∨ ¬ P) :
    (∀ w x, ¬ CanFailDespiteSamePrior same actual w x) ↔
    (∀ w v x, same w v x → (actual w x ↔ actual v x)) := by
  constructor
  · intro noFail w v x hs
    constructor
    · intro ha
      cases split (actual v x) with
      | inl yes => exact yes
      | inr no => exact False.elim (noFail w x ⟨v,hs,ha,no⟩)
    · intro ha
      cases split (actual w x) with
      | inl yes => exact yes
      | inr no => exact False.elim (noFail v x ⟨w,symm w v x hs,ha,no⟩)
  · intro inv w x
    exact ilzam_causal_necessitation_from_world_indifference same actual inv w x

-- Every actual effect has a necessary condition, but the condition
-- need not be sufficient across histories.
def condition (_ : Bool) : Prop := True
def effect (w : Bool) : Prop := w = true

theorem shared_condition_and_distinct_effect :
    (∀ w, effect w → condition w) ∧
    (∀ w v : Bool, condition w ↔ condition v) ∧
    CanFailDespiteSamePrior (fun _ _ : Bool => fun _ : Unit => True)
      (fun w _ => effect w) true () := by
  exact ⟨fun _ _ => True.intro,fun _ _ => ⟨fun _ => True.intro,fun _ => True.intro⟩,
    ⟨false,True.intro,rfl,fun h => Bool.noConfusion h⟩⟩

end WaslFasl.PriorWorldInvariance

namespace WaslFasl.DescriptiveDuplicationAudit

-- Equality-free relational language. Atomic interpretations may depend on
-- the entire variable environment, including relations of arbitrary arity.
inductive Formula (I : Type) where
  | atom : I → Formula I
  | bottom : Formula I
  | both : Formula I → Formula I → Formula I
  | either : Formula I → Formula I → Formula I
  | implies : Formula I → Formula I → Formula I
  | all : Formula I → Formula I
  | some : Formula I → Formula I

def evaluate {I O : Type} (R : I → List O → Prop) :
    Formula I → List O → Prop
  | .atom i, env => R i env
  | .bottom, _ => False
  | .both f g, env => evaluate R f env ∧ evaluate R g env
  | .either f g, env => evaluate R f env ∨ evaluate R g env
  | .implies f g, env => evaluate R f env → evaluate R g env
  | .all f, env => ∀ x : O, evaluate R f (x :: env)
  | .some f, env => ∃ x : O, evaluate R f (x :: env)

def liftRelations {I O : Type} (R : I → List O → Prop)
    (i : I) (env : List (O × Bool)) : Prop :=
  R i (env.map Prod.fst)

-- Preservation of all equality-free formulas under a surjective pullback,
-- including formulas with arbitrarily nested quantifiers.
theorem duplication_preserves_formula {I O : Type}
    (R : I → List O → Prop) (f : Formula I) (env : List (O × Bool)) :
    evaluate (liftRelations R) f env ↔ evaluate R f (env.map Prod.fst) := by
  induction f generalizing env with
  | atom _ => exact Iff.rfl
  | bottom => exact Iff.rfl
  | both f g ihf ihg =>
    exact ⟨fun h => ⟨(ihf env).mp h.1, (ihg env).mp h.2⟩,
      fun h => ⟨(ihf env).mpr h.1, (ihg env).mpr h.2⟩⟩
  | either f g ihf ihg =>
    exact ⟨Or.imp (ihf env).mp (ihg env).mp,
      Or.imp (ihf env).mpr (ihg env).mpr⟩
  | implies f g ihf ihg =>
    exact ⟨fun h a => (ihg env).mp (h ((ihf env).mpr a)),
      fun h a => (ihg env).mpr (h ((ihf env).mp a))⟩
  | all f ih =>
    constructor
    · intro h a
      exact (ih ((a, false) :: env)).mp (h (a, false))
    · intro h a
      exact (ih (a :: env)).mpr (h a.1)
  | some f ih =>
    constructor
    · intro h
      obtain ⟨a, ha⟩ := h
      exact ⟨a.1, (ih (a :: env)).mp ha⟩
    · intro h
      obtain ⟨a, ha⟩ := h
      exact ⟨(a, false), (ih ((a, false) :: env)).mpr ha⟩

theorem duplication_preserves_all_global_constraints {I O J : Type}
    (R : I → List O → Prop) (constraints : J → Formula I) :
    (∀ j, evaluate (liftRelations R) (constraints j) []) ↔
    (∀ j, evaluate R (constraints j) []) := by
  constructor
  · intro h j
    exact (duplication_preserves_formula R (constraints j) []).mp (h j)
  · intro h j
    exact (duplication_preserves_formula R (constraints j) []).mpr (h j)

theorem duplicated_points_are_distinct {O : Type} (o : O) :
    (o, false) ≠ (o, true) := by
  intro same
  exact Bool.noConfusion (congrArg Prod.snd same)

theorem duplication_realizes_joint_description_twice {I O J : Type}
    (R : I → List O → Prop) (description : J → Formula I)
    (o : O) (realized : ∀ j, evaluate R (description j) [o]) :
    ∃ a b : O × Bool,
      (∀ j, evaluate (liftRelations R) (description j) [a]) ∧
      (∀ j, evaluate (liftRelations R) (description j) [b]) ∧ a ≠ b := by
  refine ⟨(o, false), (o, true), ?_, ?_, duplicated_points_are_distinct o⟩
  · intro j
    exact (duplication_preserves_formula R (description j) [(o, false)]).mpr (realized j)
  · intro j
    exact (duplication_preserves_formula R (description j) [(o, true)]).mpr (realized j)

-- No uniqueness theorem is valid in all models of a satisfied purely
-- relational theory in this language. The duplicate is constructed,
-- not hypothesized. A separate admissibility claim about metaphysical
-- worlds would require preservation of their additional constraints.
theorem descriptive_theory_does_not_force_numerical_uniqueness
    {I O J K : Type} (R : I → List O → Prop)
    (theory : K → Formula I) (description : J → Formula I)
    (o : O) (model : ∀ k, evaluate R (theory k) [])
    (realized : ∀ j, evaluate R (description j) [o]) :
    (∀ k, evaluate (liftRelations R) (theory k) []) ∧
    ¬ (∀ a b : O × Bool,
      (∀ j, evaluate (liftRelations R) (description j) [a]) →
      (∀ j, evaluate (liftRelations R) (description j) [b]) → a = b) := by
  refine ⟨(duplication_preserves_all_global_constraints R theory).mpr model, ?_⟩
  intro unique
  obtain ⟨a, b, ha, hb, diff⟩ := duplication_realizes_joint_description_twice R description o realized
  exact diff (unique a b ha hb)

-- Audit only: actual numerical equality is not pulled back as a
-- native equality relation. Even an unnamed global uniqueness constraint
-- distinguishes the two domains.
theorem native_identity_constraint_not_preserved_by_duplication :
    (∀ a b : Unit, a = b) ∧ ¬ (∀ a b : Unit × Bool, a = b) :=
  ⟨fun a b => Subsingleton.elim a b,
    fun unique => duplicated_points_are_distinct () (unique ((), false) ((), true))⟩

-- The author-supplied qualified-change lemma was already proved.
-- Distinct endpoint subjects may still share their unqualified content.
theorem shared_unqualified_kind_does_not_identify_qualified_subjects :
    ∃ a b : Unit × Bool, a.1 = b.1 ∧ a.2 ≠ b.2 :=
  ⟨((), false), ((), true), rfl, by decide⟩

end WaslFasl.DescriptiveDuplicationAudit

namespace WaslFasl.OntologicalDuplicationAudit

def Pull {O : Type} (R : O → O → Prop) (a b : O × Bool) : Prop :=
  R a.1 b.1

-- Q0.5: actual determinate endpoints, distinct at least in the represented respect.
theorem lifted_relation_preserves_endpoint_requirements {O : Type}
    (R : O → O → Prop) (actual : O → Prop)
    (endpoints : ∀ a b, R a b → actual a ∧ actual b ∧ a ≠ b)
    (a b : O × Bool) (edge : Pull R a b) :
    actual a.1 ∧ actual b.1 ∧ a ≠ b := by
  obtain ⟨ha, hb, diff⟩ := endpoints a.1 b.1 edge
  exact ⟨ha, hb, fun eq => diff (congrArg Prod.fst eq)⟩

-- Q5: strict priority and the prohibition of circularity.
theorem lifted_priority_irreflexive {O : Type} (R : O → O → Prop)
    (strict : ∀ a, ¬ R a a) : ∀ a, ¬ Pull R a a :=
  fun a => strict a.1

theorem lifted_priority_transitive {O : Type} (R : O → O → Prop)
    (trans : ∀ a b c, R a b → R b c → R a c) :
    ∀ a b c, Pull R a b → Pull R b c → Pull R a c :=
  fun a b c => trans a.1 b.1 c.1

theorem lift_accessibility {O : Type} (R : O → O → Prop)
    (o : O) (accessible : Acc R o) : ∀ bit : Bool, Acc (Pull R) (o, bit) := by
  induction accessible with
  | intro a _ ih =>
    intro bit
    apply Acc.intro
    intro y edge
    exact ih y.1 edge y.2

theorem lifted_priority_well_founded {O : Type} (R : O → O → Prop)
    (wf : WellFounded R) : WellFounded (Pull R) := by
  apply WellFounded.intro
  intro x
  exact lift_accessibility R x.1 (wf.apply x.1) x.2

-- Q15 t6: subject-specific incidence is preserved by identity, but
-- duplicating a relation does not preserve native uniqueness of its endpoint.
theorem duplication_breaks_unique_endpoint {O : Type} (R : O → O → Prop)
    (a b : O) (edge : R a b) :
    ¬ (∀ x y : O × Bool, Pull R (a, false) x →
      Pull R (a, false) y → x = y) := by
  intro unique
  exact WaslFasl.DescriptiveDuplicationAudit.duplicated_points_are_distinct b
    (unique (b, false) (b, true) edge edge)

-- W1 t2/t4 fixes the object as taken in judgment. Its actual incarnation
-- need not be identical across ranks, even with unique actual incarnations.
theorem fixed_judgment_subject_with_distinct_actual_carriers :
    ∃ (subject : Bool → Unit) (obtains : Bool → Prop)
      (actual : Bool → Bool → Prop) (incarnates : Bool → Unit → Bool → Prop),
      subject false = subject true ∧
      ¬ obtains false ∧ obtains true ∧
      (∀ t, ∃ b, actual t b ∧ incarnates t (subject t) b) ∧
      (∀ t b c, incarnates t (subject t) b → incarnates t (subject t) c → b = c) ∧
      ¬ (∃ b, actual false b ∧ actual true b) := by
  refine ⟨fun _ => (), fun t => t = true, fun t b => b = t,
    fun t _ b => b = t, rfl, by decide, rfl, ?_, ?_, ?_⟩
  · intro t
    exact ⟨t, rfl, rfl⟩
  · intro _ _ _ h k
    exact h.trans k.symm
  · rintro ⟨b, hb, hc⟩
    exact Bool.noConfusion (hb.symm.trans hc)

-- A duplicated mental-only model remains mental-only; a distinct
-- numerical identity is not a witness of nonmental existence.
theorem lifted_mental_only_model_stays_mental_only {O : Type}
    (mental : O → Prop) (allMental : ∀ x, mental x) :
    ¬ ∃ x : O × Bool, ¬ mental x.1 := by
  rintro ⟨x, nonmental⟩
  exact nonmental (allMental x.1)

end WaslFasl.OntologicalDuplicationAudit

namespace WaslFasl.RootSufficiencyAudit

theorem ilzam_prior_root_is_sufficient_for_choice {A : Type}
    (occurs : A → Prop) (sufficient ground : A → A → Prop)
    (a root : A)
    (split : sufficient root a ∨ ¬ sufficient root a)
    (missing : ¬ sufficient root a →
      ∃ y, ground y a ∧ occurs y ∧ ¬ sufficient root y)
    (allGrounds : ∀ y, ground y a → occurs y → sufficient root y) :
    sufficient root a := by
  cases split with
  | inl yes => exact yes
  | inr no =>
    obtain ⟨y,hy,oy,ny⟩ := missing no
    exact False.elim (ny (allGrounds y hy oy))

open WaslFasl.ConcurrentSpecification

def SufficientFor (r x : Bool) : Prop :=
  ∀ w, actual w r → actual w x

theorem unique_root_and_sufficient_predecessors_without_sufficient_choice :
    WellFounded specifies ∧ actual true false ∧ actual true true ∧
    (∀ y, ¬ specifies y false) ∧
    (∀ x, actual true x → (∀ y, ¬ specifies y x) → x = false) ∧
    (∀ y, specifies y true → actual true y → SufficientFor false y) ∧
    ¬ SufficientFor false true := by
  refine ⟨specifies_wf,Or.inl rfl,Or.inr rfl,?_,?_,?_,?_⟩
  · intro y hy
    exact Bool.noConfusion hy.2
  · intro x _ minimal
    cases x with
    | false => rfl
    | true => exact False.elim (minimal false ⟨rfl,rfl⟩)
  · intro y hy _ w hw
    have eq := hy.1
    subst y
    exact hw
  · intro sufficient
    have h := sufficient false (Or.inl rfl)
    cases h with
    | inl e => exact Bool.noConfusion e
    | inr e => exact Bool.noConfusion e

end WaslFasl.RootSufficiencyAudit

namespace WaslFasl.LayeredDuplicationAudit

def Layer {O : Type} (R : O → O → Prop) (a b : O × Bool) : Prop :=
  R a.1 b.1 ∧ a.2 = b.2

theorem layer_preserves_right_uniqueness {O : Type}
    (R : O → O → Prop)
    (unique : ∀ a b c, R a b → R a c → b = c)
    (a b c : O × Bool) (ab : Layer R a b) (ac : Layer R a c) :
    b = c := by
  exact Prod.ext (unique a.1 b.1 c.1 ab.1 ac.1) (ab.2.symm.trans ac.2)

theorem layer_preserves_left_uniqueness {O : Type}
    (R : O → O → Prop)
    (unique : ∀ a b c, R b a → R c a → b = c)
    (a b c : O × Bool) (ba : Layer R b a) (ca : Layer R c a) :
    b = c := by
  exact Prod.ext (unique a.1 b.1 c.1 ba.1 ca.1) (ba.2.trans ca.2.symm)

theorem layer_preserves_endpoints {O : Type}
    (R : O → O → Prop) (actual : O → Prop)
    (endpoints : ∀ a b, R a b → actual a ∧ actual b ∧ a ≠ b)
    (a b : O × Bool) (edge : Layer R a b) :
    actual a.1 ∧ actual b.1 ∧ a ≠ b :=
  WaslFasl.OntologicalDuplicationAudit.lifted_relation_preserves_endpoint_requirements
    R actual endpoints a b edge.1

theorem layer_preserves_irreflexivity {O : Type} (R : O → O → Prop)
    (strict : ∀ a, ¬ R a a) (a : O × Bool) : ¬ Layer R a a :=
  fun h => strict a.1 h.1

theorem layer_preserves_transitivity {O : Type} (R : O → O → Prop)
    (trans : ∀ a b c, R a b → R b c → R a c)
    (a b c : O × Bool) (ab : Layer R a b) (bc : Layer R b c) :
    Layer R a c :=
  ⟨trans a.1 b.1 c.1 ab.1 bc.1, ab.2.trans bc.2⟩

theorem layer_accessibility {O : Type} (R : O → O → Prop)
    (o : O) (acc : Acc R o) : ∀ bit : Bool, Acc (Layer R) (o, bit) := by
  induction acc with
  | intro a _ ih =>
    intro bit
    apply Acc.intro
    intro y edge
    exact ih y.1 edge.1 y.2

theorem layer_preserves_well_foundedness {O : Type} (R : O → O → Prop)
    (wf : WellFounded R) : WellFounded (Layer R) := by
  apply WellFounded.intro
  intro a
  exact layer_accessibility R a.1 (wf.apply a.1) a.2

theorem layer_preserves_outgoing_existence {O : Type}
    (R : O → O → Prop) (a : O × Bool) :
    (∃ b, Layer R a b) ↔ ∃ b, R a.1 b := by
  constructor
  · rintro ⟨b, edge⟩
    exact ⟨b.1, edge.1⟩
  · rintro ⟨b, edge⟩
    exact ⟨(b, a.2), edge, rfl⟩

-- Arbitrarily many separately specified endpoint-unique relations can
-- coexist with two realizations of every realized joint unary profile.
theorem joint_profile_twice_with_all_right_unique_relations
    {O I J : Type} (R : I → O → O → Prop)
    (P : J → O → Prop) (actual : O → Prop)
    (endpoints : ∀ i a b, R i a b → actual a ∧ actual b ∧ a ≠ b)
    (unique : ∀ i a b c, R i a b → R i a c → b = c)
    (o : O) (realized : actual o ∧ ∀ j, P j o) :
    (∀ i a b, Layer (R i) a b → actual a.1 ∧ actual b.1 ∧ a ≠ b) ∧
    (∀ i a b c, Layer (R i) a b → Layer (R i) a c → b = c) ∧
    ¬ (∀ a b : O × Bool, actual a.1 → actual b.1 →
      (∀ j, P j a.1) → (∀ j, P j b.1) → a = b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a b edge
    exact layer_preserves_endpoints (R i) actual (endpoints i) a b edge
  · intro i a b c ab ac
    exact layer_preserves_right_uniqueness (R i) (unique i) a b c ab ac
  · intro identifies
    exact WaslFasl.DescriptiveDuplicationAudit.duplicated_points_are_distinct o
      (identifies (o, false) (o, true) realized.1 realized.1 realized.2 realized.2)

-- The disjoint copy construction is not a preservation theorem for
-- unrestricted cross-layer global formulas, such as a unique global element.
theorem layer_does_not_preserve_unique_global_element :
    (∀ a b : Unit, a = b) ∧ ¬ (∀ a b : Unit × Bool, a = b) :=
  WaslFasl.DescriptiveDuplicationAudit.native_identity_constraint_not_preserved_by_duplication

end WaslFasl.LayeredDuplicationAudit

namespace WaslFasl.IntentionalQuaInherence

-- Q2.5, 36-43 and 17-29: the target's prior determination,
-- the relation of taking, and the completed image in one strict respect.
theorem same_acquisition_cannot_constitute_its_prior_target
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (target taking image : A) (before : prior target taking)
    (completion : prior taking image) :
    ¬ prior image target :=
  WaslFasl.CarrierAndCriterionReconstruction.criterion_excludes_every_dependent_collection
    prior irrefl trans target taking before image completion

theorem every_target_in_same_material_fiber_has_distinct_witness
    {R M C : Type} (material : R → M) (content : R → C)
    (split : ∀ p : Prop, p ∨ ¬ p)
    (a b r : R) (shared : material a = material b)
    (different : content a ≠ content b) (same : material r = material a) :
    ∃ s, material r = material s ∧ content r ≠ content s := by
  cases split (content r = content a) with
  | inl eq =>
    exact ⟨b, same.trans shared, fun rb => different (eq.symm.trans rb)⟩
  | inr ne =>
    exact ⟨a, same, ne⟩

theorem no_pointwise_identification_by_that_material_fiber
    {R M C : Type} (material : R → M) (content : R → C)
    (split : ∀ p : Prop, p ∨ ¬ p)
    (a b r : R) (shared : material a = material b)
    (different : content a ≠ content b) (same : material r = material a) :
    ¬ (∀ s, material r = material s → content r = content s) := by
  intro identifies
  obtain ⟨s, hs, distinct⟩ :=
    every_target_in_same_material_fiber_has_distinct_witness
      material content split a b r shared different same
  exact distinct (identifies s hs)

-- If one retains merely the fact of occurrence, all actual occurrences
-- share that profile. Distinct contents then invalidate pointwise
-- determination by occurrence alone throughout the actual domain.
theorem bare_occurrence_cannot_identify_any_actual_content
    {R C : Type} (occurs : R → Prop) (content : R → C)
    (a b : R) (ha : occurs a) (hb : occurs b)
    (different : content a ≠ content b) (r : R) (_hr : occurs r) :
    ¬ (∀ s, occurs s → content r = content s) := by
  intro identifies
  exact different ((identifies a ha).symm.trans (identifies b hb))

end WaslFasl.IntentionalQuaInherence

namespace WaslFasl.BilateralMaterialDescent

-- m7: the actual complete basis is sufficient in every resource
-- preserving its material. m9: completed causal basis for a
-- non-fixed actual contingent constituent. m11: strict rank.
theorem bilateral_material_invariance {A M W : Type}
    (holds : W → A → Prop) (material : W → M → Prop)
    (support : M → A → Prop) (fixed : A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (fixedAgrees : ∀ x, fixed x → ∀ w v, holds w x ↔ holds v x)
    (materialExt : ∀ m w v,
      (∀ y, support m y → (holds w y ↔ holds v y)) →
      (material w m ↔ material v m))
    (complete : ∀ w x, holds w x → ¬ fixed x →
      ∃ basis : M → Prop,
        (∀ m, basis m → material w m) ∧
        (∀ m, basis m → ∀ y, support m y → fixed y ∨ rank y x) ∧
        (∀ v, (∀ m, basis m → material v m) → holds v x)) :
    ∀ x w v, holds w x ↔ holds v x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro w v
    cases split (fixed x) with
    | inl fx => exact fixedAgrees x fx w v
    | inr nx =>
      have transfer : ∀ u t, holds u x → holds t x := by
        intro u t hx
        obtain ⟨basis, actual, lower, sufficient⟩ := complete u x hx nx
        apply sufficient t
        intro m hm
        apply (materialExt m u t ?_).mp (actual m hm)
        intro y hy
        cases lower m hm y hy with
        | inl fy => exact fixedAgrees y fy u t
        | inr ry => exact ih y ry u t
      exact ⟨transfer w v, transfer v w⟩

-- A negative material needs no extra positive event corresponding
-- to its absence. Preservation of its underlying state suffices.
def signedMaterial {A W : Type} (holds : W → A → Prop)
    (w : W) (m : A × Bool) : Prop :=
  if m.2 then holds w m.1 else ¬ holds w m.1

theorem signed_material_extensional {A W : Type}
    (holds : W → A → Prop) (m : A × Bool) (w v : W)
    (agree : ∀ y, y = m.1 → (holds w y ↔ holds v y)) :
    signedMaterial holds w m ↔ signedMaterial holds v m := by
  obtain ⟨x,b⟩ := m
  have h := agree x rfl
  cases b with
  | false =>
    change (¬ holds w x) ↔ (¬ holds v x)
    exact ⟨fun nw hv => nw (h.mpr hv), fun nv hw => nv (h.mp hw)⟩
  | true => exact h

theorem bilateral_signed_invariance {A W : Type}
    (holds : W → A → Prop) (fixed : A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (fixedAgrees : ∀ x, fixed x → ∀ w v, holds w x ↔ holds v x)
    (complete : ∀ w x, holds w x → ¬ fixed x →
      ∃ basis : (A × Bool) → Prop,
        (∀ m, basis m → signedMaterial holds w m) ∧
        (∀ m, basis m → fixed m.1 ∨ rank m.1 x) ∧
        (∀ v, (∀ m, basis m → signedMaterial holds v m) → holds v x)) :
    ∀ x w v, holds w x ↔ holds v x := by
  apply bilateral_material_invariance holds (signedMaterial holds)
    (fun m y => y = m.1) fixed rank wf split fixedAgrees
    (signed_material_extensional holds)
  intro w x hx nx
  obtain ⟨basis,actual,lower,sufficient⟩ := complete w x hx nx
  refine ⟨basis,actual,?_,sufficient⟩
  intro m hm y hy
  rw [hy]
  exact lower m hm

-- Extract the exact minimal obstruction from any two different
-- occurrences: a material not preserved by fixed/lower support.
theorem difference_requires_unsupported_material {A M W : Type}
    (holds : W → A → Prop) (material : W → M → Prop)
    (support : M → A → Prop) (fixed : A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (fixedAgrees : ∀ x, fixed x → ∀ w v, holds w x ↔ holds v x)
    (materialExt : ∀ m w v,
      (∀ y, support m y → (holds w y ↔ holds v y)) →
      (material w m ↔ material v m))
    (complete : ∀ w x, holds w x → ¬ fixed x →
      ∃ basis : M → Prop,
        (∀ m, basis m → material w m) ∧
        (∀ v, (∀ m, basis m → material v m) → holds v x))
    (x : A) (w v : W) (hx : holds w x) (nx : ¬ holds v x) :
    ∃ z u t m, holds u z ∧ ¬ holds t z ∧ material u m ∧
      ¬ material t m ∧
      (∃ y, support m y ∧ ¬ fixed y ∧ ¬ rank y z) := by
  cases split (∃ z u t m, holds u z ∧ ¬ holds t z ∧ material u m ∧
      ¬ material t m ∧
      (∃ y, support m y ∧ ¬ fixed y ∧ ¬ rank y z)) with
  | inl found => exact found
  | inr none =>
    have all : ∀ z u t, holds u z ↔ holds t z := by
      intro z
      induction z using wf.induction with
      | h z ih =>
        intro u t
        cases split (fixed z) with
        | inl fz => exact fixedAgrees z fz u t
        | inr nz =>
          have transfer : ∀ a b, holds a z → holds b z := by
            intro a b az
            cases split (holds b z) with
            | inl bz => exact bz
            | inr nb =>
              obtain ⟨basis,actual,sufficient⟩ := complete a z az nz
              apply sufficient b
              intro m hm
              cases split (material b m) with
              | inl mb => exact mb
              | inr nm =>
                apply False.elim
                apply nm
                apply (materialExt m a b ?_).mp (actual m hm)
                intro y hy
                cases split (fixed y) with
                | inl fy => exact fixedAgrees y fy a b
                | inr ny =>
                  cases split (rank y z) with
                  | inl ry => exact ih y ry a b
                  | inr nr =>
                    exact False.elim (none ⟨z,a,b,m,az,nb,actual m hm,nm,y,hy,ny,nr⟩)
          exact ⟨transfer u t,transfer t u⟩
    exact False.elim (nx ((all x w v).mp hx))

end WaslFasl.BilateralMaterialDescent

namespace WaslFasl.IntentionalStandingTransport
open WaslFasl.PropositionTwentyThreeRepair

def swapContent {C : Type} [DecidableEq C] (a b x : C) : C :=
  if x = a then b else if x = b then a else x

theorem swap_content_first {C : Type} [DecidableEq C] (a b : C) :
    swapContent a b a = b := if_pos rfl

theorem swap_content_second {C : Type} [DecidableEq C] (a b : C) :
    swapContent a b b = a := by
  by_cases same : b = a
  · unfold swapContent
    rw [if_pos same, same]
  · unfold swapContent
    rw [if_neg same, if_pos rfl]

theorem swap_content_twice {C : Type} [DecidableEq C] (a b x : C) :
    swapContent a b (swapContent a b x) = x := by
  by_cases first : x = a
  · subst x
    rw [swap_content_first, swap_content_second]
  · by_cases second : x = b
    · subst x
      rw [swap_content_second, swap_content_first]
    · have fixed : swapContent a b x = x := by
        unfold swapContent
        rw [if_neg first, if_neg second]
      rw [fixed, fixed]

def fixStanding {S C : Type} (swap : C → C) : Sum S C → Sum S C
  | .inl s => .inl s
  | .inr c => .inr (swap c)

theorem fix_standing_twice {S C : Type} (swap : C → C)
    (involution : ∀ c, swap (swap c) = c) (x : Sum S C) :
    fixStanding swap (fixStanding swap x) = x := by
  cases x with
  | inl s => rfl
  | inr c =>
    change Sum.inr (swap (swap c)) = Sum.inr c
    rw [involution c]

theorem transport_changes_target_while_fixing_all_standing
    {S C : Type} [DecidableEq C]
    (base : GroundingProfile (Sum S C)) (theory : GroundingFormula → Prop)
    (admitted : base.models theory)
    (s : S) (c d : C) (different : c ≠ d)
    (points : base.grounds (.inr c) (.inl s))
    (unique : ∀ e, base.grounds (.inr e) (.inl s) → e = c) :
    ∃ alt : GroundingProfile (Sum S C),
      alt.models theory ∧
      (∀ t : S, alt.present (.inl t) ↔ base.present (.inl t)) ∧
      (∀ t u : S, alt.grounds (.inl t) (.inl u) ↔ base.grounds (.inl t) (.inl u)) ∧
      alt.grounds (.inr d) (.inl s) ∧
      (∀ e, alt.grounds (.inr e) (.inl s) → e = d) ∧
      ¬ alt.grounds (.inr c) (.inl s) := by
  let swap := swapContent c d
  let lifted : Sum S C → Sum S C := fixStanding swap
  let alt := base.transport lifted
  have involution : ∀ x : Sum S C, lifted (lifted x) = x :=
    fix_standing_twice swap (swap_content_twice c d)
  have model : alt.models theory :=
    GroundingProfile.transport_models admitted involution
  have changed : alt.grounds (.inr d) (.inl s) := by
    change base.grounds (.inr (swapContent c d d)) (.inl s)
    rw [swap_content_second]
    exact points
  have onlyD : ∀ e, alt.grounds (.inr e) (.inl s) → e = d := by
    intro e edge
    change base.grounds (.inr (swapContent c d e)) (.inl s) at edge
    have eq := unique (swapContent c d e) edge
    exact (swap_content_twice c d e).symm.trans
      ((congrArg (swapContent c d) eq).trans (swap_content_first c d))
  exact ⟨alt, model, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
    changed, onlyD, fun old => different (onlyD c old)⟩

end WaslFasl.IntentionalStandingTransport

namespace WaslFasl.CausalFactBoundary

-- The order is that of grounds in the resource where the fact holds.
-- A fact may itself express the causal relation or a negative condition.
theorem difference_reaches_uncovered_fact {A W : Type}
    (holds : W → A → Prop) (fixed originated : A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (split : ∀ P : Prop, P ∨ ¬ P) (u v : W)
    (fixedAgrees : ∀ x, fixed x → holds u x → holds v x)
    (complete : ∀ x, originated x → holds u x →
      ∃ basis : A → Prop,
        (∀ y, basis y → rank y x ∧ holds u y) ∧
        ((∀ y, basis y → holds v y) → holds v x)) :
    ∀ x, holds u x → ¬ holds v x →
      ∃ z, holds u z ∧ ¬ holds v z ∧ ¬ fixed z ∧ ¬ originated z := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro hx nx
    have nf : ¬ fixed x := fun fx => nx (fixedAgrees x fx hx)
    cases split (originated x) with
    | inr no => exact ⟨x,hx,nx,nf,no⟩
    | inl yes =>
      obtain ⟨basis,lower,suff⟩ := complete x yes hx
      cases split (∃ y, basis y ∧ ¬ holds v y) with
      | inl missing =>
        obtain ⟨y,hy,ny⟩ := missing
        exact ih y (lower y hy).1 (lower y hy).2 ny
      | inr none =>
        apply False.elim
        apply nx
        apply suff
        intro y hy
        cases split (holds v y) with
        | inl actual => exact actual
        | inr absent => exact False.elim (none ⟨y,hy,absent⟩)

theorem closure_from_coverage_of_unoriginated_facts {A W : Type}
    (holds : W → A → Prop) (fixed originated : A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (split : ∀ P : Prop, P ∨ ¬ P) (u v : W)
    (fixedAgrees : ∀ x, fixed x → holds u x → holds v x)
    (complete : ∀ x, originated x → holds u x →
      ∃ basis : A → Prop,
        (∀ y, basis y → rank y x ∧ holds u y) ∧
        ((∀ y, basis y → holds v y) → holds v x))
    (coverage : ∀ z, holds u z → ¬ originated z → fixed z) :
    ∀ x, holds u x → holds v x := by
  intro x hx
  cases split (holds v x) with
  | inl actual => exact actual
  | inr absent =>
    obtain ⟨z,hz,_,nf,no⟩ :=
      difference_reaches_uncovered_fact holds fixed originated rank wf
        split u v fixedAgrees complete x hx absent
    exact False.elim (nf (coverage z hz no))

inductive Fact where
  | past
  | relation
  | choice

def holdsFact (w : Bool) (x : Fact) : Prop :=
  match x with
  | .past => True
  | .relation => w = true
  | .choice => w = true

def rankFact (x y : Fact) : Prop :=
  x = .relation ∧ y = .choice

theorem rankFact_wf : WellFounded rankFact := by
  have root : Acc rankFact Fact.relation := by
    constructor
    intro y hy
    exact False.elim (Fact.noConfusion hy.2)
  constructor
  intro x
  cases x with
  | past =>
    constructor
    intro y hy
    exact False.elim (Fact.noConfusion hy.2)
  | relation => exact root
  | choice =>
    constructor
    intro y hy
    have e := hy.1
    subst y
    exact root

-- The created choice has a complete strictly earlier ground in rank.
-- A common past is present; the differing relation is not stipulated
-- to be created. This tests the domain of m9, not all metaphysics.
theorem created_fact_completion_does_not_cover_unoriginated_relation :
    WellFounded rankFact ∧
    (∀ w, holdsFact w Fact.past) ∧
    (∀ w x, x = Fact.choice → holdsFact w x →
      ∃ basis : Fact → Prop,
        (∀ y, basis y → rankFact y x ∧ holdsFact w y) ∧
        (∀ v, (∀ y, basis y → holdsFact v y) → holdsFact v x)) ∧
    holdsFact true Fact.choice ∧ ¬ holdsFact false Fact.choice := by
  refine ⟨rankFact_wf,fun _ => True.intro,?_,rfl,?_⟩
  · intro w x e hx
    subst x
    refine ⟨fun y => y = Fact.relation,?_,?_⟩
    · intro y hy
      subst y
      exact ⟨⟨rfl,rfl⟩,hx⟩
    · intro v all
      exact all Fact.relation rfl
  · intro h
    exact Bool.noConfusion h

end WaslFasl.CausalFactBoundary

namespace WaslFasl.PriorIntentionalBasisAudit

-- Applies to any earlier reference, not merely the present act's image.
-- The reference is either the alleged basis itself or a constituent
-- on which that basis strictly depends.
theorem prior_referential_basis_cannot_constitute_its_target
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (target basis : A)
    (contains : ∃ ref, prior target ref ∧ (ref = basis ∨ prior ref basis)) :
    ¬ prior basis target := by
  intro back
  obtain ⟨ref, first, included⟩ := contains
  cases included with
  | inl same =>
    exact irrefl target (trans target basis target (same ▸ first) back)
  | inr before =>
    exact irrefl target (trans target basis target
      (trans target ref basis first before) back)

theorem no_strictly_grounding_basis_contains_its_own_target_reference
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (target basis : A) (ground : prior basis target) :
    ¬ (∃ ref, prior target ref ∧ (ref = basis ∨ prior ref basis)) :=
  fun contains =>
    prior_referential_basis_cannot_constitute_its_target prior irrefl trans
      target basis contains ground

theorem identity_with_a_basis_is_not_strict_self_grounding
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (target basis : A) (same : basis = target) : ¬ prior basis target :=
  fun ground => irrefl target (same ▸ ground)

-- Audit only: a completed mental image of a distinct referent can itself
-- be the target of a later act. All mental nodes have nonmental predecessors.
-- The identity of the earlier image with that target is not a priority edge.
theorem earlier_completed_image_can_be_later_target :
    ∃ (mental : Nat → Prop) (target taking image : Bool → Nat),
      WellFounded (fun a b : Nat => a < b) ∧
      (∀ n, mental n → ∃ g, ¬ mental g ∧ g < n) ∧
      (∀ b, mental (taking b) ∧ mental (image b) ∧
        target b < taking b ∧ taking b < image b) ∧
      mental (target true) ∧ target true = image false ∧
      target false ≠ target true ∧ ¬ (image false < target true) := by
  refine ⟨fun n => 0 < n, fun b => if b then 2 else 0,
    fun b => if b then 3 else 1, fun b => if b then 4 else 2,
    Nat.lt_wfRel.wf, ?_, ?_, by decide, rfl, by decide, by decide⟩
  · intro n positive
    exact ⟨0, by decide, positive⟩
  · intro b
    cases b <;> decide

end WaslFasl.PriorIntentionalBasisAudit

namespace WaslFasl.TemporalChangeDescent

def signed {A W : Type} (truth : W → A → Prop)
    (w : W) (m : A × Bool) : Prop :=
  if m.2 then truth w m.1 else ¬ truth w m.1

theorem signed_congr {A W : Type} (truth : W → A → Prop)
    (u v : W) (m : A × Bool)
    (agree : truth u m.1 ↔ truth v m.1) :
    signed truth u m ↔ signed truth v m := by
  obtain ⟨x,b⟩ := m
  cases b with
  | false =>
    change (¬ truth u x) ↔ (¬ truth v x)
    exact ⟨fun nu hv => nu (agree.mpr hv), fun nv hu => nv (agree.mp hu)⟩
  | true => exact agree

theorem difference_after_agreement_is_change {A W : Type}
    (past now : W → A → Prop) (u v : W) (x : A)
    (split : past u x ∨ ¬ past u x)
    (same : past u x ↔ past v x)
    (hu : now u x) (hv : ¬ now v x) :
    (¬ past u x ∧ now u x) ∨ (past v x ∧ ¬ now v x) := by
  cases split with
  | inl old => exact Or.inr ⟨same.mp old,hv⟩
  | inr absent => exact Or.inl ⟨absent,hu⟩

def LowerBasis {A W : Type} (now : W → A → Prop)
    (rank : A → A → Prop) (u : W) (x : A) (pol : Bool) : Prop :=
  ∃ basis : (A × Bool) → Prop,
    (∀ m, basis m → rank m.1 x ∧ signed now u m) ∧
    (∀ v, (∀ m, basis m → signed now v m) → signed now v (x,pol))

theorem invariance_from_causes_of_changes {A W : Type}
    (past now : W → A → Prop) (temporal : A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (samePast : ∀ x u v, past u x ↔ past v x)
    (timeless : ∀ x, ¬ temporal x → ∀ u v, now u x ↔ now v x)
    (rise : ∀ u x, temporal x → ¬ past u x → now u x →
      LowerBasis now rank u x true)
    (fall : ∀ u x, temporal x → past u x → ¬ now u x →
      LowerBasis now rank u x false) :
    ∀ x u v, now u x ↔ now v x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro u v
    cases split (temporal x) with
    | inr nt => exact timeless x nt u v
    | inl tx =>
      have preserve : ∀ a b pol, LowerBasis now rank a x pol →
          signed now b (x,pol) := by
        intro a b pol h
        obtain ⟨basis,lower,suff⟩ := h
        apply suff b
        intro m hm
        exact (signed_congr now a b m (ih m.1 (lower m hm).1 a b)).mp
          (lower m hm).2
      have one : ∀ a b, now a x → now b x := by
        intro a b ha
        cases split (now b x) with
        | inl hb => exact hb
        | inr nb =>
          cases difference_after_agreement_is_change past now a b x
              (split (past a x)) (samePast x a b) ha nb with
          | inl changeUp =>
            have p := preserve a b true (rise a x tx changeUp.1 changeUp.2)
            exact p
          | inr changeDown =>
            have p := preserve b a false (fall b x tx changeDown.1 changeDown.2)
            exact False.elim (p ha)
      exact ⟨one u v,one v u⟩

theorem difference_forces_timeless_variation_or_uncovered_change {A W : Type}
    (past now : W → A → Prop) (temporal : A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (samePast : ∀ x u v, past u x ↔ past v x)
    (x : A) (u v : W) (hu : now u x) (hv : ¬ now v x) :
    (∃ z a b, ¬ temporal z ∧ now a z ∧ ¬ now b z) ∨
    (∃ z a pol, temporal z ∧ ¬ signed past a (z,pol) ∧
       signed now a (z,pol) ∧ ¬ LowerBasis now rank a z pol) := by
  cases split (∃ z a b, ¬ temporal z ∧ now a z ∧ ¬ now b z) with
  | inl h => exact Or.inl h
  | inr noTimeless =>
    cases split (∃ z a pol, temporal z ∧ ¬ signed past a (z,pol) ∧
        signed now a (z,pol) ∧ ¬ LowerBasis now rank a z pol) with
    | inl h => exact Or.inr h
    | inr noChange =>
      have timeless : ∀ z, ¬ temporal z → ∀ a b, now a z ↔ now b z := by
        intro z nt a b
        have one : ∀ c d, now c z → now d z := by
          intro c d hc
          cases split (now d z) with
          | inl hd => exact hd
          | inr nd => exact False.elim (noTimeless ⟨z,c,d,nt,hc,nd⟩)
        exact ⟨one a b,one b a⟩
      have rise : ∀ a z, temporal z → ¬ past a z → now a z →
          LowerBasis now rank a z true := by
        intro a z tz old h
        cases split (LowerBasis now rank a z true) with
        | inl basis => exact basis
        | inr missing => exact False.elim (noChange ⟨z,a,true,tz,old,h,missing⟩)
      have fall : ∀ a z, temporal z → past a z → ¬ now a z →
          LowerBasis now rank a z false := by
        intro a z tz old h
        cases split (LowerBasis now rank a z false) with
        | inl basis => exact basis
        | inr missing =>
          have oldFalse : ¬ signed past a (z,false) := fun p => p old
          exact False.elim (noChange ⟨z,a,false,tz,oldFalse,h,missing⟩)
      exact False.elim (hv ((invariance_from_causes_of_changes past now temporal
        rank wf split samePast timeless rise fall x u v).mp hu))

def oldState (_ : Bool) (x : Bool) : Prop := x = false
def newState (w : Bool) (_ : Bool) : Prop := w = true
def lowerState (x y : Bool) : Prop := x = false ∧ y = true

theorem lowerState_wf : WellFounded lowerState := by
  have root : Acc lowerState false := by
    constructor
    intro y hy
    exact False.elim (Bool.noConfusion hy.2)
  constructor
  intro x
  cases x with
  | false => exact root
  | true =>
    constructor
    intro y hy
    have e := hy.1
    subst y
    exact root

theorem positive_onset_completion_does_not_cover_cessation :
    WellFounded lowerState ∧
    (∀ x u v, oldState u x ↔ oldState v x) ∧
    (∀ w x, ¬ oldState w x → newState w x →
      LowerBasis newState lowerState w x true) ∧
    newState true true ∧ ¬ newState false true ∧
    oldState false false ∧ ¬ newState false false := by
  refine ⟨lowerState_wf,fun _ _ _ => ⟨fun h => h,fun h => h⟩,?_,rfl,
    fun h => Bool.noConfusion h,rfl,fun h => Bool.noConfusion h⟩
  intro w x old h
  cases x with
  | false => exact False.elim (old rfl)
  | true =>
    refine ⟨fun m => m = (false,true),?_,?_⟩
    · intro m hm
      subst m
      exact ⟨⟨rfl,rfl⟩,h⟩
    · intro v all
      exact all (false,true) rfl

end WaslFasl.TemporalChangeDescent

namespace WaslFasl.IntentionalPastExtension

def AddTop {A : Type} (prior : A → A → Prop) : Option A → Option A → Prop
  | some a, some b => prior a b
  | some _, none => True
  | none, _ => False

theorem past_accessibility {A : Type} (prior : A → A → Prop)
    (a : A) (acc : Acc prior a) : Acc (AddTop prior) (some a) := by
  induction acc with
  | intro x _ ih =>
    apply Acc.intro
    intro y edge
    cases y with
    | none => exact False.elim edge
    | some y => exact ih y edge

theorem extension_preserves_well_foundedness {A : Type}
    (prior : A → A → Prop) (wf : WellFounded prior) :
    WellFounded (AddTop prior) := by
  apply WellFounded.intro
  intro x
  cases x with
  | some a => exact past_accessibility prior a (wf.apply a)
  | none =>
    apply Acc.intro
    intro y edge
    cases y with
    | none => exact False.elim edge
    | some a => exact past_accessibility prior a (wf.apply a)

theorem extension_preserves_irreflexivity {A : Type}
    (prior : A → A → Prop) (irrefl : ∀ a, ¬ prior a a) :
    ∀ a, ¬ AddTop prior a a := by
  intro a h
  cases a with
  | none => exact h
  | some a => exact irrefl a h

theorem extension_preserves_transitivity {A : Type}
    (prior : A → A → Prop) (trans : ∀ a b c, prior a b → prior b c → prior a c) :
    ∀ a b c, AddTop prior a b → AddTop prior b c → AddTop prior a c := by
  intro a b c ab bc
  cases a with
  | none => exact False.elim ab
  | some a =>
    cases b with
    | none => exact False.elim bc
    | some b =>
      cases c with
      | none => exact True.intro
      | some c => exact trans a b c ab bc

-- Edges point from the intended target to the act.
def Select {A : Type} (oldRef : A → A → Prop) (chosen : A) :
    Option A → Option A → Prop
  | some t, some a => oldRef t a
  | some t, none => t = chosen
  | none, _ => False

theorem selection_preserves_priority {A : Type} (prior oldRef : A → A → Prop)
    (oldPrior : ∀ t a, oldRef t a → prior t a) (chosen : A) :
    ∀ t a, Select oldRef chosen t a → AddTop prior t a := by
  intro t a edge
  cases t with
  | none => exact False.elim edge
  | some t =>
    cases a with
    | none => exact True.intro
    | some a => exact oldPrior t a edge

theorem selection_preserves_target_uniqueness {A : Type}
    (oldRef : A → A → Prop) (chosen : A)
    (unique : ∀ t u a, oldRef t a → oldRef u a → t = u) :
    ∀ t u a, Select oldRef chosen t a → Select oldRef chosen u a → t = u := by
  intro t u a ht hu
  cases t with
  | none => exact False.elim ht
  | some t =>
    cases u with
    | none => exact False.elim hu
    | some u =>
      cases a with
      | none =>
        change t = chosen at ht
        change u = chosen at hu
        exact congrArg some (ht.trans hu.symm)
      | some a => exact congrArg some (unique t u a ht hu)

-- No permutation or replacement of a past individual is needed. The
-- same prior domain and all its old reference edges admit two different
-- choices for the new act, subject to the explicitly preserved constraints.
theorem same_past_admits_distinct_new_target_selections
    {A : Type} (prior oldRef : A → A → Prop)
    (wf : WellFounded prior)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (oldPrior : ∀ t a, oldRef t a → prior t a)
    (unique : ∀ t u a, oldRef t a → oldRef u a → t = u)
    (first second : A) (different : first ≠ second) :
    WellFounded (AddTop prior) ∧
    (∀ a, ¬ AddTop prior a a) ∧
    (∀ a b c, AddTop prior a b → AddTop prior b c → AddTop prior a c) ∧
    ∃ r1 r2 : Option A → Option A → Prop,
      (∀ t a : A, r1 (some t) (some a) ↔ oldRef t a) ∧
      (∀ t a : A, r2 (some t) (some a) ↔ oldRef t a) ∧
      (∀ t a, r1 t a → AddTop prior t a) ∧
      (∀ t a, r2 t a → AddTop prior t a) ∧
      (∀ t u a, r1 t a → r1 u a → t = u) ∧
      (∀ t u a, r2 t a → r2 u a → t = u) ∧
      r1 (some first) none ∧ r2 (some second) none ∧
      ¬ r2 (some first) none := by
  refine ⟨extension_preserves_well_foundedness prior wf,
    extension_preserves_irreflexivity prior irrefl,
    extension_preserves_transitivity prior trans, ?_⟩
  exact ⟨Select oldRef first, Select oldRef second, fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl, selection_preserves_priority prior oldRef oldPrior first,
    selection_preserves_priority prior oldRef oldPrior second,
    selection_preserves_target_uniqueness oldRef first unique,
    selection_preserves_target_uniqueness oldRef second unique,
    rfl, rfl, different⟩

end WaslFasl.IntentionalPastExtension

namespace WaslFasl.CausalSaturationClosure

-- m6 taken in its maximal literal sense: every collection containing
-- every real dependency is sufficient, even if the collection is empty.
theorem complete_collection_from_saturation {A W : Type}
    (actual : W → A → Prop) (needs : W → A → A → Prop)
    (sufficient : W → (A → Prop) → A → Prop)
    (m6 : ∀ w x, actual w x → ∀ j : A → Prop,
      (∀ y, needs w y x → j y) → sufficient w j x)
    (w : W) (x : A) (hx : actual w x) :
    sufficient w (fun y => needs w y x) x := by
  exact m6 w x hx _ (fun _ hy => hy)

-- No premise about the sufficiency of a root, occurrence of a
-- determinant, origin of a fact, or invariance of the past is used.
theorem saturation_and_wellfoundedness_entail_invariance {A W : Type}
    (actual : W → A → Prop) (needs : W → A → A → Prop)
    (sufficient : W → (A → Prop) → A → Prop)
    (rank : A → A → Prop) (wf : WellFounded rank)
    (m6 : ∀ w x, actual w x → ∀ j : A → Prop,
      (∀ y, needs w y x → j y) → sufficient w j x)
    (m7 : ∀ w v x (j : A → Prop), sufficient w j x →
      (∀ y, j y → actual v y) → actual v x)
    (realNeeds : ∀ w x y, actual w x → needs w y x →
      actual w y ∧ rank y x) :
    ∀ x w v, actual w x → actual v x := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro w v hx
    apply m7 w v x (fun y => needs w y x)
      (complete_collection_from_saturation actual needs sufficient m6 w x hx)
    intro y hy
    exact ih y (realNeeds w x y hx hy).2 w v (realNeeds w x y hx hy).1

theorem no_dependencies_implies_invariant_actuality {A W : Type}
    (actual : W → A → Prop) (needs : W → A → A → Prop)
    (sufficient : W → (A → Prop) → A → Prop)
    (m6 : ∀ w x, actual w x → ∀ j : A → Prop,
      (∀ y, needs w y x → j y) → sufficient w j x)
    (m7 : ∀ w v x (j : A → Prop), sufficient w j x →
      (∀ y, j y → actual v y) → actual v x)
    (w : W) (x : A) (hx : actual w x) (root : ∀ y, ¬ needs w y x) :
    ∀ v, actual v x := by
  intro v
  exact m7 w v x (fun _ => False)
    (m6 w x hx _ (fun y hy => root y hy)) (fun _ h => False.elim h)

theorem saturation_iff_all_dependencies_sufficient {A W : Type}
    (actual : W → A → Prop) (needs : W → A → A → Prop)
    (sufficient : W → (A → Prop) → A → Prop)
    (monotone : ∀ w x (j k : A → Prop), sufficient w j x →
      (∀ y, j y → k y) → sufficient w k x) :
    (∀ w x, actual w x → ∀ j : A → Prop,
      (∀ y, needs w y x → j y) → sufficient w j x) ↔
    (∀ w x, actual w x → sufficient w (fun y => needs w y x) x) := by
  constructor
  · intro sat w x hx
    exact complete_collection_from_saturation actual needs sufficient sat w x hx
  · intro all w x hx j covered
    exact monotone w x _ j (all w x hx) covered

-- This finite test preserves every necessary nonempty dependency,
-- but does not validate the maximal reading of m6.
def present (w x : Bool) : Prop := x = false ∨ w = true
def dependency (y x : Bool) : Prop := y = false ∧ x = true
def sufficientSet (j : Bool → Prop) (x : Bool) : Prop :=
  ∀ w : Bool, (∀ y, j y → present w y) → present w x

theorem dependency_wf : WellFounded dependency := by
  have root : Acc dependency false := by
    constructor
    intro y hy
    exact False.elim (Bool.noConfusion hy.2)
  constructor
  intro x
  cases x with
  | false => exact root
  | true =>
    constructor
    intro y hy
    have e := hy.1
    subst y
    exact root

theorem all_necessary_dependencies_can_be_present_without_sufficiency :
    WellFounded dependency ∧
    (∀ w x y, present w x → dependency y x → present w y) ∧
    (∃ y, dependency y true) ∧ present true true ∧
    (∀ y, dependency y true → present false y) ∧
    ¬ sufficientSet (fun y => dependency y true) true := by
  refine ⟨dependency_wf,?_,⟨false,rfl,rfl⟩,Or.inr rfl,?_,?_⟩
  · intro _ _ _ _ hy
    exact Or.inl hy.1
  · intro _ hy
    exact Or.inl hy.1
  · intro s
    have h := s false (fun _ hy => Or.inl hy.1)
    cases h with
    | inl e => exact Bool.noConfusion e
    | inr e => exact Bool.noConfusion e

-- The maximal reading of m6 does not itself establish a
-- well-founded order: every member of an infinite chain can have
-- its own fully sufficient collection.
def chainActual (w : Bool) (_ : Nat) : Prop := w = true
def chainNeeds (y x : Nat) : Prop := y = x + 1

theorem chain_complete_without_wellfoundedness :
    (∀ w x y, chainActual w x → chainNeeds y x → chainActual w y) ∧
    (∀ x (j : Nat → Prop), (∀ y, chainNeeds y x → j y) →
      ∀ v, (∀ y, j y → chainActual v y) → chainActual v x) ∧
    (∀ x, ¬ chainNeeds x x) ∧
    ¬ WellFounded chainNeeds ∧
    chainActual true 0 ∧ ¬ chainActual false 0 := by
  refine ⟨?_,?_,?_,?_,rfl,fun h => Bool.noConfusion h⟩
  · intro _ _ _ h _
    exact h
  · intro x j covered v all
    exact all (x + 1) (covered (x + 1) rfl)
  · intro x eq
    exact (Nat.ne_of_lt (Nat.lt_succ_self x)) eq
  · intro wf
    have no : ∀ x : Nat, False := by
      intro x
      induction x using wf.induction with
      | h x ih => exact ih (x + 1) rfl
    exact no 0

end WaslFasl.CausalSaturationClosure

namespace WaslFasl.CompletedRegressIndependence

def occurs (w t : Bool) (_ : Nat) : Prop :=
  w = true ∧ t = true

def precedes (y x : Nat) : Prop := x < y

def sufficientSet (basis : Nat → Prop) (x : Nat) : Prop :=
  ∀ w t, (∀ y, basis y → occurs w t y) → occurs w t x

def completeAt (w t : Bool) (x : Nat) : Prop :=
  (∀ y, precedes y x → occurs w t y) ∧
    sufficientSet (fun y => precedes y x) x

theorem past_agreement : ∀ w v x, occurs w false x ↔ occurs v false x := by
  intro w v x
  exact ⟨fun h => False.elim (Bool.noConfusion h.2),
    fun h => False.elim (Bool.noConfusion h.2)⟩

theorem all_actual_dependencies_are_actual :
    ∀ w t x y, occurs w t x → precedes y x → occurs w t y := by
  intro _ _ _ _ hx _
  exact hx

theorem saturation :
    ∀ x (basis : Nat → Prop), (∀ y, precedes y x → basis y) →
      sufficientSet basis x := by
  intro x basis covered w t all
  exact all (x + 1) (covered _ (Nat.lt_succ_self x))

theorem every_actual_fact_has_completed_totality :
    ∀ w t x, occurs w t x → completeAt w t x := by
  intro w t x hx
  exact ⟨fun _ _ => hx, saturation x _ (fun _ hy => hy)⟩

theorem individual_complete_predecessor :
    ∀ w t x, occurs w t x →
      ∃ y, precedes y x ∧ occurs w t y ∧
        sufficientSet (fun z => z = y) x := by
  intro w t x hx
  refine ⟨x + 1,Nat.lt_succ_self x,hx,?_⟩
  intro v s all
  exact all (x + 1) rfl

theorem strict_order :
    (∀ x, ¬ precedes x x) ∧
    (∀ x y z, precedes x y → precedes y z → precedes x z) ∧
    (∀ x y, precedes x y → ¬ precedes y x) := by
  refine ⟨?_,?_,?_⟩
  · intro x h
    exact Nat.lt_irrefl x h
  · intro x y z hxy hyz
    exact Nat.lt_trans hyz hxy
  · intro x y hxy hyx
    exact Nat.lt_irrefl x (Nat.lt_trans hyx hxy)

theorem order_not_wellfounded : ¬ WellFounded precedes := by
  intro wf
  have no : ∀ x : Nat, False := by
    intro x
    induction x using wf.induction with
    | h x ih => exact ih (x + 1) (Nat.lt_succ_self x)
  exact no 0

-- The aggregate itself has a distinct sufficient predecessor.
-- Adding the totality as node zero does not remove the infinite regress.
theorem whole_and_members :
    ∀ w t, occurs w t 0 ↔ ∀ n : Nat, occurs w t (n + 1) := by
  intro w t
  exact ⟨fun hx _ => hx,fun all => all 0⟩

theorem whole_basis_complete :
    (∀ n : Nat, occurs true true (n + 1)) ∧
    sufficientSet (fun n => 0 < n) 0 := by
  exact ⟨fun _ => ⟨rfl,rfl⟩,saturation 0 _ (fun _ hy => hy)⟩

theorem counterexample_to_wellfoundedness_from_completed_totality :
    (∀ w v x, occurs w false x ↔ occurs v false x) ∧
    (∀ x (basis : Nat → Prop), (∀ y, precedes y x → basis y) →
      sufficientSet basis x) ∧
    (∀ w t x, occurs w t x → completeAt w t x) ∧
    (∀ w t x, occurs w t x →
      ∃ y, precedes y x ∧ occurs w t y ∧
        sufficientSet (fun z => z = y) x) ∧
    (∀ x, ¬ precedes x x) ∧
    (∀ x y z, precedes x y → precedes y z → precedes x z) ∧
    (∀ x y, precedes x y → ¬ precedes y x) ∧
    (∀ w t, occurs w t 0 ↔ ∀ n : Nat, occurs w t (n + 1)) ∧
    (∀ x, occurs true true x ∧ ¬ occurs false true x) ∧
    ¬ WellFounded precedes := by
  refine ⟨past_agreement,saturation,every_actual_fact_has_completed_totality,
    individual_complete_predecessor,strict_order.1,strict_order.2.1,
    strict_order.2.2,whole_and_members,?_,order_not_wellfounded⟩
  intro x
  exact ⟨⟨rfl,rfl⟩,fun h => Bool.noConfusion h.1⟩

end WaslFasl.CompletedRegressIndependence

namespace WaslFasl.IntentionalLawFixedPointAudit

-- Exact condition on a selector which is required to survive every
-- permitted transformation of the prior material and its law.
theorem invariant_unique_selection_iff_common_fixed_point
    {A S : Type} (move : S → A → A) (chosen : A) :
    (∃ select : A → Prop, select chosen ∧
      (∀ x, select x → x = chosen) ∧
      (∀ s x, select x → select (move s x))) ↔
    (∀ s, move s chosen = chosen) := by
  constructor
  · rintro ⟨select, selected, unique, preserved⟩ s
    exact unique (move s chosen) (preserved s chosen selected)
  · intro fixed
    refine ⟨fun x => x = chosen, rfl, fun _ hx => hx, ?_⟩
    intro s x hx
    exact (congrArg (move s) hx).trans (fixed s)

theorem moved_point_excludes_unique_invariant_selection
    {A S : Type} (move : S → A → A) (chosen : A)
    (s : S) (different : move s chosen ≠ chosen) :
    ¬ (∃ select : A → Prop, select chosen ∧
      (∀ x, select x → x = chosen) ∧
      (∀ q x, select x → select (move q x))) := by
  intro selected
  exact different ((invariant_unique_selection_iff_common_fixed_point move chosen).mp selected s)

-- A law can select an individual by order alone, without a name for it.
def Greatest {A : Type} (le : A → A → Prop) (eligible : A → Prop)
    (a : A) : Prop :=
  eligible a ∧ ∀ x, eligible x → le x a

theorem greatest_is_unique {A : Type} (le : A → A → Prop)
    (eligible : A → Prop)
    (antisymm : ∀ x y, le x y → le y x → x = y)
    (a b : A) (ha : Greatest le eligible a) (hb : Greatest le eligible b) :
    a = b :=
  antisymm a b (hb.2 a ha.1) (ha.2 b hb.1)

theorem structural_law_preserved_by_involutive_order_transport
    {A : Type} (le : A → A → Prop) (eligible : A → Prop)
    (move : A → A) (inverse : ∀ a, move (move a) = a)
    (eligiblePreserved : ∀ a, eligible a → eligible (move a))
    (orderPreserved : ∀ a b, le a b → le (move a) (move b))
    (a : A) (ha : Greatest le eligible a) :
    Greatest le eligible (move a) := by
  refine ⟨eligiblePreserved a ha.1, ?_⟩
  intro b hb
  have edge := orderPreserved (move b) a (ha.2 (move b) (eligiblePreserved b hb))
  rw [inverse b] at edge
  exact edge

theorem structural_selection_is_fixed_by_every_such_transport
    {A : Type} (le : A → A → Prop) (eligible : A → Prop)
    (antisymm : ∀ x y, le x y → le y x → x = y)
    (move : A → A) (inverse : ∀ a, move (move a) = a)
    (eligiblePreserved : ∀ a, eligible a → eligible (move a))
    (orderPreserved : ∀ a b, le a b → le (move a) (move b))
    (a : A) (ha : Greatest le eligible a) :
    move a = a :=
  greatest_is_unique le eligible antisymm (move a) a
    (structural_law_preserved_by_involutive_order_transport
      le eligible move inverse eligiblePreserved orderPreserved a ha) ha

-- Audit model: a structural law (not a constant naming the target)
-- selects the greatest eligible item of a fixed earlier mental field.
def PastEligible (n : Nat) : Prop := 0 < n ∧ n < 3

def LawSelected (n : Nat) : Prop := Greatest (fun x y : Nat => x ≤ y) PastEligible n

theorem past_greatest_exists : LawSelected 2 := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn
  exact Nat.le_of_lt_succ hn.2

theorem past_law_is_uniquely_determining :
    ∀ n, LawSelected n → n = 2 := by
  intro n hn
  exact greatest_is_unique (fun x y : Nat => x ≤ y) PastEligible
    (fun _ _ hab hba => Nat.le_antisymm hab hba) n 2 hn past_greatest_exists

-- The same law determines the same earlier mental target for two distinct
-- acts. Strict priority and an actual nonmental predecessor of every
-- mental item hold simultaneously. No metaphysical premise is postulated.
theorem fixed_structural_law_compatible_with_mental_target :
    WellFounded (fun x y : Nat => x < y) ∧
    (∀ n : Nat, 0 < n → ∃ g : Nat, ¬ 0 < g ∧ g < n) ∧
    (∃ a b : Nat, PastEligible a ∧ PastEligible b ∧ a ≠ b) ∧
    (∃ target : Nat, LawSelected target ∧
      (∀ t, LawSelected t → t = target) ∧
      0 < target ∧ target < 3 ∧ target < 5 ∧
      (3 : Nat) ≠ 5 ∧
      ¬ (∃ t : Nat, LawSelected t ∧ ¬ 0 < t)) := by
  refine ⟨Nat.lt_wfRel.wf, ?_, ?_, ?_⟩
  · intro n hn
    exact ⟨0, by decide, hn⟩
  · exact ⟨1, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
  · refine ⟨2, past_greatest_exists, past_law_is_uniquely_determining,
      by decide, by decide, by decide, by decide, ?_⟩
    rintro ⟨t, selected, nonmental⟩
    exact nonmental selected.1.1

end WaslFasl.IntentionalLawFixedPointAudit

namespace WaslFasl.AggregateCausalExternality

-- D is the full collection of facts true in u and false in v.
-- No well-foundedness or finiteness is required.
def Difference {A W : Type} (actual : W → A → Prop)
    (u v : W) (x : A) : Prop :=
  actual u x ∧ ¬ actual v x

theorem basis_for_difference_totality_intersects_difference {A W : Type}
    (actual : W → A → Prop) (u v : W) (basis : A → Prop)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (present : ∀ y, basis y → actual u y)
    (sufficient : (∀ y, basis y → actual v y) →
      ∀ x, Difference actual u v x → actual v x)
    (x : A) (hx : Difference actual u v x) :
    ∃ y, basis y ∧ Difference actual u v y := by
  cases split (∃ y, basis y ∧ Difference actual u v y) with
  | inl found => exact found
  | inr none =>
    have preserved : ∀ y, basis y → actual v y := by
      intro y hy
      cases split (actual v y) with
      | inl hv => exact hv
      | inr nv => exact False.elim (none ⟨y,hy,present y hy,nv⟩)
    exact False.elim (hx.2 (sufficient preserved x hx))

-- A basis that is prior in the same respect to EVERY member
-- cannot contain a member of the totality: m10, irreflexivity.
theorem common_prior_basis_is_external {A W : Type}
    (actual : W → A → Prop) (u v : W) (basis : A → Prop)
    (rank : A → A → Prop) (irrefl : ∀ x, ¬ rank x x)
    (prior : ∀ y, basis y → ∀ x, Difference actual u v x → rank y x) :
    ∀ y, basis y → ¬ Difference actual u v y := by
  intro y hy dy
  exact irrefl y (prior y hy y dy)

theorem no_difference_from_common_prior_complete_basis {A W : Type}
    (actual : W → A → Prop) (u v : W) (rank : A → A → Prop)
    (irrefl : ∀ x, ¬ rank x x) (split : ∀ P : Prop, P ∨ ¬ P)
    (aggregate : (∃ x, Difference actual u v x) →
      ∃ basis : A → Prop,
        (∀ y, basis y → actual u y) ∧
        (∀ y, basis y → ∀ x, Difference actual u v x → rank y x) ∧
        ((∀ y, basis y → actual v y) →
          ∀ x, Difference actual u v x → actual v x)) :
    ∀ x, actual u x → actual v x := by
  intro x hx
  cases split (actual v x) with
  | inl hv => exact hv
  | inr nv =>
    have dx : Difference actual u v x := ⟨hx,nv⟩
    obtain ⟨basis,present,prior,suff⟩ := aggregate ⟨x,dx⟩
    obtain ⟨y,hy,dy⟩ :=
      basis_for_difference_totality_intersects_difference actual u v
        basis split present suff x dx
    exact False.elim (common_prior_basis_is_external actual u v
      basis rank irrefl prior y hy dy)

-- Being prior to the aggregate is not being prior to each member.
-- The member can suffice for the aggregate without causing itself.
def fact (_ : Bool) (w : Bool) : Prop := w = true
def strictRank (y x : Bool) : Prop := y = false ∧ x = true

theorem aggregate_prior_does_not_imply_member_prior :
    (∀ x, ¬ strictRank x x) ∧
    (∀ x y, strictRank x y → ¬ strictRank y x) ∧
    strictRank false true ∧
    (∀ w, fact true w ↔ fact false w) ∧
    (∀ w, fact false w → fact true w) ∧
    fact false true ∧ ¬ fact false false ∧
    ¬ (∀ x, fact x true → ¬ fact x false → strictRank false x) := by
  refine ⟨?_,?_,⟨rfl,rfl⟩,fun _ => ⟨fun h => h,fun h => h⟩,
    fun _ h => h,rfl,fun h => Bool.noConfusion h,?_⟩
  · intro x h
    exact Bool.noConfusion (h.1.symm.trans h.2)
  · intro x y h k
    exact Bool.noConfusion (h.1.symm.trans k.2)
  · intro prior
    have h := prior false rfl (fun e => Bool.noConfusion e)
    exact Bool.noConfusion h.2

end WaslFasl.AggregateCausalExternality

namespace WaslFasl.CausalSequentIndependence

def Sufficient {A W : Type} (occurs : W → Bool → A → Prop)
    (basis : A → Prop) (x : A) : Prop :=
  ∀ w t, (∀ y, basis y → occurs w t y) → occurs w t x

-- Shared structure, actual grounds, saturated sufficient causes,
-- strict transitive priority, and no outstanding completion.
def LocalPrinciples {A W : Type} (occurs : W → Bool → A → Prop)
    (ground : A → A → Prop) (created : A → Prop) : Prop :=
  (∀ x, ¬ ground x x) ∧
  (∀ x y z, ground x y → ground y z → ground x z) ∧
  (∀ w t x y, occurs w t x → ground y x → occurs w t y) ∧
  (∀ w t x, occurs w t x → Sufficient occurs (fun y => ground y x) x) ∧
  (∀ w t x, created x → occurs w t x →
    ∃ y, ground y x ∧ occurs w t y ∧
      Sufficient occurs (fun z => z = y) x)

def PriorDeterminism {A W : Type} (occurs : W → Bool → A → Prop) : Prop :=
  ∀ u v, (∀ x, occurs u false x ↔ occurs v false x) →
    ∀ x, occurs u true x ↔ occurs v true x

inductive Fact where
  | past
  | event (b : Bool) (n : Nat)

def occurrence (w t : Bool) (x : Fact) : Prop :=
  match x with
  | .past => True
  | .event b _ => t = true ∧ w = b

def createdFact (x : Fact) : Prop :=
  match x with
  | .past => False
  | .event _ _ => True

def grounding (y x : Fact) : Prop :=
  match y,x with
  | .past, .event _ _ => True
  | .event b m, .event c n => b = c ∧ n < m
  | _,_ => False

theorem local_principles_hold :
    LocalPrinciples occurrence grounding createdFact := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx
    cases x with
    | past => exact hx
    | event b n => exact Nat.lt_irrefl n hx.2
  · intro x y z hxy hyz
    cases x with
    | past =>
      cases y with
      | past => exact False.elim hxy
      | event c n =>
        cases z with
        | past => exact False.elim hyz
        | event d k => exact True.intro
    | event b m =>
      cases y with
      | past => exact False.elim hxy
      | event c n =>
        cases z with
        | past => exact False.elim hyz
        | event d k => exact ⟨hxy.1.trans hyz.1,Nat.lt_trans hyz.2 hxy.2⟩
  · intro w t x y hx hy
    cases x with
    | past =>
      cases y <;> exact False.elim hy
    | event b n =>
      cases y with
      | past => exact True.intro
      | event c m => exact ⟨hx.1,hx.2.trans hy.1.symm⟩
  · intro w t x _ v s all
    cases x with
    | past => exact True.intro
    | event b n =>
      exact all (.event b (n+1)) ⟨rfl,Nat.lt_succ_self n⟩
  · intro w t x hc hx
    cases x with
    | past => exact False.elim hc
    | event b n =>
      refine ⟨.event b (n+1),⟨rfl,Nat.lt_succ_self n⟩,hx,?_⟩
      intro v s all
      exact all (.event b (n+1)) rfl

theorem common_nonempty_past :
    (∀ w, occurrence w false .past) ∧
    (∀ u v x, occurrence u false x ↔ occurrence v false x) := by
  refine ⟨fun _ => True.intro,?_⟩
  intro u v x
  cases x with
  | past => exact ⟨fun h => h,fun h => h⟩
  | event b n =>
    exact ⟨fun h => False.elim (Bool.noConfusion h.1),
      fun h => False.elim (Bool.noConfusion h.1)⟩

theorem each_alternative_is_actual_in_its_resource :
    ∀ b n, occurrence b true (.event b n) ∧
      ¬ occurrence (!b) true (.event b n) := by
  intro b n
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro h
  cases b <;> exact Bool.noConfusion h.2

theorem prior_determinism_fails : ¬ PriorDeterminism occurrence := by
  intro d
  have h := (d true false (common_nonempty_past.2 true false)
    (.event true 0)).mp ⟨rfl,rfl⟩
  exact Bool.noConfusion h.2

-- The universal inference is false, not just unproved by one search.
theorem no_universal_inference_from_local_principles :
    ¬ (∀ (A W : Type) (occurs : W → Bool → A → Prop)
      (ground : A → A → Prop) (created : A → Prop),
      LocalPrinciples occurs ground created → PriorDeterminism occurs) := by
  intro derive
  exact prior_determinism_fails
    (derive Fact Bool occurrence grounding createdFact local_principles_hold)

-- Alternative sufficient route: compare only the common past fiber,
-- and use local completeness for all actual facts with a strict
-- well-founded order; no assumption of a sufficient root is needed.
theorem prior_determinism_from_rank_foundation {A W : Type}
    (occurs : W → Bool → A → Prop) (ground : A → A → Prop)
    (created : A → Prop) (h : LocalPrinciples occurs ground created)
    (wf : WellFounded ground) : PriorDeterminism occurs := by
  intro u v _
  have all : ∀ x a b, occurs a true x → occurs b true x := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro a b hx
      apply h.2.2.2.1 a true x hx b true
      intro y hy
      exact ih y hy a b (h.2.2.1 a true x y hx hy)
  intro x
  exact ⟨all x u v,all x v u⟩

-- Same-past determinism alone does not imply a well-founded order.
theorem determinism_does_not_require_foundation :
    ∃ (occurs : Bool → Bool → Nat → Prop) (ground : Nat → Nat → Prop),
      PriorDeterminism occurs ∧ ¬ WellFounded ground := by
  refine ⟨fun _ _ _ => True,fun y x => y = x+1,?_,?_⟩
  · intro _ _ _ _
    exact ⟨fun h => h,fun h => h⟩
  · intro wf
    have no : ∀ x : Nat, False := by
      intro x
      induction x using wf.induction with
      | h x ih => exact ih (x+1) rfl
    exact no 0

end WaslFasl.CausalSequentIndependence

namespace WaslFasl.IntentionalJointPremiseAudit

-- Two interpretations of a previous mental field, with one fixed
-- structural law, two distinct imaginary judgments and a calibrated
-- external judgment. The target of the latter is not the imagined object.
inductive Judgment where
  | affirm
  | deny
  | external
  deriving DecidableEq

abbrev Mental (n : Nat) : Prop := 0 < n

abbrev Actual (w : Bool) (n : Nat) : Prop :=
  n < 9 ∧ (n ≠ 2 ∨ w = true)

abbrev Past (w : Bool) (n : Nat) : Prop :=
  n = 1 ∨ (n = 2 ∧ w = true)

def Selected (w : Bool) (n : Nat) : Prop :=
  WaslFasl.IntentionalLawFixedPointAudit.Greatest
    (fun x y : Nat => x ≤ y) (Past w) n

abbrev Chosen (w : Bool) : Nat := if w then 2 else 1

abbrev Act : Judgment → Nat
  | .affirm => 3
  | .deny => 5
  | .external => 7

abbrev Target (w : Bool) : Judgment → Nat
  | .affirm => Chosen w
  | .deny => Chosen w
  | .external => 0

abbrev Image (j : Judgment) : Nat := Act j + 1

abbrev Polarity : Judgment → Prop
  | .affirm => True
  | .deny => False
  | .external => True

abbrev Property (n : Nat) : Prop := n = 0 ∨ n = 2

abbrev Correct (w : Bool) (j : Judgment) : Prop :=
  Polarity j ↔ Property (Target w j)

abbrev Prior (w : Bool) (a b : Nat) : Prop :=
  Actual w a ∧ Actual w b ∧ a < b

def SamePast (w v : Bool) : Prop :=
  ∀ n, Past w n ↔ Past v n

def Exhausted (w : Bool) (j : Judgment) : Prop :=
  ∀ v, SamePast w v → Target w j = Target v j

abbrev Appearance (n : Nat) : Prop := n = 0

-- Q5, Q19: strict, transitive, well-founded precedence.
theorem prior_well_founded (w : Bool) : WellFounded (Prior w) := by
  apply WellFounded.intro
  intro n
  induction n using Nat.lt_wfRel.wf.induction with
  | h n ih =>
    exact Acc.intro n (fun m edge => ih m edge.2.2)

theorem prior_transitive (w : Bool) :
    ∀ a b c, Prior w a b → Prior w b c → Prior w a c := by
  intro a b c ab bc
  exact ⟨ab.1, bc.2.1, Nat.lt_trans ab.2.2 bc.2.2⟩

theorem prior_irreflexive (w : Bool) :
    ∀ a, ¬ Prior w a a := by
  intro a edge
  exact Nat.lt_irrefl a edge.2.2

theorem mental_past_is_actual (w : Bool) :
    ∀ n, Past w n → Actual w n ∧ Mental n := by
  intro n member
  cases member with
  | inl one =>
    subst n
    exact ⟨⟨by decide, Or.inl (by decide)⟩, by decide⟩
  | inr two =>
    obtain ⟨eq, yes⟩ := two
    subst n
    exact ⟨⟨by decide, Or.inr yes⟩, by decide⟩

theorem selected_exists (w : Bool) : Selected w (Chosen w) := by
  cases w with
  | false =>
    refine ⟨Or.inl rfl, ?_⟩
    intro n member
    cases member with
    | inl one =>
      subst n
      exact Nat.le_refl 1
    | inr two =>
      exact False.elim (Bool.noConfusion two.2)
  | true =>
    refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
    intro n member
    cases member with
    | inl one =>
      subst n
      decide
    | inr two =>
      obtain ⟨eq, _⟩ := two
      subst n
      exact Nat.le_refl 2

theorem selected_unique (w : Bool) (n : Nat) (hn : Selected w n) :
    n = Chosen w :=
  WaslFasl.IntentionalLawFixedPointAudit.greatest_is_unique
    (fun x y : Nat => x ≤ y) (Past w)
    (fun _ _ ab ba => Nat.le_antisymm ab ba)
    n (Chosen w) hn (selected_exists w)

theorem selected_target_actual_mental (w : Bool) :
    Actual w (Chosen w) ∧ Mental (Chosen w) :=
  mental_past_is_actual w _ (selected_exists w).1

-- Q0.5 and Q2.5: all target, act, and completed image endpoints
-- actually exist, with the target prior to taking and taking prior to image.
theorem acquisition_conditions (w : Bool) (j : Judgment) :
    Prior w (Target w j) (Act j) ∧ Prior w (Act j) (Image j) := by
  cases w <;> cases j <;> decide

theorem every_actual_mental_has_external_prior (w : Bool) :
    ∀ n, Actual w n → Mental n →
      ∃ g, ¬ Mental g ∧ Prior w g n := by
  intro n actual mental
  have zero : Actual w 0 := ⟨by decide, Or.inl (by decide)⟩
  exact ⟨0, by decide, zero, actual, mental⟩

theorem acts_are_mental (j : Judgment) : Mental (Act j) ∧ Mental (Image j) := by
  cases j <;> decide

-- M10: actual distinct acts with one and the same imagined subject.
theorem distinct_acts_share_actual_mental_target (w : Bool) :
    Act .affirm ≠ Act .deny ∧
    Target w .affirm = Target w .deny ∧
    Actual w (Target w .affirm) ∧ Mental (Target w .affirm) :=
  ⟨by decide, rfl, selected_target_actual_mental w⟩

-- M7, Q6: occurrence does not settle correctness, but the complete
-- earlier mental field together with the fixed law and polarity does.
theorem same_past_identifies_world {w v : Bool} (same : SamePast w v) :
    w = v := by
  cases w <;> cases v
  · rfl
  · have impossible : Past false 2 := (same 2).mpr (Or.inr ⟨rfl, rfl⟩)
    exact False.elim (by
      cases impossible with
      | inl eq => exact (by decide : (2 : Nat) ≠ 1) eq
      | inr both => exact Bool.noConfusion both.2)
  · have impossible : Past false 2 := (same 2).mp (Or.inr ⟨rfl, rfl⟩)
    exact False.elim (by
      cases impossible with
      | inl eq => exact (by decide : (2 : Nat) ≠ 1) eq
      | inr both => exact Bool.noConfusion both.2)
  · rfl

theorem complete_past_determines_target (w : Bool) (j : Judgment) :
    Exhausted w j := by
  intro v same
  exact congrArg (fun u => Target u j) (same_past_identifies_world same)

theorem complete_past_and_judgment_determine_verdict
    {w v : Bool} (same : SamePast w v) (j : Judgment) :
    Correct w j ↔ Correct v j := by
  have eq := same_past_identifies_world same
  cases eq
  exact Iff.rfl

theorem occurring_judgment_can_fail_and_succeed :
    Actual false (Act .affirm) ∧ Actual true (Act .affirm) ∧
    ¬ Correct false .affirm ∧ Correct true .affirm := by
  decide

theorem different_reports_same_subject_and_criterion :
    Target true .affirm = Target true .deny ∧
    Correct true .affirm ∧ ¬ Correct true .deny := by
  decide

-- M8/M9 and calibrated Q6 witness: genuine external reference is
-- available and nonvacuously verified for a separate report.
theorem calibrated_external_report (w : Bool) :
    Correct w .external ∧ Actual w (Target w .external) ∧
    ¬ Mental (Target w .external) ∧
    Appearance (Target w .external) ∧
    Prior w (Target w .external) (Act .external) := by
  cases w <;> decide

-- Q8: mental targethood and external appearance are not coextensive.
theorem imaginary_target_lacks_external_appearance (w : Bool) :
    Actual w (Target w .affirm) ∧ ¬ Appearance (Target w .affirm) := by
  cases w <;> decide

theorem no_external_object_satisfies_the_mental_selection (w : Bool) :
    ¬ (∃ n, Selected w n ∧ ¬ Mental n) := by
  rintro ⟨n, selected, external⟩
  exact external (mental_past_is_actual w n selected.1).2

-- The relevant requirements hold jointly, not merely in separate models.
-- Here Exhausted is exactly the sufficient-material invariance test of
-- W4 12-20, applied to a complete prior field plus a fixed selector.
theorem joint_local_requirements_do_not_refute_complete_mental_basis :
    (∀ w, WellFounded (Prior w)) ∧
    (∀ w a b c, Prior w a b → Prior w b c → Prior w a c) ∧
    (∀ w a, ¬ Prior w a a) ∧
    (∀ w j, Prior w (Target w j) (Act j) ∧ Prior w (Act j) (Image j)) ∧
    (∀ w n, Actual w n → Mental n → ∃ g, ¬ Mental g ∧ Prior w g n) ∧
    (∀ w, Act .affirm ≠ Act .deny ∧ Target w .affirm = Target w .deny) ∧
    (Actual false (Act .affirm) ∧ Actual true (Act .affirm) ∧
      ¬ Correct false .affirm ∧ Correct true .affirm) ∧
    (∀ w, Correct w .external ∧ Actual w (Target w .external) ∧
      ¬ Mental (Target w .external) ∧ Appearance (Target w .external)) ∧
    (∀ w, Actual w (Target w .affirm) ∧ Mental (Target w .affirm) ∧
      Selected w (Target w .affirm) ∧
      (∀ n, Selected w n → n = Target w .affirm) ∧
      Exhausted w .affirm ∧ ¬ Appearance (Target w .affirm)) := by
  refine ⟨prior_well_founded, prior_transitive, prior_irreflexive,
    acquisition_conditions, every_actual_mental_has_external_prior,
    ?_, occurring_judgment_can_fail_and_succeed, ?_, ?_⟩
  · intro w
    exact ⟨(distinct_acts_share_actual_mental_target w).1, rfl⟩
  · intro w
    obtain ⟨correct, actual, external, appears, _⟩ := calibrated_external_report w
    exact ⟨correct, actual, external, appears⟩
  · intro w
    exact ⟨(selected_target_actual_mental w).1,
      (selected_target_actual_mental w).2,
      selected_exists w, selected_unique w,
      complete_past_determines_target w .affirm,
      (imaginary_target_lacks_external_appearance w).2⟩

end WaslFasl.IntentionalJointPremiseAudit

namespace WaslFasl.IntentionalExistenceWithdrawalAudit

-- Definition 12 and Q6.41: exact determination of a fixed subject's
-- presence by a material does not itself settle what occurs at withdrawal.
theorem withdrawal_entailment_iff_negative_zero_value
    {W M : Type} (material : W → M) (present : W → Prop)
    (criterion : M → Prop) (empty : M)
    (exactCriterion : ∀ w, present w ↔ criterion (material w))
    (w0 : W) (emptyRealized : material w0 = empty) :
    (∀ w, present w → material w ≠ empty) ↔ ¬ criterion empty := by
  constructor
  · intro depends yes
    exact depends w0 ((exactCriterion w0).mpr (emptyRealized.symm ▸ yes)) emptyRealized
  · intro no w yes absent
    exact no (absent ▸ (exactCriterion w).mp yes)

theorem positive_zero_value_refutes_dependence_of_same_subject
    {W M : Type} (material : W → M) (present : W → Prop)
    (criterion : M → Prop) (empty : M)
    (exactCriterion : ∀ w, present w ↔ criterion (material w))
    (w0 : W) (emptyRealized : material w0 = empty)
    (survives : criterion empty) :
    present w0 ∧ ¬ (∀ w, present w → material w ≠ empty) := by
  refine ⟨(exactCriterion w0).mpr (emptyRealized.symm ▸ survives), ?_⟩
  intro depends
  exact ((withdrawal_entailment_iff_negative_zero_value material present
    criterion empty exactCriterion w0 emptyRealized).mp depends) survives

-- One and the same subject, not a replacement with equal description,
-- must be retained under the admissible withdrawal. The conjunction
-- also settles non-entailment of appearance for this particular subject.
theorem retained_subject_withdrawal_and_nonappearance
    {W A : Type} (present appears : W → A → Prop)
    (standing : W → Prop) (subject : A) (actual withdrawn : W)
    (actualSubject : present actual subject)
    (retained : present withdrawn subject)
    (absent : ¬ standing withdrawn) (hidden : ¬ appears withdrawn subject) :
    present actual subject ∧
      (¬ ∀ w, present w subject → standing w) ∧
      (¬ ∀ w, present w subject → appears w subject) :=
  ⟨actualSubject, fun dependency => absent (dependency withdrawn retained),
    fun manifestation => hidden (manifestation withdrawn retained)⟩

-- Audit only: two interpretations agree on the entire reference graph,
-- including the absence of any act of reference after withdrawal, and
-- on actual existence at every case with standing. Their ontic
-- withdrawal verdict differs. Different structural selections remain
-- possible in both interpretations.
abbrev Resource := Bool × Bool × Bool
abbrev Standing (w : Resource) : Prop := w.1 = true
abbrev Material (w : Resource) : Bool × Bool := (w.1, w.2.1)
abbrev Reference (w : Resource) : Option Bool :=
  if w.1 then some w.2.1 else none
abbrev Present (independent : Bool) (w : Resource) (a : Bool) : Prop :=
  a = w.2.1 ∧ (independent = true ∨ Standing w)

theorem every_report_has_actual_subject (independent : Bool)
    (w : Resource) (a : Bool) (report : Reference w = some a) :
    Present independent w a := by
  rcases w with ⟨b, c, d⟩
  cases b with
  | false => cases report
  | true =>
    have eq : c = a := Option.some.inj report
    exact ⟨eq.symm, Or.inr rfl⟩

theorem reference_factors_through_material :
    ∃ select : Bool × Bool → Option Bool,
      ∀ w : Resource, Reference w = select (Material w) :=
  ⟨fun m => if m.1 then some m.2 else none, fun _ => rfl⟩

theorem presence_factors_through_material (independent : Bool) (a : Bool) :
    ∃ criterion : Bool × Bool → Prop,
      ∀ w : Resource, Present independent w a ↔ criterion (Material w) :=
  ⟨fun m => a = m.2 ∧ (independent = true ∨ m.1 = true), fun _ => Iff.rfl⟩

theorem both_interpretations_agree_with_standing (w : Resource) (a : Bool)
    (standing : Standing w) :
    Present true w a ↔ Present false w a := by
  exact ⟨fun yes => ⟨yes.1, Or.inr standing⟩,
    fun yes => ⟨yes.1, Or.inl rfl⟩⟩

theorem dependent_interpretation_loses_subject_on_withdrawal :
    ∀ w : Resource, Present false w false → Standing w := by
  intro w holds
  cases holds.2 with
  | inl impossible => cases impossible
  | inr yes => exact yes

theorem independent_interpretation_retains_same_subject :
    Present true (true, false, false) false ∧
    Present true (false, false, false) false ∧
    ¬ Standing (false, false, false) := by
  exact ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inl rfl⟩, Bool.noConfusion⟩

theorem identical_reference_data_underdetermine_ontic_dependence :
    (∀ w a, Reference w = some a → Present true w a ∧ Present false w a) ∧
    (∀ w a, Standing w → (Present true w a ↔ Present false w a)) ∧
    Reference (true, false, false) = some false ∧
    Reference (true, false, true) = some false ∧
    Reference (true, true, false) = some true ∧
    Reference (false, false, false) = none ∧
    (∀ w : Resource, Present false w false → Standing w) ∧
    ¬ (∀ w : Resource, Present true w false → Standing w) := by
  refine ⟨?_, both_interpretations_agree_with_standing, rfl, rfl, rfl, rfl,
    dependent_interpretation_loses_subject_on_withdrawal, ?_⟩
  · intro w a report
    exact ⟨every_report_has_actual_subject true w a report,
      every_report_has_actual_subject false w a report⟩
  · intro dependency
    exact independent_interpretation_retains_same_subject.2.2
      (dependency (false, false, false) independent_interpretation_retains_same_subject.2.1)

end WaslFasl.IntentionalExistenceWithdrawalAudit

namespace WaslFasl.IntentionalPrerequisiteWithdrawal

-- A retained domain is closed under actual strict prerequisites.
def Closed {A : Type} (actual : A → Prop) (prior : A → A → Prop)
    (keep : A → Prop) : Prop :=
  ∀ a b, actual a → keep b → prior a b → keep a

def Cone {A : Type} (actual : A → Prop) (prior : A → A → Prop)
    (target a : A) : Prop :=
  actual a ∧ (a = target ∨ prior a target)

theorem cone_contains_target {A : Type} (actual : A → Prop)
    (prior : A → A → Prop) (target : A) (present : actual target) :
    Cone actual prior target target :=
  ⟨present, Or.inl rfl⟩

theorem cone_is_closed {A : Type} (actual : A → Prop)
    (prior : A → A → Prop)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (target : A) : Closed actual prior (Cone actual prior target) := by
  intro a b ha hb edge
  refine ⟨ha, Or.inr ?_⟩
  cases hb.2 with
  | inl same => exact same ▸ edge
  | inr before => exact trans a b target edge before

theorem every_closed_retention_contains_cone {A : Type}
    (actual : A → Prop) (prior : A → A → Prop) (target : A)
    (keep : A → Prop) (closed : Closed actual prior keep)
    (retained : keep target) :
    ∀ a, Cone actual prior target a → keep a := by
  intro a member
  cases member.2 with
  | inl same => exact same.symm ▸ retained
  | inr before => exact closed a target member.1 retained before

-- Exact criterion for withdrawing any family of nodes while retaining
-- the very same target, relative to closure under actual prerequisites.
theorem closed_withdrawal_iff_no_forbidden_prerequisite {A : Type}
    (actual forbidden : A → Prop) (prior : A → A → Prop)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (target : A) (present : actual target) :
    (∃ keep : A → Prop, keep target ∧
      (∀ a, keep a → actual a) ∧ Closed actual prior keep ∧
      (∀ a, forbidden a → ¬ keep a)) ↔
    (∀ a, forbidden a → ¬ Cone actual prior target a) := by
  constructor
  · rintro ⟨keep, retained, _, closed, excludes⟩ a blocked member
    exact excludes a blocked
      (every_closed_retention_contains_cone actual prior target keep closed retained a member)
  · intro disjoint
    exact ⟨Cone actual prior target, cone_contains_target actual prior target present,
      fun _ member => member.1, cone_is_closed actual prior trans target, disjoint⟩

theorem cone_excludes_every_strict_successor {A : Type}
    (actual : A → Prop) (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (target successor : A) (after : prior target successor) :
    ¬ Cone actual prior target successor := by
  intro member
  cases member.2 with
  | inl same => exact irrefl target (same ▸ after)
  | inr before => exact irrefl target (trans target successor target after before)

def Restricted {A : Type} (keep : A → Prop) (prior : A → A → Prop)
    (a b : A) : Prop :=
  keep a ∧ keep b ∧ prior a b

theorem restriction_preserves_transitivity {A : Type}
    (keep : A → Prop) (prior : A → A → Prop)
    (trans : ∀ a b c, prior a b → prior b c → prior a c) :
    ∀ a b c, Restricted keep prior a b → Restricted keep prior b c →
      Restricted keep prior a c :=
  fun a b c ab bc => ⟨ab.1, bc.2.1, trans a b c ab.2.2 bc.2.2⟩

theorem restriction_preserves_well_foundedness {A : Type}
    (keep : A → Prop) (prior : A → A → Prop) (wf : WellFounded prior) :
    WellFounded (Restricted keep prior) := by
  apply WellFounded.intro
  intro a
  induction a using wf.induction with
  | h a ih => exact Acc.intro a (fun b edge => ih b edge.2.2)

-- The restricted target relation retains every actual prerequisite of
-- every retained act. Uniqueness is inherited, not postulated anew.
theorem actual_target_retained {A : Type}
    (actual keep : A → Prop) (prior refers : A → A → Prop)
    (closed : Closed actual prior keep)
    (targetPrior : ∀ t a, refers t a → prior t a)
    (target act : A) (realized : actual target)
    (retained : keep act) (ref : refers target act) :
    Restricted keep refers target act :=
  ⟨closed target act realized retained (targetPrior target act ref), retained, ref⟩

theorem restricted_targets_remain_unique {A : Type}
    (keep : A → Prop) (refers : A → A → Prop)
    (unique : ∀ t u a, refers t a → refers u a → t = u) :
    ∀ t u a, Restricted keep refers t a → Restricted keep refers u a → t = u :=
  fun t u a ht hu => unique t u a ht.2.2 hu.2.2

-- Necessary conditions are not automatically sufficient generation laws.
-- A cut retaining a target may be closed backwards but not forwards.
theorem backward_closure_does_not_imply_forward_closure :
    ∃ (prior : Bool → Bool → Prop) (keep : Bool → Prop),
      Closed (fun _ => True) prior keep ∧ keep false ∧ ¬ keep true ∧
      prior false true ∧ ¬ (∀ a b, keep a → prior a b → keep b) := by
  refine ⟨fun a b => a = false ∧ b = true, fun a => a = false,
    ?_, rfl, by decide, ⟨rfl, rfl⟩, ?_⟩
  · intro a b _ hb edge
    exact False.elim (Bool.noConfusion (hb.symm.trans edge.2))
  · intro forwards
    exact Bool.noConfusion (forwards false true rfl ⟨rfl, rfl⟩)

end WaslFasl.IntentionalPrerequisiteWithdrawal

namespace WaslFasl.LocalSourcehoodDivision

-- m14: alternative while the very same complete cause is retained.
theorem m14_impossible {W M : Type}
    (occurs : W → Prop) (holds : W → M → Prop)
    (basis : M → Prop)
    (m7 : ∀ v, (∀ m, basis m → holds v m) → occurs v)
    (v : W) (retained : ∀ m, basis m → holds v m)
    (alternative : ¬ occurs v) : False := by
  exact alternative (m7 v retained)

-- Alternative and completeness are incompatible only in the
-- same respect: past retention is not substituted for completeness.
theorem alternative_requires_change_in_complete_basis {W M : Type}
    (occurs : W → Prop) (holds : W → M → Prop)
    (basis : M → Prop)
    (m7 : ∀ v, (∀ m, basis m → holds v m) → occurs v)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (v : W) (alternative : ¬ occurs v) :
    ∃ m, basis m ∧ ¬ holds v m := by
  cases split (∃ m, basis m ∧ ¬ holds v m) with
  | inl found => exact found
  | inr none =>
    apply False.elim
    apply alternative
    apply m7
    intro m hm
    cases split (holds v m) with
    | inl yes => exact yes
    | inr no => exact False.elim (none ⟨m,hm,no⟩)

-- m16 as expressly defined: a real determining ground is admitted,
-- but both self-grounding and any distinct determiner are excluded.
theorem m16_impossible_by_exhaustive_identity {A : Type}
    (determines : A → A → Prop) (x : A)
    (m5 : ∃ y, determines y x)
    (noSelf : ¬ determines x x)
    (noOther : ∀ y, y ≠ x → ¬ determines y x)
    (split : ∀ y, y = x ∨ y ≠ x) : False := by
  obtain ⟨y,hy⟩ := m5
  cases split y with
  | inl eq =>
    subst y
    exact noSelf hy
  | inr ne => exact noOther y ne hy

-- Without the exclusion of a distinct ground, m16's contradiction
-- cannot be transferred to a doctrine that denies only prior necessity.
theorem distinct_ground_is_remaining_branch {A : Type}
    (determines : A → A → Prop) (x : A)
    (m5 : ∃ y, determines y x)
    (noSelf : ¬ determines x x)
    (split : ∀ y, y = x ∨ y ≠ x) :
    ∃ y, y ≠ x ∧ determines y x := by
  obtain ⟨y,hy⟩ := m5
  cases split y with
  | inl eq =>
    subst y
    exact False.elim (noSelf hy)
  | inr ne => exact ⟨y,ne,hy⟩

end WaslFasl.LocalSourcehoodDivision

namespace WaslFasl.ChoiceDisjunctionClosure

def Closed {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (s : A → Prop) : Prop :=
  (∀ x, seed x → s x) ∧
  (∀ (basis : A → Prop) x, rule basis x →
    (∀ y, basis y → s y) → s x)

def Core {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (x : A) : Prop :=
  ∀ s : A → Prop, Closed seed rule s → s x

theorem core_closed {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) :
    Closed seed rule (Core seed rule) := by
  constructor
  · intro x hx s hs
    exact hs.1 x hx
  · intro basis x r all s hs
    exact hs.2 basis x r (fun y hy => all y hy s hs)

theorem intersection_closed {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (s t : A → Prop)
    (cs : Closed seed rule s) (ct : Closed seed rule t) :
    Closed seed rule (fun x => s x ∧ t x) := by
  constructor
  · intro x hx
    exact ⟨cs.1 x hx,ct.1 x hx⟩
  · intro basis x r all
    exact ⟨cs.2 basis x r (fun y hy => (all y hy).1),
      ct.2 basis x r (fun y hy => (all y hy).2)⟩

-- A total choice entailed by positive sufficient-cause rules
-- entails one fixed disjunct. No global generation, finiteness,
-- or well-foundedness of the rules is assumed.
theorem causal_disjunction_property {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (f t : A)
    (total : ∀ s : A → Prop, Closed seed rule s → s f ∨ s t) :
    (∀ s : A → Prop, Closed seed rule s → s f) ∨
    (∀ s : A → Prop, Closed seed rule s → s t) :=
  total (Core seed rule) (core_closed seed rule)

theorem fixed_choice_from_total_causal_consequence {A W : Type}
    (seed : A → Prop) (rule : (A → Prop) → A → Prop)
    (actual : W → A → Prop) (f t : A)
    (closed : ∀ w, Closed seed rule (actual w))
    (exclusive : ∀ w, actual w f → ¬ actual w t)
    (total : ∀ s : A → Prop, Closed seed rule s → s f ∨ s t) :
    (∀ w, actual w f ∧ ¬ actual w t) ∨
    (∀ w, actual w t ∧ ¬ actual w f) := by
  cases causal_disjunction_property seed rule f t total with
  | inl hf =>
    exact Or.inl (fun w => ⟨hf (actual w) (closed w),
      exclusive w (hf (actual w) (closed w))⟩)
  | inr ht =>
    exact Or.inr (fun w => ⟨ht (actual w) (closed w),
      fun hf => exclusive w hf (ht (actual w) (closed w))⟩)

-- It suffices to establish exhaustiveness just on pairwise common
-- facts of actual resources, instead of every abstract closed set.
theorem agreement_from_intersection_totality {A W : Type}
    (actual : W → A → Prop) (f t : A)
    (exclusive : ∀ w, actual w f → ¬ actual w t)
    (totalCommon : ∀ u v, (actual u f ∧ actual v f) ∨
      (actual u t ∧ actual v t)) :
    ∀ u v, actual u f ↔ actual v f := by
  intro u v
  cases totalCommon u v with
  | inl hf => exact ⟨fun _ => hf.2,fun _ => hf.1⟩
  | inr ht =>
    exact ⟨fun h => False.elim (exclusive u h ht.1),
      fun h => False.elim (exclusive v h ht.2)⟩

inductive Fact where
  | prior
  | decision
  | alternative (b : Bool) (n : Nat)

def seed (x : Fact) : Prop := x = .prior

def rule (basis : Fact → Prop) (x : Fact) : Prop :=
  match x with
  | .prior => False
  | .decision => basis .prior
  | .alternative b n => basis (.alternative b (n+1))

def rank (y x : Fact) : Prop :=
  match y,x with
  | .prior,.decision => True
  | .alternative b m,.alternative c n => b = c ∧ n < m
  | _,_ => False

def actual (w : Bool) (x : Fact) : Prop :=
  match x with
  | .prior => True
  | .decision => True
  | .alternative b _ => b = w

def neutral (x : Fact) : Prop :=
  match x with
  | .prior => True
  | .decision => True
  | .alternative _ _ => False

theorem actual_closed (w : Bool) : Closed seed rule (actual w) := by
  constructor
  · intro x hx
    cases x with
    | prior => exact True.intro
    | decision => exact False.elim (Fact.noConfusion hx)
    | alternative b n => exact False.elim (Fact.noConfusion hx)
  · intro basis x r all
    cases x with
    | prior => exact True.intro
    | decision => exact True.intro
    | alternative b n => exact all (.alternative b (n+1)) r

theorem neutral_closed : Closed seed rule neutral := by
  constructor
  · intro x hx
    cases x with
    | prior => exact True.intro
    | decision => exact False.elim (Fact.noConfusion hx)
    | alternative b n => exact False.elim (Fact.noConfusion hx)
  · intro basis x r all
    cases x with
    | prior => exact True.intro
    | decision => exact True.intro
    | alternative b n => exact all (.alternative b (n+1)) r

theorem strict_rank : (∀ x, ¬ rank x x) ∧
    (∀ x y z, rank x y → rank y z → rank x z) := by
  constructor
  · intro x hx
    cases x with
    | prior => exact hx
    | decision => exact hx
    | alternative b n => exact Nat.lt_irrefl n hx.2
  · intro x y z hxy hyz
    cases x with
    | prior =>
      cases y with
      | prior => exact False.elim hxy
      | decision => cases z <;> exact False.elim hyz
      | alternative b n => exact False.elim hxy
    | decision => cases y <;> exact False.elim hxy
    | alternative b m =>
      cases y with
      | prior => exact False.elim hxy
      | decision => exact False.elim hxy
      | alternative c n =>
        cases z with
        | prior => exact False.elim hyz
        | decision => exact False.elim hyz
        | alternative d k => exact ⟨hxy.1.trans hyz.1,Nat.lt_trans hyz.2 hxy.2⟩

theorem each_nonseed_actual_has_strict_sufficient_basis :
    ∀ w x, actual w x → ¬ seed x →
      ∃ basis : Fact → Prop, rule basis x ∧
        (∀ y, basis y → rank y x ∧ actual w y) := by
  intro w x hx ns
  cases x with
  | prior => exact False.elim (ns rfl)
  | decision =>
    refine ⟨fun y => y = .prior,rfl,?_⟩
    intro y hy
    subst y
    exact ⟨True.intro,True.intro⟩
  | alternative b n =>
    refine ⟨fun y => y = .alternative b (n+1),rfl,?_⟩
    intro y hy
    subst y
    exact ⟨⟨rfl,Nat.lt_succ_self n⟩,hx⟩

theorem actual_choice_total_exclusive (w : Bool) :
    (actual w (.alternative false 0) ∨ actual w (.alternative true 0)) ∧
    ¬ (actual w (.alternative false 0) ∧ actual w (.alternative true 0)) := by
  cases w with
  | false =>
    exact ⟨Or.inl rfl,fun h => Bool.noConfusion h.2⟩
  | true =>
    exact ⟨Or.inr rfl,fun h => Bool.noConfusion h.1⟩

theorem neutral_is_intersection :
    ∀ x, neutral x ↔ actual false x ∧ actual true x := by
  intro x
  cases x with
  | prior => exact ⟨fun _ => ⟨True.intro,True.intro⟩,fun _ => True.intro⟩
  | decision => exact ⟨fun _ => ⟨True.intro,True.intro⟩,fun _ => True.intro⟩
  | alternative b n =>
    exact ⟨fun h => False.elim h,fun h => Bool.noConfusion (h.1.symm.trans h.2)⟩

theorem actual_totality_does_not_imply_causal_totality :
    (∀ w, Closed seed rule (actual w)) ∧
    (∀ w, actual w .decision) ∧
    (∀ w, (actual w (.alternative false 0) ∨ actual w (.alternative true 0)) ∧
      ¬ (actual w (.alternative false 0) ∧ actual w (.alternative true 0))) ∧
    (∀ w x, actual w x → ¬ seed x →
      ∃ basis : Fact → Prop, rule basis x ∧
        (∀ y, basis y → rank y x ∧ actual w y)) ∧
    (∀ x, ¬ rank x x) ∧
    (∀ x y z, rank x y → rank y z → rank x z) ∧
    ¬ (∀ s : Fact → Prop, Closed seed rule s →
      s (.alternative false 0) ∨ s (.alternative true 0)) := by
  refine ⟨actual_closed,fun _ => True.intro,actual_choice_total_exclusive,
    each_nonseed_actual_has_strict_sufficient_basis,strict_rank.1,strict_rank.2,?_⟩
  intro total
  cases total neutral neutral_closed with
  | inl h => exact h
  | inr h => exact h

end WaslFasl.ChoiceDisjunctionClosure

namespace WaslFasl.CausalGenerationClosure

def Closed {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (state : A → Prop) : Prop :=
  (∀ x, seed x → state x) ∧
  (∀ (basis : A → Prop) x, rule basis x →
    (∀ y, basis y → state y) → state x)

def Generated {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (x : A) : Prop :=
  ∀ state : A → Prop, Closed seed rule state → state x

theorem generated_closed {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) :
    Closed seed rule (Generated seed rule) := by
  constructor
  · intro x hx state c
    exact c.1 x hx
  · intro basis x r all state c
    exact c.2 basis x r (fun y hy => all y hy state c)

theorem generated_is_least {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (state : A → Prop)
    (c : Closed seed rule state) :
    ∀ x, Generated seed rule x → state x := by
  intro x hx
  exact hx state c

def MinimalClosed {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (state : A → Prop) : Prop :=
  Closed seed rule state ∧
  (∀ other : A → Prop, Closed seed rule other →
    (∀ x, other x → state x) → ∀ x, state x → other x)

theorem minimal_closed_iff_generated {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (state : A → Prop) :
    MinimalClosed seed rule state ↔
      (∀ x, state x ↔ Generated seed rule x) := by
  constructor
  · intro h x
    exact ⟨h.2 (Generated seed rule) (generated_closed seed rule)
      (generated_is_least seed rule state h.1) x,
      fun hx => hx state h.1⟩
  · intro h
    have c : Closed seed rule state := by
      constructor
      · intro x hx
        exact (h x).mpr ((generated_closed seed rule).1 x hx)
      · intro basis x r all
        apply (h x).mpr
        exact (generated_closed seed rule).2 basis x r
          (fun y hy => (h y).mp (all y hy))
    refine ⟨c,?_⟩
    intro other oc _ x hx
    exact ((h x).mp hx) other oc

-- Eliminate nonempty sets of facts whose every productive rule
-- requires another fact in that same set. This is weaker than
-- requiring well-foundedness of every possible causal edge.
def ExternalSupport {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (state : A → Prop) : Prop :=
  ∀ residual : A → Prop, (∃ x, residual x) →
    (∀ x, residual x → state x) →
    ∃ x, residual x ∧ (seed x ∨
      ∃ basis : A → Prop, rule basis x ∧
        (∀ y, basis y → state y ∧ ¬ residual y))

theorem external_support_iff_generated {A : Type} (seed : A → Prop)
    (rule : (A → Prop) → A → Prop) (state : A → Prop)
    (split : ∀ P : Prop, P ∨ ¬ P)
    (closed : Closed seed rule state) :
    ExternalSupport seed rule state ↔
      (∀ x, state x → Generated seed rule x) := by
  constructor
  · intro ext x hx
    cases split (Generated seed rule x) with
    | inl g => exact g
    | inr ng =>
      let residual : A → Prop := fun y => state y ∧ ¬ Generated seed rule y
      obtain ⟨z,hz,root⟩ := ext residual ⟨x,hx,ng⟩ (fun _ h => h.1)
      apply False.elim
      apply hz.2
      cases root with
      | inl base => exact (generated_closed seed rule).1 z base
      | inr derived =>
        obtain ⟨basis,r,all⟩ := derived
        apply (generated_closed seed rule).2 basis z r
        intro y hy
        cases split (Generated seed rule y) with
        | inl g => exact g
        | inr ngy => exact False.elim ((all y hy).2 ⟨(all y hy).1,ngy⟩)
  · intro gen residual existsResidual subsetState
    cases split (∃ x, residual x ∧ (seed x ∨
      ∃ basis : A → Prop, rule basis x ∧
        (∀ y, basis y → state y ∧ ¬ residual y))) with
    | inl found => exact found
    | inr none =>
      let smaller : A → Prop := fun y => state y ∧ ¬ residual y
      have c : Closed seed rule smaller := by
        constructor
        · intro y sy
          exact ⟨closed.1 y sy,fun ry => none ⟨y,ry,Or.inl sy⟩⟩
        · intro basis y r all
          exact ⟨closed.2 basis y r (fun z hz => (all z hz).1),
            fun ry => none ⟨y,ry,Or.inr ⟨basis,r,all⟩⟩⟩
      obtain ⟨y,ry⟩ := existsResidual
      exact False.elim (((gen y (subsetState y ry)) smaller c).2 ry)

theorem prior_invariance_from_external_support {A W : Type}
    (seed : A → Prop) (rule : (A → Prop) → A → Prop)
    (actual : W → A → Prop) (split : ∀ P : Prop, P ∨ ¬ P)
    (closed : ∀ w, Closed seed rule (actual w))
    (support : ∀ w, ExternalSupport seed rule (actual w)) :
    ∀ w v x, actual w x ↔ actual v x := by
  intro w v x
  exact ⟨fun hx => ((external_support_iff_generated seed rule (actual w)
    split (closed w)).mp (support w) x hx) (actual v) (closed v),
    fun hx => ((external_support_iff_generated seed rule (actual v)
    split (closed v)).mp (support v) x hx) (actual w) (closed w)⟩

-- Local sufficient support can exist without any generation from
-- the past. The empty realization is also closed under these rules.
def base (_ : Nat) : Prop := False
def stepRule (basis : Nat → Prop) (x : Nat) : Prop :=
  basis (x+1)

theorem empty_closed : Closed base stepRule (fun _ => False) := by
  exact ⟨fun _ h => h,fun basis x r all => all (x+1) r⟩

theorem full_closed : Closed base stepRule (fun _ => True) := by
  exact ⟨fun _ _ => True.intro,fun _ _ _ _ => True.intro⟩

theorem each_actual_fact_has_local_support :
    ∀ x : Nat, ∃ basis : Nat → Prop,
      stepRule basis x ∧ (∀ y, basis y → x < y) := by
  intro x
  refine ⟨fun y => y = x+1,rfl,?_⟩
  intro y h
  rw [h]
  exact Nat.lt_succ_self x

theorem full_realization_is_not_generated :
    ∀ x, ¬ Generated base stepRule x := by
  intro x h
  exact h (fun _ => False) empty_closed

-- The sufficient production of every event from the past is
-- compatible with redundant non-well-founded dependency edges.
def seedZero (x : Nat) : Prop := x = 0
def productiveRule (basis : Nat → Prop) (x : Nat) : Prop :=
  (basis 0 ∧ x ≠ 0) ∨ (basis (x+1) ∧ x ≠ 0)

theorem all_generated_with_redundant_regress :
    ∀ x, Generated seedZero productiveRule x := by
  intro x state c
  have zero : state 0 := c.1 0 rfl
  cases x with
  | zero => exact zero
  | succ n =>
    exact c.2 (fun y => y = 0) (Nat.succ n)
      (Or.inl ⟨rfl,fun e => Nat.noConfusion e⟩)
      (fun y hy => Eq.subst (motive := state) hy.symm zero)

def redundantRank (y x : Nat) : Prop :=
  x ≠ 0 ∧ (y = 0 ∨ y = x+1)

theorem redundant_rank_not_wellfounded : ¬ WellFounded redundantRank := by
  intro wf
  have no : ∀ x, x ≠ 0 → False := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro nx
      exact ih (Nat.succ x) ⟨nx,Or.inr rfl⟩ (fun e => Nat.noConfusion e)
  exact no 1 (fun e => Nat.noConfusion e)

end WaslFasl.CausalGenerationClosure

namespace WaslFasl.WaslFourAuthorRevision
open WaslFasl.MentalRelation

-- T18: the bare occurrence of the very same presentation and its causal
-- occurrence are shared by both endpoints. Role-specific designation is
-- retained separately; the theorem does not deny any complete mental law.
theorem bare_standing_and_causal_occurrence_insufficient
    {Act Term Respect : Type} (taking : Taking Act Term Respect)
    (caused : Prop) {a b : Term}
    (first : Endpoint taking .whatTo a)
    (second : Endpoint taking .whatBy b) (different : a ≠ b) :
    ¬ ∃ D : (Prop × Prop) → Term,
      ∀ role t, Endpoint taking role t → D (True, caused) = t := by
  rintro ⟨D, determines⟩
  exact different ((determines .whatTo a first).symm.trans
    (determines .whatBy b second))

-- Q16 30-37: a formed mental relation can have distinct, determinate
-- terms even when neither has an external instance.
theorem determinate_distinct_titles_without_instances :
    ∃ (taking : Taking Unit Bool Unit) (registry : Bool → Unit → Prop),
      Endpoint taking .whatTo false ∧ Endpoint taking .whatBy true ∧
      false ≠ true ∧ ¬ ExternallyInstantiated registry false ∧
      ¬ ExternallyInstantiated registry true := by
  refine ⟨⟨(), (), .connects false true⟩, fun _ _ => False,
    Occupies.whatTo false true, Occupies.whatBy false true, by decide, ?_, ?_⟩
  · exact fun ⟨_, h⟩ => h
  · exact fun ⟨_, h⟩ => h

theorem t18_revised_uniform_bare_determination_refuted (caused : Prop) :
    ¬ (∀ taking : Taking Unit Bool Unit,
      ∃ D : (Prop × Prop) → Bool,
        ∀ role t, Endpoint taking role t → D (True, caused) = t) := by
  intro uniform
  obtain ⟨taking, _, first, second, different, _, _⟩ :=
    determinate_distinct_titles_without_instances
  exact bare_standing_and_causal_occurrence_insufficient
    taking caused first second different (uniform taking)

-- The retained positive criterion is the particular role relation.
theorem fixed_mental_role_has_unique_endpoint
    {Act Term Respect : Type}
    {taking : Taking Act Term Respect} {role : Role} {a b : Term}
    (ha : Endpoint taking role a) (hb : Endpoint taking role b) :
    a = b := by
  cases taking with
  | mk act respect presentation =>
    change Occupies presentation role a at ha
    change Occupies presentation role b at hb
    cases ha <;> cases hb <;> rfl

-- T19: Q8 only denies the general implication from intentional
-- presentation to external fulfillment, not necessity for every item.
theorem t19_revised_intentional_presence_not_external_entailment :
    ¬ (∀ (taking : Taking Unit Unit Unit) (registry : Unit → Unit → Prop)
        (t : Unit), ActualInTaking taking t → ExternallyInstantiated registry t) := by
  intro necessary
  obtain ⟨taking, registry, _, actual, absent⟩ :=
    connection_compatible_with_external_absence
  exact absent (necessary taking registry () actual)

theorem t19_revised_same_subject_witness
    {Act Term Respect Entity : Type}
    {taking : Taking Act Term Respect} {role : Role} {term : Term}
    {registry : Term → Entity → Prop} (occupied : Endpoint taking role term)
    (absent : ¬ ExternallyInstantiated registry term) :
    ¬ (∀ t, ActualInTaking taking t → ExternallyInstantiated registry t) :=
  fun necessary => absent (necessary term (endpoint_realized_in_same_taking occupied))

-- Preserve the first three parts: no external claim is extracted from
-- mental presentation alone. A calibrated actual witness supplies its ground.
theorem calibrated_disclosure_retains_nonmental_ground
    {Witness : Type} (correct ground : Witness → Prop)
    (w : Witness) (verified : correct w) (calibrated : ∀ t, correct t → ground t) :
    ground w := calibrated w verified

end WaslFasl.WaslFourAuthorRevision

namespace WaslFasl.PreliminariesFoundationalNetwork
open WaslFasl.ChapterOneEarlyPropositions
open WaslFasl.PreliminariesTwoAudit

-- The exact selected source list of each actual warrant is retained,
-- including all joint premises, not merely one branch.
inductive FullWarrant {A : Type} (sources : A → List A) (right : A → Prop) : A → Prop where
  | origin {x} : right x → sources x = [] → FullWarrant sources right x
  | transfer {x} : right x → sources x ≠ [] →
      (∀ y, y ∈ sources x → FullWarrant sources right y) → FullWarrant sources right x

private def without {A : Type} [DecidableEq A] (x : A) : List A → List A
  | [] => []
  | y :: ys => if y = x then ys else y :: without x ys

private theorem without_smaller {A : Type} [DecidableEq A]
    {x : A} {pool : List A} (member : x ∈ pool) :
    (without x pool).length < pool.length := by
  induction pool with
  | nil => cases member
  | cons y ys ih =>
    by_cases same : y = x
    · rw [without, if_pos same]
      exact Nat.lt_succ_self _
    · rw [without, if_neg same]
      cases member with
      | head => exact False.elim (same rfl)
      | tail _ rest => exact Nat.succ_lt_succ (ih rest)

private theorem without_retains_distinct {A : Type} [DecidableEq A]
    {x y : A} {pool : List A} (different : y ≠ x) (member : y ∈ pool) :
    y ∈ without x pool := by
  induction pool with
  | nil => cases member
  | cons z zs ih =>
    by_cases same : z = x
    · rw [without, if_pos same]
      cases member with
      | head => exact False.elim (different same)
      | tail _ rest => exact rest
    · rw [without, if_neg same]
      cases member with
      | head => exact List.Mem.head _
      | tail _ rest => exact List.Mem.tail _ (ih rest)

-- Qabli 2, M8, 12-14. Finite coverage and absence of a return path
-- provide the induction measure. No rank or global leastness is assumed.
theorem finite_acyclic_full_actual_warrant {A : Type} [DecidableEq A]
    (sources : A → List A) (right : A → Prop)
    (acyclic : ∀ x, ¬ SupportPath (fun a b => b ∈ sources a) x x)
    (sourceRight : ∀ x y, y ∈ sources x → right x → right y)
    (pool : List A) {x : A}
    (coverage : ∀ y, (x = y ∨ SupportPath (fun a b => b ∈ sources a) x y) → y ∈ pool)
    (actual : right x) :
    FullWarrant sources right x := by
  suffices claim : ∀ n (remaining : List A) (current : A),
      remaining.length = n →
      (∀ y, (current = y ∨ SupportPath (fun a b => b ∈ sources a) current y) →
        y ∈ remaining) →
      right current → FullWarrant sources right current by
    exact claim pool.length pool x rfl coverage actual
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro remaining current size covers holds
    cases listing : sources current with
    | nil => exact .origin holds listing
    | cons first rest =>
      refine .transfer holds (fun empty => List.noConfusion (listing.symm.trans empty)) ?_
      intro child edge
      have shorter : (without current remaining).length < n :=
        size ▸ without_smaller (covers current (Or.inl rfl))
      have childCoverage : ∀ y,
          (child = y ∨ SupportPath (fun a b => b ∈ sources a) child y) →
          y ∈ without current remaining := by
        intro y reach
        have path : SupportPath (fun a b => b ∈ sources a) current y := by
          cases reach with
          | inl same => subst y; exact .direct edge
          | inr onward => exact .extend edge onward
        have different : y ≠ current := by
          intro same
          subst y
          exact acyclic current path
        exact without_retains_distinct different (covers y (Or.inr path))
      exact ih _ shorter _ child rfl childCoverage (sourceRight current child edge holds)

-- The full tree supplies its conclusion in every field preserving the
-- actual nontransferred rights and the same complete transfer rules.
theorem full_warrant_in_every_preserving_field {A : Type}
    {sources : A → List A} {right field : A → Prop}
    (origins : ∀ x, right x → sources x = [] → field x)
    (closed : ∀ x, sources x ≠ [] → (∀ y, y ∈ sources x → field y) → field x)
    {x : A} (proof : FullWarrant sources right x) : field x := by
  induction proof with
  | origin actual empty => exact origins _ actual empty
  | transfer actual nonempty _ inherited => exact closed _ nonempty inherited

theorem full_warrant_reaches_origin {A : Type}
    {sources : A → List A} {right : A → Prop}
    {x : A} (proof : FullWarrant sources right x) :
    ∃ a, right a ∧ sources a = [] ∧ Reaches (fun s t => s ∈ sources t) a x := by
  induction proof with
  | origin actual empty => exact ⟨_, actual, empty, .same⟩
  | @transfer current actual nonempty _ inherited =>
    cases listing : sources current with
    | nil => exact False.elim (nonempty listing)
    | cons first rest =>
      have member : first ∈ sources current := by
        rw [listing]
        exact List.mem_cons_self
      obtain ⟨a, holds, empty, path⟩ := inherited first member
      exact ⟨a, holds, empty, .along path member⟩

-- Qabli 3, 2791, 2816: the original material lies inside the complete
-- actual footprint, not merely in a separately postulated field.
theorem full_warrant_origin_inside_footprint {A : Type}
    {sources : A → List A} {right complete : A → Prop}
    (retains : ∀ x y, complete x → y ∈ sources x → complete y)
    {x : A} (inside : complete x) (proof : FullWarrant sources right x) :
    ∃ a, right a ∧ sources a = [] ∧ complete a ∧
      Reaches (fun s t => s ∈ sources t) a x := by
  obtain ⟨a, holds, empty, path⟩ := full_warrant_reaches_origin proof
  have inherited : ∀ {p q : A}, Reaches (fun s t => s ∈ sources t) p q →
      complete q → complete p := by
    intro p q chain
    induction chain with
    | same => exact id
    | along _ edge ih => exact fun last => ih (retains _ _ last edge)
  exact ⟨a, holds, empty, inherited path inside, path⟩

theorem finite_network_proves_foundational_closure {A : Type} [DecidableEq A]
    (sources : A → List A) (right complete : A → Prop)
    (acyclic : ∀ x, ¬ SupportPath (fun a b => b ∈ sources a) x x)
    (sourceRight : ∀ x y, y ∈ sources x → right x → right y)
    (retains : ∀ x y, complete x → y ∈ sources x → complete y)
    (pool : List A) {x : A}
    (coverage : ∀ y, (x = y ∨ SupportPath (fun a b => b ∈ sources a) x y) → y ∈ pool)
    (actual : right x) (inside : complete x) :
    ∃ a, right a ∧ sources a = [] ∧ complete a ∧
      Reaches (fun s t => s ∈ sources t) a x :=
  full_warrant_origin_inside_footprint retains inside
    (finite_acyclic_full_actual_warrant sources right acyclic sourceRight pool coverage actual)

end WaslFasl.PreliminariesFoundationalNetwork

namespace WaslFasl.ArityAndErasureAudit

-- Qabli 1, M18: allow earlier names to occur in each proof of material.
-- All such names can be eliminated simultaneously without assuming their
-- individual translations directly in the original language.
inductive RankedNamedProof {Claim Rule Name : Type}
    (base : Claim → Prop) (premise : Rule → Claim → Prop)
    (result : Rule → Claim) (material : Name → Claim)
    (rank : Name → Nat) (bound : Nat) : Claim → Prop where
  | given {c} : base c → RankedNamedProof base premise result material rank bound c
  | inferred (r : Rule) :
      (∀ c, premise r c → RankedNamedProof base premise result material rank bound c) →
      RankedNamedProof base premise result material rank bound (result r)
  | named (n : Name) : rank n < bound →
      RankedNamedProof base premise result material rank bound (material n)

theorem erase_ranked_names_from_all_layers {Claim Rule Name : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {material : Name → Claim} {rank : Name → Nat}
    (established : ∀ n, RankedNamedProof base premise result material rank (rank n) (material n)) :
    ∀ bound c, RankedNamedProof base premise result material rank bound c →
      PriorProof base premise result c := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound previous =>
    intro c proof
    induction proof with
    | given h => exact .given h
    | inferred rule _ inherited => exact .inferred rule inherited
    | named n earlier => exact previous (rank n) earlier (material n) (established n)

end WaslFasl.ArityAndErasureAudit

namespace WaslFasl.PreliminariesZeroAudit

/-- The four determination fields can all be inhabited and the status
law can discriminate cases while its value for each fixed case is
invariant across every stage. This strengthens the T2 audit without
denying any of the four determination fields. -/
def FrozenFull : System :=
  { JointOnly with
    status := fun _ subject => JointOnly.status .later subject
    transfer := fun _ _ => some .forbids }

theorem four_determinations_with_no_same_case_status_variation :
    DeterminateContent FrozenFull ∧
    DeterminateAdmission FrozenFull ∧
    DeterminateStatus FrozenFull ∧
    DeterminateTransfer FrozenFull ∧
    FrozenFull.status .later .source ≠ FrozenFull.status .later .excluded ∧
    ¬ (∃ (subject : Case) (first second : Stage),
      FrozenFull.status first subject ≠ FrozenFull.status second subject) := by
  refine ⟨strong_local_determinations_without_transfer.1,
    Or.inl ⟨.source, true, rfl⟩,
    ⟨.initial, .source, .fixed, rfl⟩,
    ⟨[.source], .target, .forbids, rfl⟩, ?_, ?_⟩
  · change Status.fixed ≠ Status.rejected
    decide
  · rintro ⟨_, _, _, differs⟩
    exact differs rfl

/-- A same-case change follows from two stages of that very case with
different determinate statuses, preserving its content (which is a
function of the case, not the stage). -/
theorem stage_variation_preserves_case_content (s : System)
    (subject : Case) (first second : Stage)
    (varies : s.status first subject ≠ s.status second subject) :
    ∃ (before after : Stage), s.content subject = s.content subject ∧
      s.status before subject ≠ s.status after subject :=
  ⟨first, second, rfl, varies⟩

/-- A complete derivation of a nonoriginal right actually supplies a
transfer ruling. Conversely, silence makes every derivable right
original, not just the two selected witnesses of the earlier audit. -/
theorem silent_transfer_derivations_iff_original
    {s : System} {direct : Case → Prop}
    (silent : ¬ DeterminateTransfer s) (subject : Case) :
    Entitlement s direct subject ↔ direct subject := by
  constructor
  · intro acquired
    cases acquired with
    | original ground => exact ground
    | transferred _ _ ruling =>
      exact False.elim (silent ⟨_, _, .permits, ruling⟩)
  · exact Entitlement.original

theorem completed_rights_without_any_transfer_ruling :
    ∃ direct : Case → Prop,
      JointReliance JointOnly ∧ DeterminateAdmission JointOnly ∧
      (∀ subject, Entitlement JointOnly direct subject ↔
        (JointOnly.status .later subject = .fixed ∧
          JointOnly.ownAdmission subject = some true)) ∧
      ¬ DeterminateTransfer JointOnly := by
  let direct : Case → Prop := fun subject =>
    JointOnly.status .later subject = .fixed ∧
      JointOnly.ownAdmission subject = some true
  have localFacts := strong_local_determinations_without_transfer
  have silent := localFacts.2.2.2.2.2
  exact ⟨direct, localFacts.2.2.2.1, localFacts.2.2.2.2.1,
    fun subject => silent_transfer_derivations_iff_original
      (s := JointOnly) (direct := direct) silent subject, silent⟩

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

-- Directed gating of the later assessment by the earlier assessment.
-- This is a rule of status, not a rule granting the earlier case's right
-- to the later one.
def statusGate : Status → Status
  | .fixed => .fixed
  | _ => .suspended

def DirectedLocal : System :=
  { JointOnly with
    status := fun stage subject =>
      match subject with
      | .target => statusGate (JointOnly.status stage .source)
      | other => JointOnly.status stage other }

theorem directed_status_gate_with_original_entitlements :
    DeterminateContent DirectedLocal ∧
    DeterminateAdmission DirectedLocal ∧
    (∀ stage, DirectedLocal.status stage .target =
      statusGate (DirectedLocal.status stage .source)) ∧
    DirectedLocal.status .initial .source ≠ DirectedLocal.status .later .source ∧
    DirectedLocal.status .initial .target ≠ DirectedLocal.status .later .target ∧
    (∃ direct : Case → Prop,
      direct .source ∧ direct .target ∧
      (∀ subject, Entitlement DirectedLocal direct subject ↔ direct subject)) ∧
    ¬ DeterminateTransfer DirectedLocal := by
  have silent : ¬ DeterminateTransfer DirectedLocal := by
    rintro ⟨premises, later, ruling, assigned⟩
    exact nomatch assigned
  let direct : Case → Prop := fun subject =>
    DirectedLocal.status .later subject = .fixed ∧
      DirectedLocal.ownAdmission subject = some true
  refine ⟨by unfold DeterminateContent; decide,
    Or.inl ⟨.source, true, rfl⟩, fun _ => rfl, ?_, ?_,
    ⟨direct, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩, silent⟩
  · change Status.suspended ≠ Status.fixed
    decide
  · change Status.suspended ≠ Status.fixed
    decide
  · intro subject
    exact silent_transfer_derivations_iff_original
      (s := DirectedLocal) (direct := direct) silent subject

-- Q0.4: use as an authorized premise entails eligibility in the same
-- respect. If the use grants a right, the transition is witnessed too.
-- The two hypotheses distinguish the actual internal judgments; an
-- external logical validity does not assign either judgment to s.
theorem authorized_premise_use_and_warrant_yield_both
    {s : System} {earlier later : Case} {remaining : List Case}
    (admitted : s.jointAdmission (earlier :: remaining) = some true)
    (grant : s.transfer (earlier :: remaining) later = some .permits) :
    DeterminateAdmission s ∧ DeterminateTransfer s :=
  ⟨joint_eligibility_witnesses_admission admitted,
    ⟨earlier :: remaining, later, .permits, grant⟩⟩

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

-- A completion adds only negative judgments to undecided entries.
-- It does not identify original silence with an original prohibition.
def completeDeterminations (s : System) : System :=
  { s with
    ownAdmission := fun c => some ((s.ownAdmission c).getD false)
    jointAdmission := fun ps => some ((s.jointAdmission ps).getD false)
    transfer := fun ps c => some ((s.transfer ps c).getD .forbids) }

theorem completion_preserves_positive_transfer (s : System)
    (ps : List Case) (c : Case) :
    (completeDeterminations s).transfer ps c = some .permits ↔
      s.transfer ps c = some .permits := by
  change some ((s.transfer ps c).getD .forbids) = some .permits ↔
    s.transfer ps c = some .permits
  cases s.transfer ps c with
  | none =>
    constructor <;> intro h <;> cases h
  | some v => exact Iff.rfl

theorem completion_preserves_positive_admission (s : System) (c : Case) :
    (completeDeterminations s).ownAdmission c = some true ↔
      s.ownAdmission c = some true := by
  change some ((s.ownAdmission c).getD false) = some true ↔
    s.ownAdmission c = some true
  cases s.ownAdmission c with
  | none => constructor <;> intro h <;> cases h
  | some v => exact Iff.rfl

theorem completion_preserves_positive_joint_admission (s : System) (ps : List Case) :
    (completeDeterminations s).jointAdmission ps = some true ↔
      s.jointAdmission ps = some true := by
  change some ((s.jointAdmission ps).getD false) = some true ↔
    s.jointAdmission ps = some true
  cases s.jointAdmission ps with
  | none => constructor <;> intro h <;> cases h
  | some v => exact Iff.rfl

theorem entitlement_transport_under_preserved_permissions
    {s t : System} {direct : Case → Prop}
    (preserve : ∀ ps c, s.transfer ps c = some .permits →
      t.transfer ps c = some .permits) {c : Case}
    (proof : Entitlement s direct c) : Entitlement t direct c := by
  induction proof with
  | original ground => exact .original ground
  | transferred _ _ ruling ihFirst ihRemaining =>
    exact .transferred ihFirst ihRemaining (preserve _ _ ruling)

theorem conservative_completion_preserves_all_derived_rights (s : System)
    (direct : Case → Prop) (c : Case) :
    Entitlement (completeDeterminations s) direct c ↔ Entitlement s direct c := by
  constructor
  · exact entitlement_transport_under_preserved_permissions
      (fun ps t h => (completion_preserves_positive_transfer s ps t).mp h)
  · exact entitlement_transport_under_preserved_permissions
      (fun ps t h => (completion_preserves_positive_transfer s ps t).mpr h)

theorem conservative_completion_has_all_four_determinations (s : System)
    (semantic : DeterminateContent s) :
    DeterminateContent (completeDeterminations s) ∧
      DeterminateAdmission (completeDeterminations s) ∧
      DeterminateStatus (completeDeterminations s) ∧
      DeterminateTransfer (completeDeterminations s) ∧
      (completeDeterminations s).content = s.content ∧
      (completeDeterminations s).status = s.status := by
  exact ⟨semantic, Or.inl ⟨.source, _, rfl⟩,
    ⟨.initial, .source, _, rfl⟩, ⟨[.source], .target, _, rfl⟩, rfl, rfl⟩

theorem completion_is_extension_not_proof_of_original_transfer :
    DeterminateTransfer (completeDeterminations JointOnly) ∧
      ¬ DeterminateTransfer JointOnly ∧
      (∀ direct c, Entitlement (completeDeterminations JointOnly) direct c ↔
        Entitlement JointOnly direct c) := by
  exact ⟨⟨[.source], .target, .forbids, rfl⟩,
    strong_local_determinations_without_transfer.2.2.2.2.2,
    conservative_completion_preserves_all_derived_rights JointOnly⟩

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

def oppositeAssessment : Status → Status
  | .fixed => .rejected
  | .rejected => .fixed
  | .suspended => .fixed

theorem assessment_has_distinct_alternative (v : Status) :
    v ≠ oppositeAssessment v := by
  cases v <;> decide

-- The extra coordinate is an added evaluation context. The original
-- contexts are embedded at false; it is not a change inside the old domain.
def extendedAssessment (s : System) (stage : Stage) (context : Bool)
    (subject : Case) : Status :=
  if context then oppositeAssessment (s.status stage subject)
  else s.status stage subject

theorem completion_preserves_assigned_admission (s : System)
    (c : Case) (v : Bool) (h : s.ownAdmission c = some v) :
    (completeDeterminations s).ownAdmission c = some v := by
  change some ((s.ownAdmission c).getD false) = some v
  rw [h] <;> rfl

theorem completion_preserves_assigned_joint_admission (s : System)
    (ps : List Case) (v : Bool) (h : s.jointAdmission ps = some v) :
    (completeDeterminations s).jointAdmission ps = some v := by
  change some ((s.jointAdmission ps).getD false) = some v
  rw [h] <;> rfl

theorem completion_preserves_assigned_transfer (s : System)
    (ps : List Case) (c : Case) (v : Ruling)
    (h : s.transfer ps c = some v) :
    (completeDeterminations s).transfer ps c = some v := by
  change some ((s.transfer ps c).getD .forbids) = some v
  rw [h] <;> rfl

theorem conservative_extension_all_four_and_alternative_contexts
    (s : System) (semantic : DeterminateContent s) :
    DeterminateContent (completeDeterminations s) ∧
    DeterminateAdmission (completeDeterminations s) ∧
    DeterminateStatus (completeDeterminations s) ∧
    DeterminateTransfer (completeDeterminations s) ∧
    (∀ stage subject, extendedAssessment (completeDeterminations s) stage false subject =
      s.status stage subject) ∧
    (∀ stage subject, extendedAssessment (completeDeterminations s) stage false subject ≠
      extendedAssessment (completeDeterminations s) stage true subject) ∧
    (completeDeterminations s).content = s.content ∧
    (∀ direct subject, Entitlement (completeDeterminations s) direct subject ↔
      Entitlement s direct subject) := by
  obtain ⟨d, i, t, w, content, _⟩ :=
    conservative_completion_has_all_four_determinations s semantic
  refine ⟨d, i, t, w, fun _ _ => rfl, ?_, content,
    conservative_completion_preserves_all_derived_rights s⟩
  intro stage subject
  exact assessment_has_distinct_alternative (s.status stage subject)

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

-- An assignment in the native partial law is characterized by agreement
-- between two distinct defaults. This is a reconstruction criterion,
-- not an assumption of completeness of the original law.
theorem native_assignment_iff_two_defaults {A : Type}
    (entry : Option A) (first second value : A) (distinct : first ≠ second) :
    entry = some value ↔
      (some (entry.getD first) = some value ∧
       some (entry.getD second) = some value) := by
  cases entry with
  | none =>
    constructor
    · intro h
      cases h
    · rintro ⟨h₁, h₂⟩
      have e₁ : first = value := Option.some.inj h₁
      have e₂ : second = value := Option.some.inj h₂
      exact False.elim (distinct (e₁.trans e₂.symm))
  | some a =>
    constructor
    · intro h
      exact ⟨h, h⟩
    · exact And.left

def fillNativeTransfer (s : System) (fallback : Ruling) : System :=
  { s with transfer := fun ps c => some ((s.transfer ps c).getD fallback) }

theorem negative_default_preserves_permissions (s : System)
    (fallback : Ruling) (negative : fallback ≠ .permits)
    (ps : List Case) (c : Case) :
    (fillNativeTransfer s fallback).transfer ps c = some .permits ↔
      s.transfer ps c = some .permits := by
  change some ((s.transfer ps c).getD fallback) = some .permits ↔
    s.transfer ps c = some .permits
  cases s.transfer ps c with
  | none =>
    constructor
    · intro h
      exact False.elim (negative (Option.some.inj h))
    · intro h
      cases h
  | some v => exact Iff.rfl

theorem negative_default_preserves_derived_rights (s : System)
    (fallback : Ruling) (negative : fallback ≠ .permits)
    (direct : Case → Prop) (c : Case) :
    Entitlement (fillNativeTransfer s fallback) direct c ↔ Entitlement s direct c := by
  constructor
  · exact entitlement_transport_under_preserved_permissions
      (fun ps t h => (negative_default_preserves_permissions s fallback negative ps t).mp h)
  · exact entitlement_transport_under_preserved_permissions
      (fun ps t h => (negative_default_preserves_permissions s fallback negative ps t).mpr h)

theorem native_transfer_iff_two_rights_preserving_readings
    (s : System) (ps : List Case) (c : Case) (v : Ruling) :
    s.transfer ps c = some v ↔
      ((fillNativeTransfer s .forbids).transfer ps c = some v ∧
       (fillNativeTransfer s .suspends).transfer ps c = some v) :=
  native_assignment_iff_two_defaults (s.transfer ps c) .forbids .suspends v
    (fun h => nomatch h)

theorem two_readings_preserve_every_derived_right (s : System) :
    ∀ direct c,
      (Entitlement (fillNativeTransfer s .forbids) direct c ↔ Entitlement s direct c) ∧
      (Entitlement (fillNativeTransfer s .suspends) direct c ↔ Entitlement s direct c) :=
  fun direct c =>
    ⟨negative_default_preserves_derived_rights s .forbids (fun h => nomatch h) direct c,
     negative_default_preserves_derived_rights s .suspends (fun h => nomatch h) direct c⟩

-- A native assignment in T5 is equally characterized by invariance of
-- the individual entry under the two distinct defaults. These two
-- admission completions preserve assigned values, not all permissions.
theorem native_admission_iff_two_readings (s : System) (c : Case) (v : Bool) :
    s.ownAdmission c = some v ↔
      (some ((s.ownAdmission c).getD false) = some v ∧
       some ((s.ownAdmission c).getD true) = some v) :=
  native_assignment_iff_two_defaults (s.ownAdmission c) false true v (fun h => nomatch h)

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

-- A single internal evidential law: unavailable evidence suspends judgment;
-- available evidence distinguishes true and false contents.
def truthOfCase : Case → Prop := fun c => c ≠ .excluded

def internalEvidenceStatus : Stage → Case → Status
  | .initial, _ => .suspended
  | .later, .excluded => .rejected
  | .later, _ => .fixed

def EvidentialDirect : System :=
  { JointOnly with status := internalEvidenceStatus }

def EvidentialTransfer : System :=
  { EvidentialDirect with
    transfer := fun ps c =>
      match c with
      | .target => if ps == [.source] then some .permits else none
      | _ => none }

def directEvidence (stage : Stage) (c : Case) : Prop :=
  internalEvidenceStatus stage c = .fixed

theorem direct_evidence_is_factive (stage : Stage) (c : Case) :
    directEvidence stage c → truthOfCase c := by
  intro evidence opposite
  cases opposite
  cases stage <;> exact nomatch evidence

theorem every_case_varies_under_same_evidential_law (c : Case) :
    EvidentialDirect.status .initial c ≠ EvidentialDirect.status .later c := by
  cases c <;> decide

-- General sufficiency of a genuinely internal source law: if an internal
-- policy assigns a decision to each candidate source, a judgment of
-- ineligibility of a transferred source is a negative transfer ruling.
-- Here the source-law bridge must be justified by the actual internal law.
theorem native_source_refusal_yields_transfer {s : System}
    (sourceAllowed : List Case → Case → Bool)
    (law : ∀ ps c, sourceAllowed ps c = false →
      s.transfer ps c = some .forbids)
    (ps : List Case) (c : Case)
    (refused : sourceAllowed ps c = false) :
    DeterminateTransfer s :=
  ⟨ps, c, .forbids, law ps c refused⟩

-- On these two internal policies the actual entitlements coincide,
-- including at the stage of universal suspension. The positive policy
-- permits a genuine distinct-source inference but adds no new right.
theorem evidential_transfer_adds_no_right (stage : Stage) {c : Case}
    (proof : Entitlement EvidentialTransfer (directEvidence stage) c) :
    directEvidence stage c := by
  induction proof with
  | original ground => exact ground
  | @transferred earlier remaining later _ _ grant ihFirst _ =>
    cases stage with
    | initial => exact nomatch ihFirst
    | later =>
      cases later with
      | source => rfl
      | target => rfl
      | alternative => rfl
      | excluded => exact nomatch grant

theorem evidential_policies_agree_on_all_actual_rights (stage : Stage) (c : Case) :
    Entitlement EvidentialTransfer (directEvidence stage) c ↔
      Entitlement EvidentialDirect (directEvidence stage) c := by
  have silent : ¬ DeterminateTransfer EvidentialDirect := by
    rintro ⟨_, _, _, ruling⟩
    exact nomatch ruling
  constructor
  · intro acquired
    exact .original (evidential_transfer_adds_no_right stage acquired)
  · intro acquired
    exact .original ((silent_transfer_derivations_iff_original silent c).mp acquired)

theorem factive_direct_and_transferred_systems_agree :
    DeterminateContent EvidentialDirect ∧
    DeterminateAdmission EvidentialDirect ∧
    JointReliance EvidentialDirect ∧
    (∀ c, EvidentialDirect.status .initial c ≠ EvidentialDirect.status .later c) ∧
    (∀ stage c, Entitlement EvidentialDirect (directEvidence stage) c →
      truthOfCase c) ∧
    (∀ stage c, Entitlement EvidentialTransfer (directEvidence stage) c →
      truthOfCase c) ∧
    (∀ stage c, Entitlement EvidentialTransfer (directEvidence stage) c ↔
      Entitlement EvidentialDirect (directEvidence stage) c) ∧
    EvidentialTransfer.content = EvidentialDirect.content ∧
    EvidentialTransfer.status = EvidentialDirect.status ∧
    EvidentialTransfer.ownAdmission = EvidentialDirect.ownAdmission ∧
    EvidentialTransfer.jointAdmission = EvidentialDirect.jointAdmission ∧
    EvidentialTransfer.transfer [.source] .target = some .permits ∧
    ¬ DeterminateTransfer EvidentialDirect := by
  have silent : ¬ DeterminateTransfer EvidentialDirect := by
    rintro ⟨_, _, _, ruling⟩
    exact nomatch ruling
  refine ⟨by unfold DeterminateContent; decide,
    Or.inl ⟨.source, true, rfl⟩,
    strong_local_determinations_without_transfer.2.2.2.1,
    every_case_varies_under_same_evidential_law,
    ?_, ?_, evidential_policies_agree_on_all_actual_rights,
    rfl, rfl, rfl, rfl, rfl, silent⟩
  · intro stage c acquired
    exact direct_evidence_is_factive stage c
      ((silent_transfer_derivations_iff_original silent c).mp acquired)
  · intro stage c acquired
    exact direct_evidence_is_factive stage c
      (evidential_transfer_adds_no_right stage acquired)

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

/-- A necessary condition for a source to grant a right consistently
with the system's own criterion across its existing evaluation contexts.
No transfer ruling is assumed in the definition. -/
def SourceCompatibleWithCriterion (criterion : Stage → Case → Prop)
    (earlier : Case) (remaining : List Case) (later : Case) : Prop :=
  ∀ stage, criterion stage earlier →
    (∀ p, p ∈ remaining → criterion stage p) → criterion stage later

theorem permitted_transfer_respects_internal_criterion
    {s : System} {criterion : Stage → Case → Prop}
    (sound : ∀ stage c, Entitlement s (criterion stage) c → criterion stage c)
    {earlier later : Case} {remaining : List Case}
    (grant : s.transfer (earlier :: remaining) later = some .permits) :
    SourceCompatibleWithCriterion criterion earlier remaining later := by
  intro stage first rest
  exact sound stage later
    (.transferred (.original first) (fun p member => .original (rest p member)) grant)

theorem internal_criterion_refutes_source_sufficiency
    {criterion : Stage → Case → Prop} {earlier later : Case}
    {remaining : List Case} (stage : Stage)
    (first : criterion stage earlier)
    (rest : ∀ p, p ∈ remaining → criterion stage p)
    (denied : ¬ criterion stage later) :
    ¬ SourceCompatibleWithCriterion criterion earlier remaining later :=
  fun sufficient => denied (sufficient stage first rest)

theorem negative_source_condition_excludes_a_grant
    {s : System} {criterion : Stage → Case → Prop}
    (sound : ∀ stage c, Entitlement s (criterion stage) c → criterion stage c)
    {earlier later : Case} {remaining : List Case}
    (failure : ¬ SourceCompatibleWithCriterion criterion earlier remaining later) :
    s.transfer (earlier :: remaining) later ≠ some .permits :=
  fun grant => failure (permitted_transfer_respects_internal_criterion sound grant)

theorem direct_evidence_refuses_source_to_excluded :
    ¬ SourceCompatibleWithCriterion directEvidence .source [] .excluded := by
  apply internal_criterion_refutes_source_sufficiency .later
  · rfl
  · intro p member
    exact nomatch member
  · intro h
    exact nomatch h

/-- The earlier partial-table countermodel does have a semantic limit on
source sufficiency derived from the internal evidential law itself.
This is distinct from assigning a new entry in its partial table. -/
theorem semantic_source_limit_with_native_transfer_table_silence :
    ¬ SourceCompatibleWithCriterion directEvidence .source [] .excluded ∧
    ¬ DeterminateTransfer EvidentialDirect ∧
    (∀ s : System,
      (∀ stage c, Entitlement s (directEvidence stage) c → directEvidence stage c) →
      s.transfer [.source] .excluded ≠ some .permits) := by
  refine ⟨direct_evidence_refuses_source_to_excluded, ?_, ?_⟩
  · rintro ⟨_, _, _, ruling⟩
    exact nomatch ruling
  · intro s sound
    exact negative_source_condition_excludes_a_grant sound
      direct_evidence_refuses_source_to_excluded

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

/-- When the native grounds are uniform across subjects, the complete
positive derivability relation does not depend on any transfer policy.
This is a general induction, not a finite search over transfer tables. -/
theorem uniform_original_grounds_make_all_transfer_policies_conservative
    (s : System) (P : Prop) (c : Case) :
    Entitlement s (fun _ => P) c ↔ P := by
  constructor
  · intro acquired
    induction acquired with
    | original ground => exact ground
    | transferred _ _ _ ihFirst _ => exact ihFirst
  · intro ground
    exact Entitlement.original (s := s) (direct := fun _ => P) (subject := c) ground

def synchronizedGround (stage : Stage) (_ : Case) : Prop :=
  match stage with
  | .initial => False
  | .later => True

theorem uniform_source_compatibility (earlier : Case) (remaining : List Case)
    (later : Case) :
    SourceCompatibleWithCriterion synchronizedGround earlier remaining later :=
  fun _ first _ => first

def SynchronizedDirect : System :=
  { JointOnly with
    status := fun stage _ =>
      match stage with
      | .initial => .suspended
      | .later => .fixed
    ownAdmission := fun _ => some true }

def SynchronizedGrant : System :=
  { SynchronizedDirect with transfer := EvidentialTransfer.transfer }

theorem synchronized_status_changes_for_every_case (c : Case) :
    SynchronizedDirect.status .initial c ≠ SynchronizedDirect.status .later c :=
  fun h => nomatch h

theorem synchronized_criterion_is_exact_for_every_policy
    (s : System) (stage : Stage) (c : Case) :
    Entitlement s (synchronizedGround stage) c ↔ synchronizedGround stage c := by
  cases stage with
  | initial =>
    exact uniform_original_grounds_make_all_transfer_policies_conservative s False c
  | later =>
    exact uniform_original_grounds_make_all_transfer_policies_conservative s True c

theorem synchronized_policies_have_same_rights_and_different_transfer :
    DeterminateContent SynchronizedDirect ∧
    DeterminateAdmission SynchronizedDirect ∧
    (∀ c, SynchronizedDirect.status .initial c ≠ SynchronizedDirect.status .later c) ∧
    (∀ earlier remaining later,
      SourceCompatibleWithCriterion synchronizedGround earlier remaining later) ∧
    (∀ stage c, Entitlement SynchronizedDirect (synchronizedGround stage) c ↔
      Entitlement SynchronizedGrant (synchronizedGround stage) c) ∧
    SynchronizedDirect.content = SynchronizedGrant.content ∧
    SynchronizedDirect.status = SynchronizedGrant.status ∧
    SynchronizedDirect.ownAdmission = SynchronizedGrant.ownAdmission ∧
    SynchronizedDirect.jointAdmission = SynchronizedGrant.jointAdmission ∧
    ¬ DeterminateTransfer SynchronizedDirect ∧
    SynchronizedGrant.transfer [.source] .target = some .permits := by
  refine ⟨by unfold DeterminateContent; decide,
    Or.inl ⟨.source, true, rfl⟩,
    synchronized_status_changes_for_every_case, uniform_source_compatibility,
    ?_, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · intro stage c
    exact (synchronized_criterion_is_exact_for_every_policy SynchronizedDirect stage c).trans
      (synchronized_criterion_is_exact_for_every_policy SynchronizedGrant stage c).symm
  · rintro ⟨_, _, _, ruling⟩
    exact nomatch ruling

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroAudit

/-- The proposed N' separates recognized sources from their authorization.
The first condition is purely about the sources that have been recognized. -/
def RecognizedSource (s : System) (ps : List Case) (c : Case) : Prop :=
  s.transfer ps c = some .permits

def SourcesHaveNativeGrant (s : System) : Prop :=
  ∀ ps c, RecognizedSource s ps c → s.transfer ps c = some .permits

/-- A genuinely exhaustive source statute also rules on every ungranted
source; an explicit refusal or suspension may be represented. -/
def NativeSourceExhaustion (s : System) : Prop :=
  ∀ ps c, ¬ RecognizedSource s ps c →
    s.transfer ps c = some .forbids ∨ s.transfer ps c = some .suspends

theorem exhaustive_source_statute_yields_native_transfer (s : System)
    (exhaustive : NativeSourceExhaustion s) :
    DeterminateTransfer s := by
  cases h : s.transfer [.source] .target with
  | some ruling => exact ⟨[.source], .target, ruling, h⟩
  | none =>
    have ungranted : ¬ RecognizedSource s [.source] .target := by
      intro recognized
      change s.transfer [.source] .target = some .permits at recognized
      rw [h] at recognized
      exact nomatch recognized
    rcases exhaustive [.source] .target ungranted with blocked | suspended
    · exact ⟨[.source], .target, .forbids, blocked⟩
    · exact ⟨[.source], .target, .suspends, suspended⟩

theorem recognized_sources_have_native_grant (s : System) :
    SourcesHaveNativeGrant s :=
  fun _ _ recognized => recognized

theorem source_grant_exhaustiveness_is_not_native_exhaustion :
    SourcesHaveNativeGrant JointOnly ∧
    DeterminateAdmission JointOnly ∧ JointReliance JointOnly ∧
    ¬ NativeSourceExhaustion JointOnly ∧ ¬ DeterminateTransfer JointOnly := by
  have silent := strong_local_determinations_without_transfer
  refine ⟨recognized_sources_have_native_grant JointOnly,
    silent.2.2.2.2.1, silent.2.2.2.1, ?_, silent.2.2.2.2.2⟩
  intro exhaustive
  exact silent.2.2.2.2.2
    (exhaustive_source_statute_yields_native_transfer JointOnly exhaustive)

end WaslFasl.PreliminariesZeroAudit

namespace WaslFasl.PreliminariesZeroGenerativeAudit

inductive Case where
  | alpha | beta | gamma
  deriving DecidableEq

inductive Assessment where
  | accepted | suspended
  deriving DecidableEq

inductive Ruling where
  | permits | forbids | suspends | graded (n : Nat)
  deriving DecidableEq

def content (c : Case) : Bool :=
  match c with
  | .alpha => true
  | .beta => false
  | .gamma => false

def individuallyAdmitted (_c : Case) : Bool := true

/-- A law on joint original evidence bundles AB and AC. -/
def jointAllowed (policy : Bool) (cs : List Case) : Bool :=
  if cs == [.alpha, .beta] then policy
  else if cs == [.alpha, .gamma] then !policy
  else true

/-- Availability of the AB evidence bundle is a context, not an earlier
accepted judgment. The law really governs its entry into the assessment. -/
def directCriterion (policy available : Bool) (_c : Case) : Bool :=
  available && jointAllowed policy [.alpha, .beta]

/-- Earlier acceptance is an independent input; original assessment uses
the admitted evidence bundle, not an earlier judgment's accepted status. -/
def assessment (policy available : Bool) (_earlier : Case → Bool)
    (c : Case) : Assessment :=
  if directCriterion policy available c then .accepted else .suspended

def transfer (_ps : List Case) (_c : Case) : Option Ruling := none

def LawSensitivity : Prop :=
  ∃ available earlier c,
    jointAllowed true [.alpha, .beta] ≠ jointAllowed false [.alpha, .beta] ∧
    assessment true available earlier c ≠ assessment false available earlier c

def SourceSensitivity : Prop :=
  ∃ (policy available : Bool) (earlier later : Case → Bool) (c : Case),
    assessment policy available earlier c ≠ assessment policy available later c

def NativeTransfer : Prop :=
  ∃ ps c r, transfer ps c = some r

/-- No earlier acceptance can change the generated assessment, even when
the policy itself changes it. -/
theorem source_profile_invariance (policy available : Bool)
    (p q : Case → Bool) (c : Case) :
    assessment policy available p c = assessment policy available q c := rfl

theorem no_source_sensitivity : ¬ SourceSensitivity := by
  rintro ⟨policy, available, p, q, c, h⟩
  exact h (source_profile_invariance policy available p q c)

theorem law_sensitivity : LawSensitivity := by
  refine ⟨true, fun _ => false, .alpha, ?_, ?_⟩
  · decide
  · decide

theorem native_transfer_absent : ¬ NativeTransfer := by
  rintro ⟨ps, c, r, h⟩
  exact nomatch h

/-- The common internal criterion never supplies a source-accepted /
target-not-accepted incompatibility, in any context or policy. -/
theorem uniform_source_compatibility (policy available : Bool) (p : Case → Bool)
    (a b : Case) :
    assessment policy available p a = .accepted →
      assessment policy available p b = .accepted := by
  intro h
  exact h

theorem epistemic_conditions :
    (∃ a b, content a ≠ content b) ∧
    (∀ c, individuallyAdmitted c = true) ∧
    (jointAllowed true [.alpha, .beta] = true ∧ jointAllowed true [.alpha, .gamma] = false) ∧
    (∀ c p, assessment true false p c ≠ assessment true true p c) ∧
    LawSensitivity ∧ ¬ SourceSensitivity ∧ ¬ NativeTransfer := by
  refine ⟨⟨.alpha, .beta, by decide⟩, ?_, ⟨rfl, rfl⟩, ?_,
    law_sensitivity, no_source_sensitivity, native_transfer_absent⟩
  · intro c
    rfl
  · intro c p
    change Assessment.suspended ≠ Assessment.accepted
    decide

/-- The proposed effect/no-effect partition is exhaustive when the
effect tested is decidable. This alone supplies no semantic bridge. -/
theorem effect_partition (effect : Prop) [Decidable effect] :
    effect ∨ ¬ effect := by
  cases (inferInstance : Decidable effect) with
  | isTrue h => exact Or.inl h
  | isFalse h => exact Or.inr h

theorem partition_does_not_supply_bridge :
    ¬ (LawSensitivity → SourceSensitivity ∨ NativeTransfer) := by
  intro bridge
  cases bridge law_sensitivity with
  | inl h => exact no_source_sensitivity h
  | inr h => exact native_transfer_absent h

/-- If the missing source-specific implication is supplied, the
existential conclusion follows; this is only a conditional lemma. -/
theorem conditional_conclusion (regulated : Prop) (h : regulated)
    (sourceSpecific : regulated → NativeTransfer) : NativeTransfer :=
  sourceSpecific h

end WaslFasl.PreliminariesZeroGenerativeAudit

namespace WaslFasl.PreliminariesZeroGenerativeAudit

/-- The ordinary two-branch inference, with exactly the same P in both branches. -/
theorem division_is_valid (E P T : Prop) (partition : P ∨ ¬ P)
    (positive : P → T) (negative : ¬ P → ¬ E) (system : E) : T := by
  cases partition with
  | inl h => exact positive h
  | inr h => exact False.elim (negative h system)

/-- A member of the joint original evidence bundle is actually used
when the law admits that available bundle. -/
def ActuallyUsed (policy available : Bool) (source : Case) : Prop :=
  source ∈ [.alpha, .beta] ∧ directCriterion policy available .beta = true

/-- The objection that an actually used item cannot be unaccepted
is respected here, not assumed false in the model. -/
theorem actually_used_is_accepted (policy available : Bool)
    (p : Case → Bool) (source : Case) (h : ActuallyUsed policy available source) :
    assessment policy available p source = .accepted := by
  have hc : directCriterion policy available source = true := h.2
  unfold assessment
  rw [hc]
  rfl

/-- Actual use of a distinct accepted case, and actual sensitivity of the
target assessment to availability of the joint material under a fixed law. -/
def BroadEffect : Prop :=
  ∃ source target : Case, source ≠ target ∧
    ActuallyUsed true true source ∧
    assessment true true (fun _ => true) source = .accepted ∧
    assessment true true (fun _ => true) target ≠
      assessment true false (fun _ => true) target

theorem broad_effect_witness : BroadEffect := by
  refine ⟨.alpha, .beta, by decide, ?_, rfl, ?_⟩
  · exact ⟨List.Mem.head _, rfl⟩
  · decide

theorem broad_partition : BroadEffect ∨ ¬ BroadEffect :=
  Or.inl broad_effect_witness

theorem narrow_partition : SourceSensitivity ∨ ¬ SourceSensitivity :=
  Or.inr no_source_sensitivity

theorem broad_positive_branch_not_native_consequence :
    ¬ (BroadEffect → NativeTransfer) := by
  intro h
  exact native_transfer_absent (h broad_effect_witness)

theorem narrow_negative_branch_not_law_contradiction :
    ¬ (¬ SourceSensitivity → ¬ LawSensitivity) := by
  intro h
  exact h no_source_sensitivity law_sensitivity

theorem accepted_use_with_both_distinctions :
    BroadEffect ∧ LawSensitivity ∧ ¬ SourceSensitivity ∧ ¬ NativeTransfer :=
  ⟨broad_effect_witness, law_sensitivity, no_source_sensitivity, native_transfer_absent⟩

end WaslFasl.PreliminariesZeroGenerativeAudit

namespace WaslFasl.PreliminariesZeroGenerativeAudit

/-- A rule language: direct joint evidence and rules on accepted sources.
There is no independent transfer table in this interpretation. -/
inductive Norm where
  | originalBundle (materials : List Case) (target : Case)
  | sourceRuling (sources : List Case) (target : Case) (ruling : Ruling)

def operativeNorm (policy : Bool) (target : Case) : Norm :=
  .originalBundle (if policy then [.alpha, .beta] else [.alpha, .gamma]) target

def interpretNorm (available eligible earlier : Case → Bool) (rule : Norm) :
    Assessment :=
  match rule with
  | .originalBundle materials _ =>
      if materials.all (fun x => available x && eligible x) then
        .accepted else .suspended
  | .sourceRuling sources _ .permits =>
      if sources.all earlier then .accepted else .suspended
  | .sourceRuling _ _ _ => .suspended

def generated (policy : Bool) (available eligible earlier : Case → Bool)
    (target : Case) : Assessment :=
  interpretNorm available eligible earlier (operativeNorm policy target)

def WholeSourceRegulation : Prop :=
  ∃ policy sources target ruling,
    operativeNorm policy target = .sourceRuling sources target ruling

def WholeAcceptanceEffect : Prop :=
  ∃ (policy : Bool) (available eligible earlier later : Case → Bool) (target : Case),
    generated policy available eligible earlier target ≠
      generated policy available eligible later target

def WholeEligibilityEffect : Prop :=
  ∃ (source target : Case), source ≠ target ∧
    generated true (fun _ => true) (fun _ => true) (fun _ => true) target =
      .accepted ∧
    generated true (fun _ => true) (fun x => x != source) (fun _ => true) target =
      .suspended

def WholeLawEffect : Prop :=
  ∃ (available eligible earlier : Case → Bool) (target : Case),
    generated true available eligible earlier target ≠
      generated false available eligible earlier target

def WholeAvailabilityEffect : Prop :=
  ∃ (source target : Case), source ≠ target ∧
    generated true (fun _ => true) (fun _ => true) (fun _ => true) target =
      .accepted ∧
    generated true (fun x => x != source) (fun _ => true) (fun _ => true) target =
      .suspended

theorem generated_profile_invariant (policy : Bool)
    (available eligible earlier later : Case → Bool) (target : Case) :
    generated policy available eligible earlier target =
      generated policy available eligible later target := rfl

theorem whole_acceptance_effect_absent : ¬ WholeAcceptanceEffect := by
  rintro ⟨policy, available, eligible, earlier, later, target, h⟩
  exact h (generated_profile_invariant policy available eligible earlier later target)

theorem whole_source_regulation_absent : ¬ WholeSourceRegulation := by
  rintro ⟨policy, sources, target, ruling, h⟩
  cases policy <;> exact nomatch h

theorem whole_eligibility_effect : WholeEligibilityEffect :=
  ⟨.alpha, .beta, by decide, rfl, rfl⟩

theorem whole_availability_effect : WholeAvailabilityEffect :=
  ⟨.alpha, .beta, by decide, rfl, rfl⟩

theorem whole_law_effect : WholeLawEffect :=
  ⟨fun x => x != .gamma, fun _ => true, fun _ => true, .beta, by decide⟩

/-- Every material used in a successful original assessment is itself
accepted by the same system, in every policy and context. -/
theorem all_used_material_accepted (policy : Bool)
    (available eligible earlier : Case → Bool) (source target : Case)
    (h : generated policy available eligible earlier target = .accepted) :
    generated policy available eligible earlier source = .accepted := h

/-- All candidates are covered by the very same broad partition. -/
def WholeBroadEffect : Prop :=
  WholeEligibilityEffect ∨ WholeAvailabilityEffect ∨ WholeAcceptanceEffect

theorem whole_broad_partition : WholeBroadEffect ∨ ¬ WholeBroadEffect :=
  Or.inl (Or.inl whole_eligibility_effect)

theorem whole_narrow_partition : WholeAcceptanceEffect ∨ ¬ WholeAcceptanceEffect :=
  Or.inr whole_acceptance_effect_absent

theorem broad_branch_requires_source_bridge :
    ¬ (WholeBroadEffect → WholeSourceRegulation) := by
  intro bridge
  exact whole_source_regulation_absent (bridge (Or.inl whole_eligibility_effect))

theorem narrow_absence_preserves_joint_law :
    ¬ (¬ WholeAcceptanceEffect → ¬ WholeLawEffect) := by
  intro bridge
  exact bridge whole_acceptance_effect_absent whole_law_effect

theorem whole_system_separation :
    WholeEligibilityEffect ∧ WholeAvailabilityEffect ∧ WholeLawEffect ∧
      ¬ WholeAcceptanceEffect ∧ ¬ WholeSourceRegulation :=
  ⟨whole_eligibility_effect, whole_availability_effect, whole_law_effect,
    whole_acceptance_effect_absent, whole_source_regulation_absent⟩

end WaslFasl.PreliminariesZeroGenerativeAudit

namespace WaslFasl.PreliminariesZeroImplicitAudit

/-- The submitted code defines InterStateEffect and Transitional by the
same expression. The three other conditions are collected in Local. -/
def Submitted (Local T : Prop) : Prop :=
  Local ∧ (T ∨ ¬ T) ∧ (T → T) ∧ (¬ T → False)

theorem submitted_exact_equivalence (Local T : Prop) :
    Submitted Local T ↔ Local ∧ T := by
  constructor
  · rintro ⟨hLocal, hDivision, _, hNegative⟩
    cases hDivision with
    | inl h => exact ⟨hLocal, h⟩
    | inr h => exact False.elim (hNegative h)
  · rintro ⟨hLocal, h⟩
    exact ⟨hLocal, Or.inl h, fun ht => ht, fun hn => hn h⟩

/-- Source permissions are interpretations of the law, not fields of a
particular model. A legal grant must admit the source bundle, and must
preserve the internal acceptance criterion whenever its sources hold. -/
def SourceInterpretation (Context State : Type) :=
  Context → List State → State → Prop

def Respects {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (grant : SourceInterpretation Context State) : Prop :=
  ∀ k ps y, grant k ps y →
    admitted k ps ∧ ((∀ x, x ∈ ps → accepted k x) → accepted k y)

def ForcedRefusal {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (ps : List State) (y : State) : Prop :=
  ∀ grant, Respects admitted accepted grant → ¬ grant k ps y

def ForcedPermission {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (ps : List State) (y : State) : Prop :=
  ∀ grant, Respects admitted accepted grant → grant k ps y

/-- A genuine implicit negative constraint from a law of admission.
It does not rely on an absent entry in a transfer table. -/
theorem refusal_from_inadmissibility {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (ps : List State) (y : State)
    (blocked : ¬ admitted k ps) :
    ForcedRefusal admitted accepted k ps y := by
  intro grant respects proposed
  exact blocked (respects k ps y proposed).1

/-- Another implicit negative constraint, from the internal criterion. -/
theorem refusal_from_criterion {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (ps : List State) (y : State)
    (earlier : ∀ x, x ∈ ps → accepted k x)
    (later : ¬ accepted k y) :
    ForcedRefusal admitted accepted k ps y := by
  intro grant respects proposed
  exact later ((respects k ps y proposed).2 earlier)

/-- The maximal compatible interpretation is constructed from the law.
No independently stipulated prohibition or permission is used. -/
def Maximal {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop) :
    SourceInterpretation Context State :=
  fun k ps y => admitted k ps ∧
    ((∀ x, x ∈ ps → accepted k x) → accepted k y)

theorem maximal_respects {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop) :
    Respects admitted accepted (Maximal admitted accepted) :=
  fun _ _ _ h => h

theorem no_refusal_when_compatible {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (ps : List State) (y : State)
    (compatible : Maximal admitted accepted k ps y) :
    ¬ ForcedRefusal admitted accepted k ps y := by
  intro h
  exact h (Maximal admitted accepted) (maximal_respects admitted accepted) compatible

/-- If a source-sensitive law is not part of the stated constraints,
compatibility by itself does not force the grant in all interpretations. -/
theorem compatibility_does_not_force_permission {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (ps : List State) (y : State) :
    ¬ ForcedPermission admitted accepted k ps y := by
  intro h
  have respects : Respects admitted accepted (fun _ _ _ => False) := by
    intro _ _ _ impossible
    exact False.elim impossible
  exact h (fun _ _ _ => False) respects

/-- Exhaustive constructive split for a decided compatibility test:
every incompatible resource is negatively constrained; a compatible
resource is not forced to be forbidden by these criteria. -/
theorem exact_compatibility_division {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (ps : List State) (y : State)
    (test : Decidable (Maximal admitted accepted k ps y)) :
    ForcedRefusal admitted accepted k ps y ∨
      ¬ ForcedRefusal admitted accepted k ps y := by
  cases test with
  | isTrue compatible =>
    exact Or.inr (no_refusal_when_compatible admitted accepted k ps y compatible)
  | isFalse incompatible =>
    exact Or.inl (fun grant respects proposed =>
      incompatible (respects k ps y proposed))

/- Apply the negative result to the prior joint-admission model, where
the AC bundle is expressly disallowed, though its individual cases
are accepted. This supplies an implicit refusal if joint admission
governs possible source uses as well as direct material uses. -/
open WaslFasl.PreliminariesZeroGenerativeAudit in
theorem old_joint_constraint_has_implicit_refusal :
    (assessment true true (fun _ => true) .alpha = .accepted) ∧
    (assessment true true (fun _ => true) .gamma = .accepted) ∧
    ForcedRefusal
      (fun (k : Bool) ps => jointAllowed k ps = true)
      (fun (k : Bool) x => assessment k true (fun _ => true) x = .accepted)
      true [.alpha, .gamma] .beta := by
  refine ⟨rfl, rfl, ?_⟩
  apply refusal_from_inadmissibility
  decide

/-- The general positive result, with no transfer table. A single
expressly excluded candidate bundle or an incompatible accepted source
resource suffices. The original universal quantifier is not replaced
by this conditional lemma. -/
theorem existence_from_incompatibility {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (witness : ∃ k ps y, ps ≠ [] ∧ y ∉ ps ∧
      ¬ Maximal admitted accepted k ps y) :
    ∃ k ps y, ps ≠ [] ∧ y ∉ ps ∧ ForcedRefusal admitted accepted k ps y := by
  rcases witness with ⟨k, ps, y, hn, hd, hi⟩
  exact ⟨k, ps, y, hn, hd, fun grant respects proposed =>
    hi (respects k ps y proposed)⟩

/-- A synchronized original criterion with general admission is
compatible with every candidate source grant; all contexts included. -/
theorem general_admission_uniform_criterion {Context State : Type}
    (criterion : Context → Prop) (k : Context) (ps : List State) (y : State) :
    ¬ ForcedRefusal (fun _ _ => True) (fun k _ => criterion k) k ps y ∧
      ¬ ForcedPermission (fun _ _ => True) (fun k _ => criterion k) k ps y
      ∨ ps = [] := by
  cases ps with
  | nil => exact Or.inr rfl
  | cons x xs =>
    refine Or.inl ⟨?_, compatibility_does_not_force_permission _ _ _ _ _⟩
    apply no_refusal_when_compatible
    exact ⟨True.intro, fun h => h x (List.Mem.head _)⟩

end WaslFasl.PreliminariesZeroImplicitAudit

namespace WaslFasl.PreliminariesZeroImplicitAudit

/-- Exact logical form of the revised submitted definition, even when
the two predicates are independently defined. -/
def RevisedSubmitted (localConditions effect transition : Prop) : Prop :=
  localConditions ∧ (effect ∨ ¬ effect) ∧ (effect → transition) ∧
    (¬ effect → False)

theorem revised_submitted_equivalence (localConditions effect transition : Prop) :
    RevisedSubmitted localConditions effect transition ↔
      localConditions ∧ effect ∧ transition := by
  constructor
  · rintro ⟨hl, hd, hb, hn⟩
    cases hd with
    | inl he => exact ⟨hl, he, hb he⟩
    | inr he => exact False.elim (hn he)
  · rintro ⟨hl, he, ht⟩
    exact ⟨hl, Or.inl he, fun _ => ht, fun hn => hn he⟩

def Candidate {State : Type} (ps : List State) (target : State) : Prop :=
  ps ≠ [] ∧ target ∉ ps

def HasImplicitRefusal {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop) : Prop :=
  ∃ k ps target, Candidate ps target ∧ ForcedRefusal admitted accepted k ps target

def AllCandidateBundlesAdmitted {Context State : Type}
    (admitted : Context → List State → Prop) : Prop :=
  ∀ k ps target, Candidate ps target → admitted k ps

def SynchronizedCriterion {Context State : Type}
    (accepted : Context → State → Prop) : Prop :=
  ∀ k source target, source ≠ target → accepted k source → accepted k target

/-- Nonuniform status in the same context supplies an implicit negative
ruling; no independently stored transition is required. -/
theorem refusal_from_same_context_difference {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (k : Context) (source target : State) (distinct : source ≠ target)
    (hs : accepted k source) (ht : ¬ accepted k target) :
    HasImplicitRefusal admitted accepted := by
  have candidate : Candidate [source] target := by
    constructor
    · intro h
      exact nomatch h
    · intro h
      cases h with
      | head => exact distinct rfl
      | tail _ hnil => exact nomatch hnil
  exact ⟨k, [source], target, candidate,
    refusal_from_criterion admitted accepted k [source] target
      (fun x hx => by
        cases hx with
        | head => exact hs
        | tail _ hnil => exact nomatch hnil) ht⟩

/-- Characterize all systems that escape the positive implicit-refusal
argument, rather than merely giving a single synchronized example. -/
theorem no_implicit_refusal_characterization {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (decAdmission : ∀ k ps, Decidable (admitted k ps))
    (decAccepted : ∀ k x, Decidable (accepted k x)) :
    (¬ HasImplicitRefusal admitted accepted) ↔
      (AllCandidateBundlesAdmitted admitted ∧ SynchronizedCriterion accepted) := by
  constructor
  · intro absent
    constructor
    · intro k ps target hc
      cases decAdmission k ps with
      | isTrue h => exact h
      | isFalse h =>
        exact False.elim (absent ⟨k, ps, target, hc,
          refusal_from_inadmissibility admitted accepted k ps target h⟩)
    · intro k source target distinct hs
      cases decAccepted k target with
      | isTrue h => exact h
      | isFalse h =>
        exact False.elim (absent
          (refusal_from_same_context_difference admitted accepted k source target distinct hs h))
  · rintro ⟨allAdmitted, synchronized⟩ ⟨k, ps, target, hc, refusal⟩
    apply no_refusal_when_compatible admitted accepted k ps target
    · refine ⟨allAdmitted k ps target hc, ?_⟩
      intro sourcesAccepted
      cases ps with
      | nil => exact False.elim (hc.1 rfl)
      | cons source rest =>
        have distinct : source ≠ target := by
          intro he
          apply hc.2
          rw [← he]
          exact List.Mem.head rest
        exact synchronized k source target distinct
          (sourcesAccepted source (List.Mem.head rest))
    · exact refusal

/-- A cross-stage difference by itself does not contradict synchronized
status within each context. This is exactly the second disjunct of the
revised submitted definition, on a binary status scale. -/
theorem cross_stage_difference_with_synchronization
    {State : Type} (source target : State) (distinct : source ≠ target) :
    (∃ x y : State, x ≠ y ∧ (false : Bool) ≠ true) ∧
      SynchronizedCriterion (fun (k : Bool) (_ : State) => k = true) := by
  refine ⟨⟨source, target, distinct, by decide⟩, ?_⟩
  intro _ _ _ _ h
  exact h

end WaslFasl.PreliminariesZeroImplicitAudit

namespace WaslFasl.PreliminariesZeroImplicitAudit

/-- All four status forms mentioned in T6, including degrees. -/
inductive FullStatus where
  | accepted | rejected | suspended | graded (n : Nat)
  deriving DecidableEq

inductive SemanticRuling where
  | permits | forbids | suspends | graded (n : Nat)
  deriving DecidableEq

def rulingOf : FullStatus → SemanticRuling
  | .accepted => .permits
  | .rejected => .forbids
  | .suspended => .suspends
  | .graded n => .graded n

/-- The proposed lawSound, with the omitted graded case restored.
This formalizes the exact source-to-ruling bridge; it is not a theorem
of the local conditions just by putting it in a record. -/
def ContextContrast {State : Type}
    (eligible : State → Prop)
    (eval : List State → State → FullStatus)
    (ps : List State) (y : State) : Prop :=
  ps ≠ [] ∧ (∀ x, x ∈ ps → eligible x) ∧ eval ps y ≠ eval [] y

def ProposedSound {State : Type}
    (eligible : State → Prop)
    (eval : List State → State → FullStatus)
    (transfer : List State → State → Option SemanticRuling) : Prop :=
  ∀ ps y, ContextContrast eligible eval ps y →
    transfer ps y = some (rulingOf (eval ps y))

theorem submitted_four_status_proof {State : Type}
    (eligible : State → Prop)
    (eval : List State → State → FullStatus)
    (transfer : List State → State → Option SemanticRuling)
    (sound : ProposedSound eligible eval transfer)
    (contrast : ∃ ps y, ContextContrast eligible eval ps y) :
    ∃ ps y r, transfer ps y = some r := by
  rcases contrast with ⟨ps, y, h⟩
  exact ⟨ps, y, rulingOf (eval ps y), sound ps y h⟩

/-- A positive semantic consequence is extracted from the internal
criterion without storing any transfer field. -/
def LawConsequence {Context State : Type}
    (accepted : Context → State → Prop)
    (ps : List State) (y : State) : Prop :=
  ∀ k, (∀ x, x ∈ ps → accepted k x) → accepted k y

theorem synchronized_yields_consequence {Context State : Type}
    (accepted : Context → State → Prop)
    (sync : SynchronizedCriterion accepted)
    (ps : List State) (y : State) (candidate : Candidate ps y) :
    LawConsequence accepted ps y := by
  intro k h
  cases ps with
  | nil => exact False.elim (candidate.1 rfl)
  | cons source rest =>
    have distinct : source ≠ y := by
      intro he
      apply candidate.2
      rw [← he]
      exact List.Mem.head rest
    exact sync k source y distinct (h source (List.Mem.head rest))

/-- On the remaining branch every candidate has a positive logical
consequence, but compatibility does not entail a grant in all source
interpretations. Both claims use the same admitted/accepted criterion. -/
theorem remaining_branch_positive_consequence {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (allAdm : AllCandidateBundlesAdmitted admitted)
    (sync : SynchronizedCriterion accepted)
    (ps : List State) (y : State) (candidate : Candidate ps y) :
    LawConsequence accepted ps y ∧
    (∀ k, Maximal admitted accepted k ps y) ∧
    (∀ k, ¬ ForcedPermission admitted accepted k ps y) := by
  have consequence := synchronized_yields_consequence accepted sync ps y candidate
  exact ⟨consequence, fun k => ⟨allAdm k ps y candidate, consequence k⟩,
    fun k => compatibility_does_not_force_permission admitted accepted k ps y⟩

/-- True conditional closure: if admissible law-consequence is sufficient
for permission, the synchronized branch has a permission. This states
the exact additional semantic identification, not a changed claim. -/
theorem positive_branch_under_consequence_authority {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (permission : List State → State → Prop)
    (allAdm : AllCandidateBundlesAdmitted admitted)
    (sync : SynchronizedCriterion accepted)
    (authority : ∀ ps y, (∀ k, admitted k ps) →
      LawConsequence accepted ps y → permission ps y)
    (candidateExists : ∃ (ps : List State) (y : State), Candidate ps y) :
    ∃ ps y, Candidate ps y ∧ permission ps y := by
  rcases candidateExists with ⟨ps, y, hc⟩
  exact ⟨ps, y, hc, authority ps y (fun k => allAdm k ps y hc)
    (synchronized_yields_consequence accepted sync ps y hc)⟩

/-- T2's variation may be realized by rejection and suspension alone.
There is no positive accepted antecedent in this branch. -/
def NonpositiveVariation (k : Bool) : FullStatus :=
  if k then .rejected else .suspended

theorem nonpositive_variation :
    NonpositiveVariation true ≠ NonpositiveVariation false ∧
    ∀ k, NonpositiveVariation k ≠ .accepted := by
  refine ⟨by decide, ?_⟩
  intro k
  cases k <;> decide

end WaslFasl.PreliminariesZeroImplicitAudit

namespace EpistemicDirectClosure

inductive Status where
  | accepted | rejected | suspended | graded (n : Nat)
  deriving DecidableEq
inductive Ruling where
  | permits | forbids | suspends | graded (n : Nat)
  deriving DecidableEq
inductive State where
  | a | b
  deriving DecidableEq
structure Context where
  sources : List State
  target : State
  deriving DecidableEq
structure System where
  content : State → Bool
  admissible : State → Bool
  eval : Context → Status
  transfer : List State → State → Option Ruling
def Transitional (s : System) : Prop :=
  ∃ xs y r, s.transfer xs y = some r
def CoEvalShift (s : System) : Prop :=
  ∃ xs y, xs ≠ [] ∧ (∀ x ∈ xs, s.admissible x = true) ∧
    s.eval ⟨xs, y⟩ ≠ s.eval ⟨[], y⟩
def EpistemicSystem (s : System) : Prop :=
  (∃ x y, s.content x ≠ s.content y) ∧
  (∃ x, s.admissible x = true) ∧ CoEvalShift s
def EntailsTransition (s : System) : Prop :=
  CoEvalShift s → Transitional s
theorem theorem_4_from_shift (s : System)
    (hSys : EpistemicSystem s)
    (hEntails : EntailsTransition s) : Transitional s := by
  exact hEntails hSys.2.2
def Sample : System where
  content := fun x => match x with | .a => true | .b => false
  admissible := fun _ => true
  eval := fun ctx => if ctx.sources.isEmpty then .suspended else .accepted
  transfer := fun xs _ => if xs.isEmpty then none else some .permits
theorem sample_satisfies_all :
    EpistemicSystem Sample ∧ EntailsTransition Sample ∧ Transitional Sample := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨.a, .b, by decide⟩, ⟨.a, rfl⟩, ⟨[.a], .b, ?_, ?_, ?_⟩⟩
    · intro h
      exact nomatch h
    · intro _ _
      rfl
    · decide
  · intro _
    exact ⟨[.a], .b, .permits, rfl⟩
  · exact ⟨[.a], .b, .permits, rfl⟩

/-- Exact strength of the new external bridge on epistemic systems. -/
theorem bridge_equivalent_on_system (s : System) (h : EpistemicSystem s) :
    EntailsTransition s ↔ Transitional s := by
  exact ⟨fun hb => hb h.2.2, fun ht _ => ht⟩

theorem universal_bridge_equivalent :
    (∀ s, EpistemicSystem s → EntailsTransition s) ↔
    (∀ s, EpistemicSystem s → Transitional s) := by
  exact ⟨fun h s hs => (h s hs) hs.2.2, fun h s hs _ => h s hs⟩

end EpistemicDirectClosure

namespace WaslFasl.PreliminariesZeroImplicitAudit

/-- Where a law is itself available as an inference rule on admitted
acceptance premises, the conclusion is obtained by applying that rule.
No native transfer field is used. -/
theorem consequence_applies_to_admitted_source {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (ps : List State) (target : State)
    (admission : ∀ k, admitted k ps)
    (law : LawConsequence accepted ps target) :
    ∀ k, (∀ x, x ∈ ps → accepted k x) →
      admitted k ps ∧ accepted k target :=
  fun k hs => ⟨admission k, law k hs⟩

/-- Applying an available consequence is possible in the synchronized
branch, but that application does not establish a permission forced
by all source interpretations. -/
theorem synchronized_application_and_permission_distinct {Context State : Type}
    (admitted : Context → List State → Prop)
    (accepted : Context → State → Prop)
    (allAdm : AllCandidateBundlesAdmitted admitted)
    (sync : SynchronizedCriterion accepted)
    (ps : List State) (target : State) (hc : Candidate ps target) :
    (∀ k, (∀ x, x ∈ ps → accepted k x) →
      admitted k ps ∧ accepted k target) ∧
    (∀ k, ¬ ForcedPermission admitted accepted k ps target) :=
  ⟨consequence_applies_to_admitted_source admitted accepted ps target
      (fun k => allAdm k ps target hc)
      (synchronized_yields_consequence accepted sync ps target hc),
    fun k => compatibility_does_not_force_permission admitted accepted k ps target⟩

end WaslFasl.PreliminariesZeroImplicitAudit

namespace EpistemicHonestCore

inductive Status where
  | accepted
  | rejected
  | suspended
  | graded (n : Nat)
  deriving DecidableEq

inductive Ruling where
  | permits
  | forbids
  | suspends
  | graded (n : Nat)
  deriving DecidableEq

inductive State where
  | a
  | b
  deriving DecidableEq

structure Context where
  sources : List State
  target : State
  deriving DecidableEq

structure System where
  content : State → Bool
  admissible : State → Bool
  eval : Context → Status
  transfer : List State → State → Option Ruling

def Transitional (s : System) : Prop :=
  ∃ xs y r, s.transfer xs y = some r

def CoreSystem (s : System) : Prop :=
  (∃ x y, s.content x ≠ s.content y) ∧
  (∃ x, s.admissible x = true)

def TransitionPrinciple : Prop :=
  ∀ s, CoreSystem s → Transitional s

theorem theorem_4_explicit (hP : TransitionPrinciple) (s : System) (hC : CoreSystem s) :
    Transitional s :=
  hP s hC

def Sample : System where
  content := fun x => match x with | .a => true | .b => false
  admissible := fun _ => true
  eval := fun ctx => if ctx.sources.isEmpty then .suspended else .accepted
  transfer := fun xs _ => if xs.isEmpty then none else some .permits

theorem sample_core_and_transitional : CoreSystem Sample ∧ Transitional Sample := by
  exact ⟨⟨⟨.a, .b, by decide⟩, ⟨.a, rfl⟩⟩, ⟨[.a], .b, .permits, rfl⟩⟩

/-- Audit of the exact submitted predicate: neither evaluation nor
source rulings affect its truth value. -/
theorem core_invariant (s : System) (ev : Context → Status)
    (tr : List State → State → Option Ruling) :
    CoreSystem {s with eval := ev, transfer := tr} ↔ CoreSystem s :=
  Iff.rfl

/-- Even with a nonempty source law the submitted predicate does not
enforce variation of epistemic status, a condition of T2. -/
theorem core_does_not_enforce_status_variation :
    ∃ s : System, CoreSystem s ∧ Transitional s ∧
      (∀ k l, s.eval k = s.eval l) := by
  let s : System := { Sample with eval := fun _ => .suspended }
  exact ⟨s, sample_core_and_transitional.1, sample_core_and_transitional.2,
    fun _ _ => rfl⟩

/-- Refutation of the literal submitted TransitionPrinciple, whose
antecedent omits the law-sensitive organization in T3. This is not a
countermodel of the original philosophical theorem. -/
theorem submitted_principle_false : ¬ TransitionPrinciple := by
  intro h
  let s : System := { Sample with transfer := fun _ _ => none }
  have hc : CoreSystem s := sample_core_and_transitional.1
  rcases h s hc with ⟨ps, target, ruling, hr⟩
  exact nomatch hr

end EpistemicHonestCore
namespace WaslFasl.PreliminariesZeroRevision

universe qabliCase qabliContext qabliContent qabliGrade

inductive Posture (Grade : Type qabliCase) where
  | accepted
  | rejected
  | suspended
  | graded (value : Grade)

inductive SourceVerdict (Grade : Type qabliCase) where
  | permits
  | forbids
  | suspends
  | graded (value : Grade)

inductive GradeComparison where
  | lower
  | equal
  | higher
  | incomparable

/-- Scope records the application domain of a law. Admission and source
authority are separate operations. The grade comparator is part of the
operative grading law when the system assigns grades. -/
structure Laws (State : Type qabliCase) (Context : Type qabliContext) (Content : Type qabliContent) (Grade : Type qabliGrade) where
  content : State → Content
  posture : Context → State → Posture Grade
  originalGround : Context → State → Prop
  admissionScope : Context → List State → Prop
  admission : (k : Context) → (basis : List State) → admissionScope k basis → Bool
  sourceScope : Context → List State → State → Prop
  sourceVerdict : (k : Context) → (basis : List State) → (target : State) →
    sourceScope k basis target → SourceVerdict Grade
  gradeComparison : Grade → Grade → GradeComparison

/-- A proposed derivation carries its syntax independently of permission
or membership in the application domains of the laws. -/
inductive ProposedDerivation (State : Type qabliCase) where
  | original (target : State)
  | sourced (target : State) (first : ProposedDerivation State)
      (remaining : List (ProposedDerivation State))

def ProposedDerivation.target : ProposedDerivation State → State
  | .original target => target
  | .sourced target _ _ => target

def sourceClaims (first : ProposedDerivation State)
    (remaining : List (ProposedDerivation State)) : List State :=
  first.target :: remaining.map ProposedDerivation.target

variable {State : Type qabliCase} {Context : Type qabliContext} {Content : Type qabliContent} {Grade : Type qabliGrade}

inductive Valid (laws : Laws State Context Content Grade) (k : Context) :
    ProposedDerivation State → Prop where
  | original (target : State) :
      laws.originalGround k target → Valid laws k (.original target)
  | sourced (target : State) (first : ProposedDerivation State)
      (remaining : List (ProposedDerivation State)) :
      Valid laws k first →
      (∀ part ∈ remaining, Valid laws k part) →
      (admissible : laws.admissionScope k (sourceClaims first remaining)) →
      laws.admission k (sourceClaims first remaining) admissible = true →
      (jurisdiction : laws.sourceScope k (sourceClaims first remaining) target) →
      laws.sourceVerdict k (sourceClaims first remaining) target jurisdiction = .permits →
      Valid laws k (.sourced target first remaining)

def Entitled (laws : Laws State Context Content Grade) (k : Context) (target : State) : Prop :=
  ∃ proof : ProposedDerivation State, proof.target = target ∧ Valid laws k proof

def LastStepGround (laws : Laws State Context Content Grade) (k : Context) :
    ProposedDerivation State → Prop
  | .original target => laws.originalGround k target
  | .sourced target first remaining =>
      ∃ jurisdiction : laws.sourceScope k (sourceClaims first remaining) target,
        laws.sourceVerdict k (sourceClaims first remaining) target jurisdiction = .permits

theorem original_derivation_recognized_independently
    (laws : Laws State Context Content Grade) (k : Context) (target : State) :
    Valid laws k (.original target) ↔ laws.originalGround k target := by
  constructor
  · intro checked
    cases checked with
    | original _ ground => exact ground
  · exact Valid.original target

theorem original_laws_with_no_source_scope_supply_rights
    (laws : Laws State Context Content Grade) (k : Context)
    (suppliesGround : ∀ target, laws.originalGround k target)
    (noSourceScope : ∀ basis target, ¬ laws.sourceScope k basis target) :
    (∀ target, Entitled laws k target) ∧
    (∀ target first remaining, ¬ Valid laws k (.sourced target first remaining)) := by
  refine ⟨fun target => ⟨.original target, rfl, Valid.original target (suppliesGround target)⟩, ?_⟩
  intro target first remaining checked
  cases checked with
  | sourced _ _ _ _ _ _ _ jurisdiction _ =>
    exact noSourceScope (sourceClaims first remaining) target jurisdiction

theorem actual_source_derivation_exposes_rule
    {laws : Laws State Context Content Grade} {k : Context}
    {target : State} {first : ProposedDerivation State}
    {remaining : List (ProposedDerivation State)}
    (checked : Valid laws k (.sourced target first remaining)) :
    Valid laws k first ∧
    (∀ part ∈ remaining, Valid laws k part) ∧
    (∃ admissible : laws.admissionScope k (sourceClaims first remaining),
      laws.admission k (sourceClaims first remaining) admissible = true) ∧
    (∃ jurisdiction : laws.sourceScope k (sourceClaims first remaining) target,
      laws.sourceVerdict k (sourceClaims first remaining) target jurisdiction = .permits) := by
  cases checked with
  | sourced _ _ _ firstChecked remainingChecked admitted admits jurisdiction authorizes =>
    exact ⟨firstChecked, remainingChecked, ⟨admitted, admits⟩, ⟨jurisdiction, authorizes⟩⟩

theorem every_valid_last_step_has_an_internal_ground
    {laws : Laws State Context Content Grade} {k : Context}
    {proof : ProposedDerivation State} (checked : Valid laws k proof) :
    LastStepGround laws k proof := by
  cases checked with
  | original _ ground => exact ground
  | sourced _ _ _ _ _ _ _ jurisdiction authorizes => exact ⟨jurisdiction, authorizes⟩

theorem divided_provenance_of_an_entitlement
    {laws : Laws State Context Content Grade} {k : Context} {target : State}
    (entitlement : Entitled laws k target) :
    laws.originalGround k target ∨
    ∃ first remaining,
      Valid laws k first ∧ (∀ part ∈ remaining, Valid laws k part) ∧
      (∃ jurisdiction : laws.sourceScope k (sourceClaims first remaining) target,
        laws.sourceVerdict k (sourceClaims first remaining) target jurisdiction = .permits) := by
  obtain ⟨proof, sameTarget, checked⟩ := entitlement
  cases checked with
  | original candidate ground =>
    exact Or.inl (sameTarget ▸ ground)
  | sourced candidate first remaining firstChecked remainingChecked _ _ jurisdiction authorizes =>
    subst target
    exact Or.inr ⟨first, remaining, firstChecked, remainingChecked, jurisdiction, authorizes⟩

/-- Replacement claim: internal posture determination for every case,
and internal grounds according to the actual last step of a valid derivation. -/
theorem theorem4_revised (laws : Laws State Context Content Grade) :
    (∀ k state, ∃ value, laws.posture k state = value) ∧
    (∀ k proof, Valid laws k proof → LastStepGround laws k proof) :=
  ⟨fun k state => ⟨laws.posture k state, rfl⟩,
    fun _ _ checked => every_valid_last_step_has_an_internal_ground checked⟩

def Movement (laws : Laws State Context Content Grade) (before after : Context) : Prop :=
  ∃ state, laws.posture before state ≠ laws.posture after state

def IndexedMovement (laws : Laws State Context Content Grade) (before after : Context) : Prop :=
  ∃ state earlier later,
    laws.posture before state = earlier ∧ laws.posture after state = later ∧ earlier ≠ later

theorem movement_has_one_state_index (laws : Laws State Context Content Grade)
    (before after : Context) (movement : Movement laws before after) :
    IndexedMovement laws before after := by
  obtain ⟨state, changes⟩ := movement
  exact ⟨state, laws.posture before state, laws.posture after state, rfl, rfl, changes⟩

/-- Grade applicability is witnessed by actual graded postures. The same
interface admits a comparison result of incomparability. -/
def AssignedGrade (laws : Laws State Context Content Grade) (value : Grade) : Prop :=
  ∃ k state, laws.posture k state = .graded value

/-- The scopes determine where conditional adjudication clauses apply;
    no existential nonempty source jurisdiction is asserted. -/
theorem theorem20_revised (laws : Laws State Context Content Grade) :
    (∀ state, ∃ value, laws.content state = value) ∧
    (∀ k state, ∃ value, laws.posture k state = value) ∧
    (∀ k basis (applies : laws.admissionScope k basis),
      ∃ decision, laws.admission k basis applies = decision) ∧
    (∀ k basis target (applies : laws.sourceScope k basis target),
      ∃ decision, laws.sourceVerdict k basis target applies = decision) ∧
    (∀ k proof, Valid laws k proof → LastStepGround laws k proof) ∧
    (∀ before after, Movement laws before after → IndexedMovement laws before after) ∧
    (∀ first second, AssignedGrade laws first → AssignedGrade laws second →
      ∃ comparison, laws.gradeComparison first second = comparison) := by
  obtain ⟨determinatePosture, actualProvenance⟩ := theorem4_revised laws
  exact ⟨fun state => ⟨laws.content state, rfl⟩, determinatePosture,
    fun k basis applies => ⟨laws.admission k basis applies, rfl⟩,
    fun k basis target applies => ⟨laws.sourceVerdict k basis target applies, rfl⟩,
    actualProvenance, movement_has_one_state_index laws,
    fun first second _ _ => ⟨laws.gradeComparison first second, rfl⟩⟩

end WaslFasl.PreliminariesZeroRevision
namespace WaslFasl.PreliminariesZeroInterior

open WaslFasl.PreliminariesZeroRevision

section InteriorRevision

universe qabliInteriorCase qabliInteriorContext qabliInteriorContent qabliInteriorGrade

variable {State : Type qabliInteriorCase} {Context : Type qabliInteriorContext}
  {Content : Type qabliInteriorContent} {Grade : Type qabliInteriorGrade}

/-- T2 records the content and the locally assigned posture of the same
case. The judgment and the content determine their own respective value. -/
theorem t2_content_and_posture_are_determinate (laws : Laws State Context Content Grade)
    (k : Context) (subject : State) :
    ∃ contentValue postureValue,
      laws.content subject = contentValue ∧
      laws.posture k subject = postureValue ∧
      (∀ alternative, laws.content subject = alternative → alternative = contentValue) ∧
      (∀ alternative, laws.posture k subject = alternative → alternative = postureValue) :=
  ⟨laws.content subject, laws.posture k subject, rfl, rfl,
    fun _ agrees => agrees.symm, fun _ agrees => agrees.symm⟩

/-- A comparison uses one law package, one case and one specified content.
Both contexts must belong to that content's fiber; the posture need not
depend on context even if the fiber contains multiple contexts. -/
def SameContentVariation (laws : Laws State Context Content Grade)
    (contentAt : Context → State → Content) (subject : State) (retained : Content) : Prop :=
  ∃ before after,
    contentAt before subject = retained ∧ contentAt after subject = retained ∧
    laws.posture before subject ≠ laws.posture after subject

theorem t2_exact_same_law_same_content_variation_criterion
    (laws : Laws State Context Content Grade)
    (contentAt : Context → State → Content) (subject : State) (retained : Content) :
    SameContentVariation laws contentAt subject retained ↔
      ∃ before after earlier later,
        contentAt before subject = retained ∧ contentAt after subject = retained ∧
        laws.posture before subject = earlier ∧ laws.posture after subject = later ∧
        earlier ≠ later := by
  constructor
  · rintro ⟨before, after, beforeContent, afterContent, differ⟩
    exact ⟨before, after, laws.posture before subject, laws.posture after subject,
      beforeContent, afterContent, rfl, rfl, differ⟩
  · rintro ⟨before, after, earlier, later, beforeContent, afterContent,
      assignedEarlier, assignedLater, differ⟩
    refine ⟨before, after, beforeContent, afterContent, ?_⟩
    intro equalPostures
    exact differ (assignedEarlier.symm.trans (equalPostures.trans assignedLater))

theorem every_same_content_variation_gives_indexed_movement
    (laws : Laws State Context Content Grade)
    (contentAt : Context → State → Content) (subject : State) (retained : Content)
    (changes : SameContentVariation laws contentAt subject retained) :
    ∃ before after, IndexedMovement laws before after := by
  obtain ⟨before, after, earlier, later, _, _, first, second, distinct⟩ :=
    (t2_exact_same_law_same_content_variation_criterion laws contentAt subject retained).mp changes
  exact ⟨before, after, subject, earlier, later, first, second, distinct⟩

theorem actual_movement_with_fixed_system_content_has_same_content_variation
    (laws : Laws State Context Content Grade) (before after : Context)
    (moves : Movement laws before after) :
    ∃ subject, SameContentVariation laws (fun _ => laws.content) subject (laws.content subject) := by
  obtain ⟨subject, changes⟩ := moves
  exact ⟨subject, before, after, rfl, rfl, changes⟩

/-- M2 is invoked when the system actually adjudicates a candidate basis
or a valid sourced derivation uses that very basis. -/
def AdmissionOccasion (laws : Laws State Context Content Grade) (k : Context)
    (basis : List State) : Prop :=
  laws.admissionScope k basis ∨
    ∃ target first remaining,
      sourceClaims first remaining = basis ∧ Valid laws k (.sourced target first remaining)

def DeterminateAdmissionAt (laws : Laws State Context Content Grade) (k : Context)
    (basis : List State) : Prop :=
  ∃ applicable : laws.admissionScope k basis,
    laws.admission k basis applicable = true ∨ laws.admission k basis applicable = false

theorem m2_authorized_use_exposes_positive_admission
    {laws : Laws State Context Content Grade} {k : Context}
    {target : State} {first : ProposedDerivation State}
    {remaining : List (ProposedDerivation State)}
    (checked : Valid laws k (.sourced target first remaining)) :
    ∃ applicable : laws.admissionScope k (sourceClaims first remaining),
      laws.admission k (sourceClaims first remaining) applicable = true :=
  (actual_source_derivation_exposes_rule checked).2.2.1

theorem m2_negative_adjudication_is_determinate
    (laws : Laws State Context Content Grade) (k : Context) (basis : List State)
    (applicable : laws.admissionScope k basis)
    (refuses : laws.admission k basis applicable = false) :
    DeterminateAdmissionAt laws k basis :=
  ⟨applicable, Or.inr refuses⟩

theorem m2_determinate_admission_in_either_occasion
    (laws : Laws State Context Content Grade) (k : Context) (basis : List State)
    (occasion : AdmissionOccasion laws k basis) :
    DeterminateAdmissionAt laws k basis := by
  cases occasion with
  | inl applicable =>
    cases assigned : laws.admission k basis applicable with
    | false => exact m2_negative_adjudication_is_determinate laws k basis applicable assigned
    | true => exact ⟨applicable, Or.inl assigned⟩
  | inr used =>
    obtain ⟨target, first, remaining, sameBasis, checked⟩ := used
    subst basis
    obtain ⟨applicable, permits⟩ := m2_authorized_use_exposes_positive_admission
      (target := target) checked
    exact ⟨applicable, Or.inl permits⟩

theorem m2_approval_excludes_refusal_on_the_same_basis
    (laws : Laws State Context Content Grade) (k : Context) (basis : List State)
    (firstScope secondScope : laws.admissionScope k basis)
    (permits : laws.admission k basis firstScope = true)
    (refuses : laws.admission k basis secondScope = false) : False := by
  have conflict : true = false := permits.symm.trans refuses
  exact nomatch conflict

/-- The admission component of M20 has precisely the scope its current
statement gives it. M2 supplies the same verdict, on an actual act of
adjudication or by reading the validity of a sourced use. -/
theorem m2_preserves_theorem20_admission_component
    (laws : Laws State Context Content Grade) :
    (∀ k basis (applies : laws.admissionScope k basis),
      ∃ decision, laws.admission k basis applies = decision) ↔
    (∀ k basis, AdmissionOccasion laws k basis → DeterminateAdmissionAt laws k basis) := by
  constructor
  · intro component k basis occasion
    cases occasion with
    | inl applies =>
      obtain ⟨decision, records⟩ := component k basis applies
      cases decision with
      | false => exact ⟨applies, Or.inr records⟩
      | true => exact ⟨applies, Or.inl records⟩
    | inr used => exact m2_determinate_admission_in_either_occasion laws k basis (Or.inr used)
  · intro proves k basis applies
    obtain ⟨_, adjudication⟩ := proves k basis (Or.inl applies)
    cases adjudication with
    | inl permits => exact ⟨true, permits⟩
    | inr refuses => exact ⟨false, refuses⟩

theorem theorem20_existing_conclusion_supplies_revised_admission
    (laws : Laws State Context Content Grade) :
    ∀ k basis, AdmissionOccasion laws k basis → DeterminateAdmissionAt laws k basis :=
  (m2_preserves_theorem20_admission_component laws).mp (theorem20_revised laws).2.2.1

end InteriorRevision

end WaslFasl.PreliminariesZeroInterior

namespace WaslFasl.PreliminariesOneRankedSource
open WaslFasl.ArityAndErasureAudit

inductive RankedUse {Claim Rule Token : Type}
    (base : Claim → Prop) (premise : Rule → Claim → Prop)
    (result : Rule → Claim) (inputs : Token → Claim → Prop)
    (output : Token → Claim) (rank : Token → Nat) (bound : Nat) : Claim → Prop where
  | given {c} : base c → RankedUse base premise result inputs output rank bound c
  | inferred (r : Rule) :
      (∀ c, premise r c → RankedUse base premise result inputs output rank bound c) →
      RankedUse base premise result inputs output rank bound (result r)
  | used (t : Token) : rank t < bound →
      (∀ c, inputs t c → RankedUse base premise result inputs output rank bound c) →
      RankedUse base premise result inputs output rank bound (output t)

theorem substitute_prior_base {Claim Rule : Type}
    {base target : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim}
    (replace : ∀ c, base c → PriorProof target premise result c)
    {c : Claim} (proof : PriorProof base premise result c) :
    PriorProof target premise result c := by
  induction proof with
  | given h => exact replace _ h
  | inferred r _ ih => exact .inferred r ih

theorem erase_ranked_uses_in_every_context {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (certificates : ∀ t, RankedUse (fun c => base c ∨ inputs t c)
      premise result inputs output rank (rank t) (output t)) :
    ∀ bound (ctx : Claim → Prop) c,
      RankedUse (fun x => base x ∨ ctx x) premise result inputs output rank bound c →
      PriorProof (fun x => base x ∨ ctx x) premise result c := by
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound previous =>
    intro ctx c proof
    induction proof with
    | given h => exact .given h
    | inferred r _ ih => exact .inferred r ih
    | used t earlier _ ih =>
      have prior := previous (rank t) earlier (inputs t) (output t) (certificates t)
      apply substitute_prior_base (proof := prior)
      intro x h
      cases h with
      | inl hb => exact .given (Or.inl hb)
      | inr hi => exact ih x hi

theorem nullary_material_is_established {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (certificates : ∀ t, RankedUse (fun c => base c ∨ inputs t c)
      premise result inputs output rank (rank t) (output t))
    (t : Token) (nullary : ∀ c, ¬ inputs t c) :
    PriorProof base premise result (output t) := by
  have prior := erase_ranked_uses_in_every_context certificates (rank t)
    (inputs t) (output t) (certificates t)
  apply substitute_prior_base (proof := prior)
  intro x h
  cases h with
  | inl hb => exact .given hb
  | inr hi => exact False.elim (nullary x hi)

theorem own_token_at_own_rank_is_excluded {Token : Type}
    (rank : Token → Nat) (t : Token) : ¬ rank t < rank t :=
  Nat.lt_irrefl _

theorem mutual_rank_dependency_is_excluded {Token : Type}
    (rank : Token → Nat) (s t : Token)
    (forward : rank s < rank t) (backward : rank t < rank s) : False :=
  Nat.lt_irrefl _ (Nat.lt_trans forward backward)

theorem coverage_refutes_outside {Case Branch : Type}
    {domain law : Case → Prop} {failure : Branch → Case → Prop}
    (coverage : ∀ x, domain x → law x ∨ ∃ b, failure b x)
    (x : Case) (inside : domain x) (notLaw : ¬ law x)
    (notFailure : ∀ b, ¬ failure b x) : False := by
  cases coverage x inside with
  | inl h => exact notLaw h
  | inr h =>
    obtain ⟨b, hb⟩ := h
    exact notFailure b hb

theorem coverage_and_all_refutations_give_material {Case Branch : Type}
    {domain law : Case → Prop} {failure : Branch → Case → Prop}
    (coverage : ∀ x, domain x → law x ∨ ∃ b, failure b x)
    (refute : ∀ b x, domain x → failure b x → False) :
    ∀ x, domain x → law x := by
  intro x inside
  cases coverage x inside with
  | inl h => exact h
  | inr h =>
    obtain ⟨b, hb⟩ := h
    exact False.elim (refute b x inside hb)

theorem actual_failure_of_condition {Case Condition : Type}
    {law : Case → Prop} {condition : Condition → Case → Prop}
    (necessity : ∀ x, law x → ∀ k, condition k x)
    (x : Case) (k : Condition) (violation : ¬ condition k x) : ¬ law x :=
  fun holds => violation (necessity x holds k)

theorem retain_prior_in_ranked_use {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} (inputs : Token → Claim → Prop)
    (output : Token → Claim) (rank : Token → Nat) (bound : Nat)
    {c : Claim} (proof : PriorProof base premise result c) :
    RankedUse base premise result inputs output rank bound c := by
  induction proof with
  | given h => exact .given h
  | inferred r _ ih => exact .inferred r ih

theorem conservativity_in_every_context {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (certificates : ∀ t, RankedUse (fun c => base c ∨ inputs t c)
      premise result inputs output rank (rank t) (output t))
    (bound : Nat) (ctx : Claim → Prop) (c : Claim) :
    RankedUse (fun x => base x ∨ ctx x) premise result inputs output rank bound c ↔
      PriorProof (fun x => base x ∨ ctx x) premise result c :=
  ⟨erase_ranked_uses_in_every_context certificates bound ctx c,
    retain_prior_in_ranked_use inputs output rank bound⟩

theorem erase_four_actual_sources {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (certificates : ∀ t, RankedUse (fun c => base c ∨ inputs t c)
      premise result inputs output rank (rank t) (output t))
    (bound : Nat) (material coverage failure refutation : Claim)
    (m : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound material)
    (h : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound coverage)
    (f : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound failure)
    (r : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound refutation) :
    PriorProof base premise result material ∧ PriorProof base premise result coverage ∧
      PriorProof base premise result failure ∧ PriorProof base premise result refutation := by
  have recover : ∀ c, RankedUse (fun x => base x ∨ False) premise result inputs output rank bound c →
      PriorProof base premise result c := by
    intro c proof
    have old := erase_ranked_uses_in_every_context certificates bound (fun _ => False) c proof
    apply substitute_prior_base (proof := old)
    intro x hx
    cases hx with
    | inl hb => exact .given hb
    | inr hf => exact False.elim hf
  exact ⟨recover material m, recover coverage h, recover failure f, recover refutation r⟩

theorem effect_division_recovery {E Goal : Prop} (split : E ∨ ¬ E)
    (positive : E → Goal) (negative : ¬ E → Goal) : Goal := by
  cases split with
  | inl e => exact positive e
  | inr e => exact negative e

theorem outside_effect_division_impossible {E : Prop} (split : E ∨ ¬ E)
    (outsidePositive : ¬ E) (outsideNegative : ¬ ¬ E) : False := by
  cases split with
  | inl e => exact outsidePositive e
  | inr e => exact outsideNegative e

end WaslFasl.PreliminariesOneRankedSource
namespace WaslFasl.PreliminariesOneRankedSource
open WaslFasl.ArityAndErasureAudit

theorem preservation_implies_ranked_certificates {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (preserves : ∀ bound (ctx : Claim → Prop) c,
      RankedUse (fun x => base x ∨ ctx x) premise result inputs output rank bound c →
      PriorProof (fun x => base x ∨ ctx x) premise result c) :
    ∀ t, RankedUse (fun c => base c ∨ inputs t c)
      premise result inputs output rank (rank t) (output t) := by
  intro t
  apply retain_prior_in_ranked_use inputs output rank (rank t)
  apply preserves (rank t + 1) (inputs t) (output t)
  exact .used t (Nat.lt_succ_self _) (fun _ h => .given (Or.inr h))

theorem exact_contextual_preservation_criterion {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat} :
    (∀ bound (ctx : Claim → Prop) c,
      RankedUse (fun x => base x ∨ ctx x) premise result inputs output rank bound c →
      PriorProof (fun x => base x ∨ ctx x) premise result c) ↔
    (∀ t, RankedUse (fun c => base c ∨ inputs t c)
      premise result inputs output rank (rank t) (output t)) :=
  ⟨preservation_implies_ranked_certificates, erase_ranked_uses_in_every_context⟩

theorem missing_rule_certificate_refutes_contextual_preservation {Claim Rule Token : Type}
    {base : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (t : Token)
    (missing : ¬ PriorProof (fun c => base c ∨ inputs t c) premise result (output t)) :
    RankedUse (fun c => base c ∨ inputs t c) premise result inputs output rank
      (rank t + 1) (output t) ∧
      ¬ PriorProof (fun c => base c ∨ inputs t c) premise result (output t) :=
  ⟨.used t (Nat.lt_succ_self _) (fun _ h => .given (Or.inr h)), missing⟩

theorem coverage_iff_material_after_refutations {Case Branch : Type}
    {domain law : Case → Prop} {failure : Branch → Case → Prop}
    (refute : ∀ b x, domain x → failure b x → False) :
    (∀ x, domain x → law x ∨ ∃ b, failure b x) ↔
      (∀ x, domain x → law x) :=
  ⟨fun covers => coverage_and_all_refutations_give_material covers refute,
    fun material x inside => Or.inl (material x inside)⟩

theorem mere_negative_branch_does_not_establish_positive :
    ¬ (∀ p q : Prop, ¬ q → p) := by
  intro claimed
  exact claimed False False (fun h => h)

theorem three_effect_leaves {P Q : Prop} (p : P ∨ ¬ P) (q : Q ∨ ¬ Q) :
    P ∨ ((¬ P ∧ Q) ∨ (¬ P ∧ ¬ Q)) := by
  cases p with
  | inl hp => exact Or.inl hp
  | inr hp =>
    cases q with
    | inl hq => exact Or.inr (Or.inl ⟨hp, hq⟩)
    | inr hq => exact Or.inr (Or.inr ⟨hp, hq⟩)

theorem no_outside_three_effect_leaves {P Q : Prop}
    (p : P ∨ ¬ P) (q : Q ∨ ¬ Q) (outsideP : ¬ P)
    (outsideQ : ¬ (¬ P ∧ Q)) (outsideNeither : ¬ (¬ P ∧ ¬ Q)) : False := by
  cases three_effect_leaves p q with
  | inl hp => exact outsideP hp
  | inr h =>
    cases h with
    | inl hq => exact outsideQ hq
    | inr hn => exact outsideNeither hn

theorem all_actual_sources_recover_original_basis {Claim Rule Token : Type}
    {base roots : Claim → Prop} {premise : Rule → Claim → Prop}
    {result : Rule → Claim} {inputs : Token → Claim → Prop}
    {output : Token → Claim} {rank : Token → Nat}
    (basis : ∀ c, base c → PriorProof roots premise result c)
    (certificates : ∀ t, RankedUse (fun c => base c ∨ inputs t c)
      premise result inputs output rank (rank t) (output t))
    (bound : Nat) (material coverage failure refutation : Claim)
    (m : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound material)
    (h : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound coverage)
    (f : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound failure)
    (r : RankedUse (fun c => base c ∨ False) premise result inputs output rank bound refutation) :
    PriorProof roots premise result material ∧ PriorProof roots premise result coverage ∧
      PriorProof roots premise result failure ∧ PriorProof roots premise result refutation := by
  obtain ⟨hm, hh, hf, hr⟩ := erase_four_actual_sources certificates bound material coverage failure refutation m h f r
  exact ⟨substitute_prior_base basis hm, substitute_prior_base basis hh,
    substitute_prior_base basis hf, substitute_prior_base basis hr⟩

end WaslFasl.PreliminariesOneRankedSource

namespace WaslFasl.PreliminariesOneMaterialWitnesses
open WaslFasl.ArityAndErasureAudit
open WaslFasl.PreliminariesOneRankedSource

structure EarlierCalculus where
  Claim : Type
  Rule : Type
  Token : Type
  base : Claim → Prop
  premise : Rule → Claim → Prop
  result : Rule → Claim
  inputs : Token → Claim → Prop
  output : Token → Claim
  rank : Token → Nat

abbrev old (k : EarlierCalculus) (b : k.Claim → Prop) (c : k.Claim) : Prop :=
  PriorProof b k.premise k.result c

abbrev extended (k : EarlierCalculus) (b : k.Claim → Prop)
    (n : Nat) (c : k.Claim) : Prop :=
  RankedUse b k.premise k.result k.inputs k.output k.rank n c

def LocalDerivations (k : EarlierCalculus) : Prop :=
  ∀ t, extended k (fun c => k.base c ∨ k.inputs t c) (k.rank t) (k.output t)

def Preserves (k : EarlierCalculus) : Prop :=
  ∀ n (ctx : k.Claim → Prop) c,
    extended k (fun x => k.base x ∨ ctx x) n c →
    old k (fun x => k.base x ∨ ctx x) c

def EstablishedMaterials (k : EarlierCalculus) : Prop :=
  ∀ t, (∀ c, ¬ k.inputs t c) → old k k.base (k.output t)

def RecoversActualSources (k : EarlierCalculus) : Prop :=
  ∀ (roots : k.Claim → Prop), (∀ c, k.base c → old k roots c) →
    LocalDerivations k → ∀ (n : Nat) (I : Type) (claim : I → k.Claim),
    (∀ i, extended k (fun c => k.base c ∨ False) n (claim i)) →
    ∀ i, old k roots (claim i)

theorem actual_family_recovers_roots (k : EarlierCalculus) :
    RecoversActualSources k := by
  intro roots basis cert n I claim proofs i
  have prior := erase_ranked_uses_in_every_context cert n
    (fun _ => False) (claim i) (proofs i)
  apply substitute_prior_base (proof := prior)
  intro c h
  cases h with
  | inl hb => exact basis c hb
  | inr hf => exact False.elim hf

inductive EvidenceRole : Type where
  | material
  | coverage
  | failure
  | refutation

theorem all_roles_iff_each_actual_source (I : Type)
    (role : I → EvidenceRole) (supported : I → Prop) :
    (∀ i, supported i) ↔
      (∀ i, role i = .material → supported i) ∧
      (∀ i, role i = .coverage → supported i) ∧
      (∀ i, role i = .failure → supported i) ∧
      (∀ i, role i = .refutation → supported i) := by
  constructor
  · intro all
    exact ⟨fun i _ => all i, fun i _ => all i,
      fun i _ => all i, fun i _ => all i⟩
  · intro separate i
    cases h : role i with
    | material => exact separate.1 i h
    | coverage => exact separate.2.1 i h
    | failure => exact separate.2.2.1 i h
    | refutation => exact separate.2.2.2 i h

def CoverageLaw : Prop :=
  ∀ (Case Branch : Type) (domain law : Case → Prop) (failure : Branch → Case → Prop),
    ((∀ x, domain x → law x ∨ ∃ b, failure b x) →
      ∀ x, domain x → ¬ law x → (∀ b, ¬ failure b x) → False) ∧
    ((∀ b x, domain x → failure b x → False) →
      ((∀ x, domain x → law x ∨ ∃ b, failure b x) ↔
        (∀ x, domain x → law x)))

def FailureLaw : Prop :=
  ∀ (Case Condition : Type) (law : Case → Prop) (conditions : Condition → Case → Prop),
    (∀ x, law x → ∀ j, conditions j x) →
      ∀ x, (∃ j, ¬ conditions j x) → ¬ law x

-- The eight expressions below are stated using the previous calculus and
-- actual rule derivations. Their proofs precede the introduction of any
-- of the eight name tokens. They are metatheoretic laws, not claims that
-- an arbitrary purported coverage or failure witness is already proved.
inductive MaterialKind : Type where
  | language
  | material
  | coverage
  | failure
  | independence
  | deletion
  | preservation
  | star

def ExpandedMaterial : MaterialKind → Prop
  | .language =>
      ∀ (k : EarlierCalculus) (t : k.Token) (n : Nat),
        n ≤ k.rank t → ¬ k.rank t < n
  | .material =>
      ∀ k : EarlierCalculus, LocalDerivations k → EstablishedMaterials k
  | .coverage => CoverageLaw ∧ ¬ (∀ p q : Prop, ¬ q → p)
  | .failure => FailureLaw
  | .independence =>
      (∀ k : EarlierCalculus, RecoversActualSources k) ∧
      (∀ (I : Type) (role : I → EvidenceRole) (supported : I → Prop),
        (∀ i, supported i) ↔
          (∀ i, role i = .material → supported i) ∧
          (∀ i, role i = .coverage → supported i) ∧
          (∀ i, role i = .failure → supported i) ∧
          (∀ i, role i = .refutation → supported i))
  | .deletion => ∀ k : EarlierCalculus, LocalDerivations k → Preserves k
  | .preservation =>
      ∀ k : EarlierCalculus,
        (Preserves k ↔ LocalDerivations k) ∧
        (∀ n (ctx : k.Claim → Prop) c,
          old k (fun x => k.base x ∨ ctx x) c →
          extended k (fun x => k.base x ∨ ctx x) n c)
  | .star =>
      ∀ k : EarlierCalculus, LocalDerivations k →
        EstablishedMaterials k ∧ RecoversActualSources k ∧ Preserves k

theorem expanded_material_proof (kind : MaterialKind) : ExpandedMaterial kind := by
  cases kind with
  | language =>
    intro k t n h
    exact Nat.not_lt_of_ge h
  | material =>
    intro k cert t nullary
    exact nullary_material_is_established cert t nullary
  | coverage =>
    refine ⟨?_, mere_negative_branch_does_not_establish_positive⟩
    intro Case Branch domain law failure
    constructor
    · intro coverage x hx noLaw noFailure
      exact coverage_refutes_outside coverage x hx noLaw noFailure
    · intro refute
      exact coverage_iff_material_after_refutations refute
  | failure =>
    intro Case Condition law conditions necessity x witness
    obtain ⟨j, h⟩ := witness
    exact actual_failure_of_condition necessity x j h
  | independence =>
    exact ⟨actual_family_recovers_roots, all_roles_iff_each_actual_source⟩
  | deletion =>
    intro k cert
    exact erase_ranked_uses_in_every_context cert
  | preservation =>
    intro k
    constructor
    · exact exact_contextual_preservation_criterion
    · intro n ctx c proof
      exact retain_prior_in_ranked_use k.inputs k.output k.rank n proof
  | star =>
    intro k cert
    exact ⟨fun t h => nullary_material_is_established cert t h,
      actual_family_recovers_roots k, erase_ranked_uses_in_every_context cert⟩

-- Every element of the actual earlier basis is supported by one of the
-- eight proved expanded formulas, rather than being granted as an axiom.
def MaterialBasis (p : Prop) : Prop := ∃ kind, p = ExpandedMaterial kind

theorem material_basis_sound {p : Prop} (h : MaterialBasis p) : p := by
  obtain ⟨kind, eq⟩ := h
  rw [eq]
  exact expanded_material_proof kind

inductive OrdinaryRule : Type where
  | applyImp (p q : Prop)
  | join (p q : Prop)
  | left (p q : Prop)
  | right (p q : Prop)

def ordinaryPremise : OrdinaryRule → Prop → Prop
  | .applyImp p q, c => c = p ∨ c = (p → q)
  | .join p q, c => c = p ∨ c = q
  | .left p q, c => c = (p ∧ q)
  | .right p q, c => c = (p ∧ q)

def ordinaryResult : OrdinaryRule → Prop
  | .applyImp _ q => q
  | .join p q => p ∧ q
  | .left p _ => p
  | .right _ q => q

theorem ordinary_rule_sound (r : OrdinaryRule)
    (h : ∀ p, ordinaryPremise r p → p) : ordinaryResult r := by
  cases r with
  | applyImp p q => exact (h (p → q) (Or.inr rfl)) (h p (Or.inl rfl))
  | join p q => exact ⟨h p (Or.inl rfl), h q (Or.inr rfl)⟩
  | left p q => exact (h (p ∧ q) rfl).1
  | right p q => exact (h (p ∧ q) rfl).2

theorem material_prior_sound {p : Prop}
    (proof : PriorProof MaterialBasis ordinaryPremise ordinaryResult p) : p := by
  induction proof with
  | given h => exact material_basis_sound h
  | inferred r _ ih => exact ordinary_rule_sound r ih

def introductionRank : MaterialKind → Nat
  | .language => 1
  | .material => 2
  | .coverage => 3
  | .failure => 4
  | .independence => 5
  | .deletion => 6
  | .preservation => 7
  | .star => 8

-- These are name tokens only. Their premises are empty because their
-- actual propositions have already been proved, not because some
-- material or epistemic prerequisite has been omitted.
def nameInputs (_ : MaterialKind) (_ : Prop) : Prop := False

theorem eight_explicit_local_derivations :
    ∀ kind, RankedUse (fun p => MaterialBasis p ∨ nameInputs kind p)
      ordinaryPremise ordinaryResult nameInputs ExpandedMaterial introductionRank
      (introductionRank kind) (ExpandedMaterial kind) := by
  intro kind
  exact .given (Or.inl ⟨kind, rfl⟩)

theorem every_named_material_has_prior_derivation (kind : MaterialKind) :
    PriorProof MaterialBasis ordinaryPremise ordinaryResult (ExpandedMaterial kind) :=
  nullary_material_is_established eight_explicit_local_derivations kind (fun _ h => h)

theorem every_named_material_has_actual_witness (kind : MaterialKind) :
    ExpandedMaterial kind :=
  material_prior_sound (every_named_material_has_prior_derivation kind)

-- The positive proof is already present before this reductio. Thus
-- neither the split nor the refutation is used to assume the material.
theorem material_split_and_refutation (kind : MaterialKind) :
    (ExpandedMaterial kind ∨ ¬ ExpandedMaterial kind) ∧
    (¬ ExpandedMaterial kind → False) := by
  have prior := every_named_material_has_actual_witness kind
  exact ⟨Or.inl prior, fun denied => denied prior⟩

theorem no_outside_material_split (kind : MaterialKind)
    (outsidePositive : ¬ ExpandedMaterial kind)
    (outsideNegative : ¬ ¬ ExpandedMaterial kind) : False :=
  outsideNegative outsidePositive

end WaslFasl.PreliminariesOneMaterialWitnesses
namespace WaslFasl.PreliminariesOneMaterialWitnesses

inductive SourceTrace : Type where
  | leaf
  | single (child : SourceTrace)
  | joint (left right : SourceTrace)

def traceLevel : SourceTrace → Nat
  | .leaf => 0
  | .single x => Nat.succ (traceLevel x)
  | .joint x y => Nat.succ (traceLevel x + traceLevel y)

inductive TraceEdge : SourceTrace → SourceTrace → Prop where
  | single (x : SourceTrace) : TraceEdge x (.single x)
  | left (x y : SourceTrace) : TraceEdge x (.joint x y)
  | right (x y : SourceTrace) : TraceEdge y (.joint x y)

private theorem le_sum_left (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ b ih => exact Nat.le.step ih

private theorem le_sum_right (a b : Nat) : b ≤ a + b := by
  induction b with
  | zero => exact Nat.zero_le a
  | succ b ih => exact Nat.succ_le_succ ih

theorem trace_edge_strict {a b : SourceTrace} (h : TraceEdge a b) :
    traceLevel a < traceLevel b := by
  cases h with
  | single _ => exact Nat.lt_succ_self _
  | left _ _ => exact Nat.succ_le_succ (le_sum_left _ _)
  | right _ _ => exact Nat.succ_le_succ (le_sum_right _ _)

inductive TracePath : SourceTrace → SourceTrace → Prop where
  | edge {a b} : TraceEdge a b → TracePath a b
  | trans {a b c} : TracePath a b → TracePath b c → TracePath a c

theorem trace_path_strict {a b : SourceTrace} (h : TracePath a b) :
    traceLevel a < traceLevel b := by
  induction h with
  | edge h => exact trace_edge_strict h
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem own_material_use_cycle_impossible {a b c : SourceTrace}
    (materialBeforeIntro : TracePath a b) (introBeforeUse : TracePath b c)
    (useBeforeMaterial : TracePath c a) : False :=
  Nat.lt_irrefl _ (Nat.lt_trans (trace_path_strict materialBeforeIntro)
    (Nat.lt_trans (trace_path_strict introBeforeUse) (trace_path_strict useBeforeMaterial)))

end WaslFasl.PreliminariesOneMaterialWitnesses


namespace WaslFasl.PreliminariesTwoGrantProvenance

open WaslFasl.PreliminariesZeroRevision

universe st cx ct gr

variable {State : Type st} {Context : Type cx} {Content : Type ct}
  {Grade : Type gr} {Node : Type}

/-- Only a certified occurrence of a source is a transfer edge. -/
inductive GrantEdge (laws : Laws State Context Content Grade) (k : Context) :
    ProposedDerivation State → ProposedDerivation State → Prop where
  | first {target first remaining} :
      Valid laws k (.sourced target first remaining) →
      GrantEdge laws k first (.sourced target first remaining)
  | other {target first remaining part} :
      Valid laws k (.sourced target first remaining) →
      part ∈ remaining →
      GrantEdge laws k part (.sourced target first remaining)

inductive GrantPath (laws : Laws State Context Content Grade) (k : Context) :
    ProposedDerivation State → ProposedDerivation State → Prop where
  | same (proof : ProposedDerivation State) : GrantPath laws k proof proof
  | along {root middle result} :
      GrantPath laws k root middle → GrantEdge laws k middle result →
      GrantPath laws k root result

theorem direct_grant_has_no_incoming
    {laws : Laws State Context Content Grade} {k : Context}
    {input : ProposedDerivation State} {target : State} :
    ¬ GrantEdge laws k input (.original target) := by
  intro edge
  cases edge

theorem certified_grant_reaches_direct_ground
    {laws : Laws State Context Content Grade} {k : Context}
    {proof : ProposedDerivation State} (checked : Valid laws k proof) :
    ∃ root : State, laws.originalGround k root ∧
      GrantPath laws k (.original root) proof := by
  induction checked with
  | original target ground =>
      exact ⟨target, ground, .same _⟩
  | sourced target first remaining firstChecked remainingChecked admissible admits jurisdiction authorizes ihFirst ihRemaining =>
      obtain ⟨root, ground, path⟩ := ihFirst
      have certified : Valid laws k (.sourced target first remaining) :=
        .sourced target first remaining firstChecked remainingChecked admissible admits jurisdiction authorizes
      exact ⟨root, ground, .along path (.first certified)⟩

theorem entitled_has_certified_direct_ground
    {laws : Laws State Context Content Grade} {k : Context} {target : State}
    (entitlement : Entitled laws k target) :
    ∃ (proof : ProposedDerivation State) (root : State),
      proof.target = target ∧ Valid laws k proof ∧ laws.originalGround k root ∧
      GrantPath laws k (.original root) proof ∧
      (∀ input, ¬ GrantEdge laws k input (.original root)) := by
  obtain ⟨proof, sameTarget, checked⟩ := entitlement
  obtain ⟨root, ground, path⟩ := certified_grant_reaches_direct_ground checked
  exact ⟨proof, root, sameTarget, checked, ground, path, fun _ => direct_grant_has_no_incoming⟩

def ImageEdge (laws : Laws State Context Content Grade) (k : Context)
    (project : ProposedDerivation State → Node) (a b : Node) : Prop :=
  ∃ input output, GrantEdge laws k input output ∧ project input = a ∧ project output = b

def SourcedFiber (laws : Laws State Context Content Grade) (k : Context)
    (project : ProposedDerivation State → Node) (b : Node) : Prop :=
  ∃ target first remaining, Valid laws k (.sourced target first remaining) ∧
    project (.sourced target first remaining) = b

theorem incoming_image_iff_sourced_fiber
    (laws : Laws State Context Content Grade) (k : Context)
    (project : ProposedDerivation State → Node) (b : Node) :
    (∃ a, ImageEdge laws k project a b) ↔ SourcedFiber laws k project b := by
  constructor
  · rintro ⟨_, input, output, edge, _, hit⟩
    cases edge with
    | first checked => exact ⟨_, _, _, checked, hit⟩
    | other checked _ => exact ⟨_, _, _, checked, hit⟩
  · rintro ⟨target, first, remaining, checked, hit⟩
    exact ⟨project first, first, .sourced target first remaining, .first checked, rfl, hit⟩

theorem no_incoming_image_iff_no_sourced_fiber
    (laws : Laws State Context Content Grade) (k : Context)
    (project : ProposedDerivation State → Node) (b : Node) :
    (∀ a, ¬ ImageEdge laws k project a b) ↔ ¬ SourcedFiber laws k project b := by
  constructor
  · intro noIncoming sourced
    obtain ⟨a, edge⟩ := (incoming_image_iff_sourced_fiber laws k project b).mpr sourced
    exact noIncoming a edge
  · intro noSourced a edge
    exact noSourced ((incoming_image_iff_sourced_fiber laws k project b).mp ⟨a, edge⟩)

theorem grant_path_preserved_by_projection
    {laws : Laws State Context Content Grade} {k : Context}
    (project : ProposedDerivation State → Node)
    {root result : ProposedDerivation State} (path : GrantPath laws k root result) :
    WaslFasl.PreliminariesTwoAudit.Reaches
      (ImageEdge laws k project) (project root) (project result) := by
  induction path with
  | same => exact .same
  | along _ edge ih => exact .along ih ⟨_, _, edge, rfl, rfl⟩

end WaslFasl.PreliminariesTwoGrantProvenance


namespace WaslFasl.PreliminariesTwoDeletionAudit

open WaslFasl.PreliminariesTwoAudit

def Rooted {Node : Type} (right : Node → Prop) (link : Node → Node → Prop)
    (item : Node) : Prop :=
  ∃ root, NonTransferredRight link right root ∧ Reaches link root item

def CentralConclusion {Node : Type} (right used : Node → Prop)
    (link : Node → Node → Prop) : Prop :=
  ∀ item, used item → right item → Rooted right link item

def FoundationalFootprint {Node : Type} (right used : Node → Prop)
    (link : Node → Node → Prop) : Prop :=
  ∀ item, used item → right item →
    ∃ root, NonTransferredRight link right root ∧ used root ∧ Reaches link root item

theorem used_path_retains_source {Node : Type} {used : Node → Prop}
    {link : Node → Node → Prop}
    (retains : ∀ source target, link source target → used target → used source)
    {root item : Node} (path : Reaches link root item) (inside : used item) :
    used root := by
  induction path with
  | same => exact inside
  | along _ edge ih => exact ih (retains _ _ edge inside)

theorem central_conclusion_iff_foundational_footprint {Node : Type}
    (right used : Node → Prop) (link : Node → Node → Prop)
    (retains : ∀ source target, link source target → used target → used source) :
    CentralConclusion right used link ↔ FoundationalFootprint right used link := by
  constructor
  · intro founded item inside actual
    obtain ⟨root, independent, path⟩ := founded item inside actual
    exact ⟨root, independent, used_path_retains_source retains path inside, path⟩
  · intro closed item inside actual
    obtain ⟨root, independent, _, path⟩ := closed item inside actual
    exact ⟨root, independent, path⟩

/-- Independent of M8: the pure, nonempty-source transfer rules by themselves
do not entail a particular right, including in a branching network. -/
theorem pure_transport_obligation_independent {Node Rule : Type}
    (source : Rule → Node → Prop) (target : Rule → Node)
    (nonempty : ∀ r, ∃ p, source r p) (item : Node) :
    ¬ JointConsequence (fun _ => False) source target item := by
  intro forced
  exact forced (fun _ => False) (fun _ impossible => impossible)
    (fun rule all => by
      obtain ⟨p, member⟩ := nonempty rule
      exact all p member)

/-- Two operative profiles; the content is the node itself in both contexts.
The evaluator depends on the source's actual acceptance value. -/
def profile (context : Bool) (_ : Nat) : Bool := context

def evaluate (input : Nat → Bool) (node : Nat) : Bool := input (node + 1)

def rightAt (context : Bool) (node : Nat) : Prop :=
  evaluate (profile context) node = true

def rejectAt (context : Bool) (node : Nat) : Prop :=
  evaluate (profile context) node = false

def replaceAt (input : Nat → Bool) (source : Nat) (value : Bool) (node : Nat) : Bool :=
  if node = source then value else input node

theorem replace_preserves_other_inputs (input : Nat → Bool) (source node : Nat)
    (value : Bool) (different : node ≠ source) :
    replaceAt input source value node = input node := by
  exact if_neg different

theorem source_has_actual_effect (node : Nat) :
    evaluate (replaceAt (profile true) (node + 1) false) node ≠
      evaluate (profile true) node := by
  have computed : replaceAt (profile true) (node + 1) false (node + 1) = false :=
    if_pos rfl
  intro equal
  have conflict : false = true := computed.symm.trans equal
  cases conflict

theorem operative_profiles_are_exact (context : Bool) (node : Nat) :
    evaluate (profile context) node = profile context node := rfl

theorem same_content_can_change_posture (node : Nat) :
    rightAt true node ∧ rejectAt false node := ⟨rfl, rfl⟩

theorem no_joint_acceptance_and_rejection (context : Bool) (node : Nat) :
    ¬ (rightAt context node ∧ rejectAt context node) := by
  rintro ⟨accepts, rejects⟩
  have conflict : true = false := accepts.symm.trans rejects
  cases conflict

theorem exact_transfer_on_every_profile (context : Bool) :
    ConditionalTransfers earlierTransfer (rightAt context) := by
  intro input output _
  exact Iff.rfl

theorem operative_right_requires_its_source (context : Bool) (node : Nat) :
    rightAt context node → rightAt context (node + 1) := id

theorem no_origin_in_positive_profile :
    ¬ ∃ root, NonTransferredRight earlierTransfer (rightAt true) root := by
  rintro ⟨root, _, noSource⟩
  exact noSource (root + 1) rfl

theorem local_operativity_does_not_supply_central_conclusion :
    ¬ CentralConclusion (rightAt true) (fun _ => True) earlierTransfer := by
  intro founded
  obtain ⟨root, independent, _⟩ := founded 0 True.intro rfl
  exact no_origin_in_positive_profile ⟨root, independent⟩

theorem source_closed_footprint_without_foundational_closure :
    (∀ (source target : Nat), earlierTransfer source target → True → True) ∧
      ¬ FoundationalFootprint (rightAt true) (fun _ => True) earlierTransfer := by
  constructor
  · intro _ _ _ _
    exact True.intro
  · intro closure
    exact local_operativity_does_not_supply_central_conclusion
      ((central_conclusion_iff_foundational_footprint (rightAt true)
        (fun _ => True) earlierTransfer (fun _ _ _ _ => True.intro)).mpr closure)

end WaslFasl.PreliminariesTwoDeletionAudit


namespace WaslFasl.PreliminariesTwoGradingReconstruction

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit (Rooted)

abbrev Profile (Node : Type) := Node → Bool

structure Criterion (Node : Type) where
  acceptance : Profile Node → Node → Nat
  rejection : Profile Node → Node → Nat

def HasRight {Node : Type} (law : Criterion Node) (p : Profile Node)
    (n : Node) : Prop := law.rejection p n < law.acceptance p n

def Zero {Node : Type} : Profile Node := fun _ => false

def MonotoneRight {Node : Type} (law : Criterion Node) : Prop :=
  ∀ p q : Profile Node, (∀ n, p n = true → q n = true) →
    ∀ n, HasRight law p n → HasRight law q n

def ExactOnAncestors {Node : Type} (law : Criterion Node)
    (link : Node → Node → Prop) (target : Node) (p : Profile Node) : Prop :=
  ∀ n, Reaches link n target → (p n = true ↔ HasRight law p n)

/-- Removal may affect a jointly necessary group, not just one input.
    The condition is scoped to one operative grant direction. -/
def OperativeRemoval {Node : Type} (law : Criterion Node)
    (actual : Profile Node) (link : Node → Node → Prop) : Prop :=
  ∀ s t, link s t → HasRight law actual t →
    ∃ p : Profile Node, p s = false ∧
      (∀ n, p n = true → actual n = true) ∧ ¬ HasRight law p t

theorem zero_below_every_profile {Node : Type} (p : Profile Node) :
    ∀ n, (Zero : Profile Node) n = true → p n = true := by
  intro n impossible
  cases impossible

theorem zero_right_excludes_operating_transfer {Node : Type}
    {law : Criterion Node} {actual : Profile Node} {link : Node → Node → Prop}
    (monotone : MonotoneRight law) (removal : OperativeRemoval law actual link)
    {target : Node} (holds : HasRight law actual target)
    (zeroRight : HasRight law Zero target) :
    ∀ s, ¬ link s target := by
  intro s edge
  obtain ⟨p, _, _, notRight⟩ := removal s target edge holds
  exact notRight (monotone Zero p (zero_below_every_profile p) target zeroRight)

theorem actual_right_on_all_ancestors {Node : Type}
    {right : Node → Prop} {link : Node → Node → Prop}
    (sourceRight : ∀ s t, link s t → right t → right s)
    {n target : Node} (path : Reaches link n target) (holds : right target) :
    right n := by
  induction path with
  | same => exact holds
  | along _ edge ih => exact ih (sourceRight _ _ edge holds)

theorem root_absence_forces_zero_exact_on_ancestors {Node : Type}
    {law : Criterion Node} {actual : Profile Node} {link : Node → Node → Prop}
    (monotone : MonotoneRight law) (removal : OperativeRemoval law actual link)
    (sourceRight : ∀ s t, link s t → HasRight law actual t → HasRight law actual s)
    {target : Node} (holds : HasRight law actual target)
    (noRoot : ¬ Rooted (HasRight law actual) link target) :
    ExactOnAncestors law link target Zero := by
  intro n path
  constructor
  · intro impossible
    cases impossible
  · intro zeroRight
    have actualRight := actual_right_on_all_ancestors sourceRight path holds
    exact False.elim (noRoot ⟨n, ⟨actualRight,
      zero_right_excludes_operating_transfer monotone removal actualRight zeroRight⟩, path⟩)

theorem actual_and_zero_disagree_at_target {Node : Type}
    {law : Criterion Node} {actual : Profile Node} {link : Node → Node → Prop}
    {target : Node} (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target) : actual target ≠ Zero target := by
  have positive := (actualExact target .same).mpr holds
  intro same
  have impossible : false = true := same.symm.trans positive
  cases impossible

theorem criterion_determinacy_gives_root_double_negation {Node : Type}
    {law : Criterion Node} {actual : Profile Node} {link : Node → Node → Prop}
    (monotone : MonotoneRight law) (removal : OperativeRemoval law actual link)
    (sourceRight : ∀ s t, link s t → HasRight law actual t → HasRight law actual s)
    {target : Node} (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target)
    (determinate : ∀ p, ExactOnAncestors law link target p → p target = actual target) :
    ¬ ¬ Rooted (HasRight law actual) link target := by
  intro noRoot
  have zeroExact := root_absence_forces_zero_exact_on_ancestors monotone removal
    sourceRight holds noRoot
  exact actual_and_zero_disagree_at_target actualExact holds (determinate Zero zeroExact).symm

theorem criterion_determinacy_gives_root {Node : Type}
    {law : Criterion Node} {actual : Profile Node} {link : Node → Node → Prop}
    (monotone : MonotoneRight law) (removal : OperativeRemoval law actual link)
    (sourceRight : ∀ s t, link s t → HasRight law actual t → HasRight law actual s)
    {target : Node} (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target)
    (determinate : ∀ p, ExactOnAncestors law link target p → p target = actual target)
    (split : Rooted (HasRight law actual) link target ∨
      ¬ Rooted (HasRight law actual) link target) :
    Rooted (HasRight law actual) link target := by
  cases split with
  | inl root => exact root
  | inr noRoot =>
    exact False.elim (criterion_determinacy_gives_root_double_negation monotone removal
      sourceRight actualExact holds determinate noRoot)

/-- Any extra condition that selects the actual positive profile must
    do work beyond the exact local equations on a rootless ancestor cone. -/
theorem additional_selector_is_not_entailed_by_local_laws {Node : Type}
    {law : Criterion Node} {actual : Profile Node} {link : Node → Node → Prop}
    (monotone : MonotoneRight law) (removal : OperativeRemoval law actual link)
    (sourceRight : ∀ s t, link s t → HasRight law actual t → HasRight law actual s)
    {target : Node} (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target)
    (noRoot : ¬ Rooted (HasRight law actual) link target)
    (selector : Profile Node → Prop)
    (determinate : ∀ p, ExactOnAncestors law link target p → selector p →
      p target = actual target) :
    ¬ (∀ p, ExactOnAncestors law link target p → selector p) := by
  intro allExact
  have zeroExact := root_absence_forces_zero_exact_on_ancestors monotone removal
    sourceRight holds noRoot
  exact actual_and_zero_disagree_at_target actualExact holds
    (determinate Zero zeroExact (allExact Zero zeroExact)).symm

end WaslFasl.PreliminariesTwoGradingReconstruction


namespace WaslFasl.PreliminariesTwoDeterminacyAudit

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit (Rooted)
open WaslFasl.PreliminariesTwoGradingReconstruction

/-- A weaker replacement for full uniqueness: exclude the null assignment
by material that is preserved independently of the rights being tested. -/
theorem independent_material_exclusion_gives_root {Node : Type}
    {law : Criterion Node} {actual : Profile Node} {link : Node → Node → Prop}
    (monotone : MonotoneRight law) (removal : OperativeRemoval law actual link)
    (sourceRight : ∀ s t, link s t → HasRight law actual t → HasRight law actual s)
    {target : Node} (holds : HasRight law actual target)
    (material : Profile Node → Prop)
    (actualMaterial : material actual)
    (preserveMaterial : material actual → material WaslFasl.PreliminariesTwoGradingReconstruction.Zero)
    (exclude : ExactOnAncestors law link target WaslFasl.PreliminariesTwoGradingReconstruction.Zero → material WaslFasl.PreliminariesTwoGradingReconstruction.Zero → False)
    (split : Rooted (HasRight law actual) link target ∨
      ¬ Rooted (HasRight law actual) link target) :
    Rooted (HasRight law actual) link target := by
  cases split with
  | inl root => exact root
  | inr absent =>
    exact False.elim (exclude
      (root_absence_forces_zero_exact_on_ancestors monotone removal sourceRight holds absent)
      (preserveMaterial actualMaterial))

def nextCriterion : Criterion Nat where
  acceptance p n := (p (n + 1)).toNat
  rejection _ _ := 0

def positive : Profile Nat := fun _ => true

theorem next_right_iff (p : Profile Nat) (n : Nat) :
    HasRight nextCriterion p n ↔ p (n + 1) = true := by
  change 0 < (p (n + 1)).toNat ↔ p (n + 1) = true
  cases p (n + 1) with
  | false =>
    exact ⟨fun h => False.elim (Nat.lt_irrefl 0 h), fun h => by cases h⟩
  | true =>
    exact ⟨fun _ => rfl, fun _ => Nat.zero_lt_succ 0⟩

def Exact (p : Profile Nat) : Prop :=
  ∀ n, p n = true ↔ HasRight nextCriterion p n

def SomeRight (p : Profile Nat) : Prop :=
  ∃ n, HasRight nextCriterion p n

theorem exact_next {p : Profile Nat} (exactly : Exact p) (n : Nat) :
    p n = true ↔ p (n + 1) = true :=
  (exactly n).trans (next_right_iff p n)

theorem exact_positive_at_zero {p : Profile Nat} (exactly : Exact p)
    (n : Nat) (member : p n = true) : p 0 = true := by
  induction n with
  | zero => exact member
  | succ n ih => exact ih ((exact_next exactly n).mpr member)

theorem nonempty_exact_determines_every_value {p : Profile Nat}
    (exactly : Exact p) (nonempty : SomeRight p) : ∀ n, p n = true := by
  obtain ⟨n, right⟩ := nonempty
  have zero := exact_positive_at_zero exactly n ((exactly n).mpr right)
  intro k
  induction k with
  | zero => exact zero
  | succ k ih => exact (exact_next exactly k).mp ih

theorem exact_positive : Exact positive := by
  intro n
  exact (Iff.rfl : positive n = true ↔ positive (n + 1) = true).trans
    (next_right_iff positive n).symm

theorem exact_zero : Exact WaslFasl.PreliminariesTwoGradingReconstruction.Zero := by
  intro n
  exact (Iff.rfl : (WaslFasl.PreliminariesTwoGradingReconstruction.Zero : Profile Nat) n = true ↔ WaslFasl.PreliminariesTwoGradingReconstruction.Zero (n + 1) = true).trans
    (next_right_iff WaslFasl.PreliminariesTwoGradingReconstruction.Zero n).symm

theorem positive_right (n : Nat) : HasRight nextCriterion positive n :=
  (next_right_iff positive n).mpr rfl

theorem zero_has_no_right (n : Nat) : ¬ HasRight nextCriterion WaslFasl.PreliminariesTwoGradingReconstruction.Zero n := by
  intro h
  have impossible : false = true := (next_right_iff WaslFasl.PreliminariesTwoGradingReconstruction.Zero n).mp h
  cases impossible

theorem next_monotone : MonotoneRight nextCriterion := by
  intro p q includes n right
  exact (next_right_iff q n).mpr (includes _ ((next_right_iff p n).mp right))

theorem next_removal : OperativeRemoval nextCriterion positive earlierTransfer := by
  intro s t _ _
  exact ⟨WaslFasl.PreliminariesTwoGradingReconstruction.Zero, rfl, fun n _ => rfl, zero_has_no_right t⟩

theorem positive_source_right (s t : Nat) (_ : earlierTransfer s t)
    (_ : HasRight nextCriterion positive t) : HasRight nextCriterion positive s :=
  positive_right s

theorem positive_has_no_root (target : Nat) :
    ¬ Rooted (HasRight nextCriterion positive) earlierTransfer target := by
  rintro ⟨root, ⟨_, noSource⟩, _⟩
  exact noSource (root + 1) rfl

/-- Nonemptiness, the formal consequence of demanding a right in an actual
binding judgment, singles out the positive solution. It does not supply
an independently grounded right. This tests a proposed bridge, not all
the book's normative conditions. -/
theorem determinate_among_nonempty_exact_profiles_without_root :
    Exact positive ∧ SomeRight positive ∧ Exact WaslFasl.PreliminariesTwoGradingReconstruction.Zero ∧
    (∀ p, Exact p → SomeRight p → ∀ n, p n = positive n) ∧
    MonotoneRight nextCriterion ∧
    OperativeRemoval nextCriterion positive earlierTransfer ∧
    (∀ target, ¬ Rooted (HasRight nextCriterion positive) earlierTransfer target) := by
  exact ⟨exact_positive, ⟨0, positive_right 0⟩, exact_zero,
    fun p exactP some n => nonempty_exact_determines_every_value exactP some n,
    next_monotone, next_removal, positive_has_no_root⟩

theorem nonemptiness_not_preserved_under_right_removal :
    SomeRight positive ∧ ¬ SomeRight WaslFasl.PreliminariesTwoGradingReconstruction.Zero := by
  refine ⟨⟨0, positive_right 0⟩, ?_⟩
  rintro ⟨n, h⟩
  exact zero_has_no_right n h

end WaslFasl.PreliminariesTwoDeterminacyAudit


namespace WaslFasl.PreliminariesTwoGrantNecessity

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit (Rooted)
open WaslFasl.PreliminariesTwoGradingReconstruction
abbrev NullProfile {Node : Type} : Profile Node :=
  WaslFasl.PreliminariesTwoGradingReconstruction.Zero

/-- An actual transfer is considered in its own grant direction.
    A result that is retained in another direction is not the same grant. -/
def NecessarySource {Node : Type} (law : Criterion Node)
    (link : Node → Node → Prop) : Prop :=
  ∀ s t, link s t → ∀ p : Profile Node, HasRight law p t → p s = true

theorem null_right_excludes_source {Node : Type}
    {law : Criterion Node} {link : Node → Node → Prop}
    (necessary : NecessarySource law link) {n : Node}
    (holds : HasRight law NullProfile n) : ∀ s, ¬ link s n := by
  intro s edge
  have impossible : false = true := necessary s n edge NullProfile holds
  cases impossible


theorem join_paths {Node : Type} {link : Node → Node → Prop}
    {a b c : Node} (first : Reaches link a b) (second : Reaches link b c) :
    Reaches link a c := by
  induction second with
  | same => exact first
  | along _ edge ih => exact .along ih edge

theorem ancestor_right_with_suffix {Node : Type}
    {law : Criterion Node} {link : Node → Node → Prop}
    {actual : Profile Node} {target a b : Node}
    (necessary : NecessarySource law link)
    (exactly : ExactOnAncestors law link target actual)
    (path : Reaches link a b) :
    Reaches link b target → HasRight law actual b → HasRight law actual a := by
  induction path with
  | same => exact fun _ h => h
  | along previous edge ih =>
    intro suffix holds
    have extended := join_paths (Reaches.along Reaches.same edge) suffix
    exact ih extended ((exactly _ extended).mp (necessary _ _ edge actual holds))

theorem null_exact_without_root {Node : Type}
    {law : Criterion Node} {link : Node → Node → Prop}
    {actual : Profile Node} {target : Node}
    (necessary : NecessarySource law link)
    (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target)
    (noRoot : ¬ Rooted (HasRight law actual) link target) :
    ExactOnAncestors law link target NullProfile := by
  intro n path
  constructor
  · intro impossible
    cases impossible
  · intro right
    have actualRight :=
      ancestor_right_with_suffix necessary actualExact path Reaches.same holds
    exact False.elim (noRoot ⟨n, ⟨actualRight,
      null_right_excludes_source necessary right⟩, path⟩)

theorem null_exclusion_without_monotonicity {Node : Type}
    {law : Criterion Node} {link : Node → Node → Prop}
    {actual : Profile Node} {target : Node}
    (necessary : NecessarySource law link)
    (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target)
    (excluded : ¬ ExactOnAncestors law link target NullProfile)
    (split : Rooted (HasRight law actual) link target ∨
      ¬ Rooted (HasRight law actual) link target) :
    Rooted (HasRight law actual) link target := by
  cases split with
  | inl rooted => exact rooted
  | inr absent =>
    exact False.elim (excluded (null_exact_without_root necessary actualExact holds absent))

/-- It suffices that the actual right is warranted by every exact valuation
of the same material, rather than that all their values are unique. -/
theorem sufficient_material_gives_root {Node : Type}
    {law : Criterion Node} {link : Node → Node → Prop}
    {actual : Profile Node} {target : Node}
    (necessary : NecessarySource law link)
    (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target)
    (sufficient : ∀ p, ExactOnAncestors law link target p → HasRight law p target)
    (split : Rooted (HasRight law actual) link target ∨
      ¬ Rooted (HasRight law actual) link target) :
    Rooted (HasRight law actual) link target := by
  apply null_exclusion_without_monotonicity necessary actualExact holds _ split
  intro exactNull
  have impossible : false = true :=
    (exactNull target Reaches.same).mpr (sufficient NullProfile exactNull)
  cases impossible

/-- The alternative is exhaustive without imposing a shape on the network. -/
theorem root_or_null_exact {Node : Type}
    {law : Criterion Node} {link : Node → Node → Prop}
    {actual : Profile Node} {target : Node}
    (necessary : NecessarySource law link)
    (actualExact : ExactOnAncestors law link target actual)
    (holds : HasRight law actual target)
    (split : Rooted (HasRight law actual) link target ∨
      ¬ Rooted (HasRight law actual) link target) :
    Rooted (HasRight law actual) link target ∨
      ExactOnAncestors law link target NullProfile := by
  cases split with
  | inl yes => exact Or.inl yes
  | inr no => exact Or.inr (null_exact_without_root necessary actualExact holds no)

/-- A concrete operative law meets the stronger universal source condition.
    It still has two exact profiles. -/
theorem next_criterion_necessary :
    NecessarySource WaslFasl.PreliminariesTwoDeterminacyAudit.nextCriterion earlierTransfer := by
  intro s t edge p right
  have same : s = t + 1 := edge
  rw [same]
  exact (WaslFasl.PreliminariesTwoDeterminacyAudit.next_right_iff p t).mp right

theorem necessity_alone_does_not_exclude_null (target : Nat) :
    NecessarySource WaslFasl.PreliminariesTwoDeterminacyAudit.nextCriterion earlierTransfer ∧
    ExactOnAncestors WaslFasl.PreliminariesTwoDeterminacyAudit.nextCriterion earlierTransfer target
      WaslFasl.PreliminariesTwoDeterminacyAudit.positive ∧
    HasRight WaslFasl.PreliminariesTwoDeterminacyAudit.nextCriterion
      WaslFasl.PreliminariesTwoDeterminacyAudit.positive target ∧
    ExactOnAncestors WaslFasl.PreliminariesTwoDeterminacyAudit.nextCriterion earlierTransfer target NullProfile ∧
    ¬ Rooted
      (HasRight WaslFasl.PreliminariesTwoDeterminacyAudit.nextCriterion
        WaslFasl.PreliminariesTwoDeterminacyAudit.positive) earlierTransfer target := by
  exact ⟨next_criterion_necessary,
    fun n _ => WaslFasl.PreliminariesTwoDeterminacyAudit.exact_positive n,
    WaslFasl.PreliminariesTwoDeterminacyAudit.positive_right target,
    fun n _ => WaslFasl.PreliminariesTwoDeterminacyAudit.exact_zero n,
    WaslFasl.PreliminariesTwoDeterminacyAudit.positive_has_no_root target⟩

end WaslFasl.PreliminariesTwoGrantNecessity
namespace WaslFasl.PreliminariesGeneralFoundation
open WaslFasl.PreliminariesTwoAudit
open WaslFasl.FoundationCutReconstruction
open WaslFasl.PreliminariesTwoDeletionAudit

variable {Node Rule : Type}

/-- The relation records all selected sources of the warrant in the
actual justificatory respect. The source family need not be finite. -/
inductive FullActualWarrant (source : Node → Node → Prop) (right : Node → Prop) :
    Node → Prop where
  | original {item : Node} :
      right item → (∀ basis, ¬ source basis item) → FullActualWarrant source right item
  | transferred {item : Node} :
      right item → (∃ basis, source basis item) →
      (∀ basis, source basis item → FullActualWarrant source right basis) →
      FullActualWarrant source right item

theorem accessible_actual_right_has_full_warrant
    (source : Node → Node → Prop) (right : Node → Prop)
    (decidesSources : ∀ item, (∃ basis, source basis item) ∨ (∀ basis, ¬ source basis item))
    (rightPassesToSources : ∀ basis item, source basis item → right item → right basis)
    {item : Node} (accessible : Acc source item) (actual : right item) :
    FullActualWarrant source right item := by
  revert actual
  induction accessible with
  | intro item _ inherited =>
    intro actual
    cases decidesSources item with
    | inl hasSource =>
      exact .transferred actual hasSource
        (fun basis arrow => inherited basis arrow (rightPassesToSources basis item arrow actual))
    | inr sourceFree => exact .original actual sourceFree

theorem full_warrant_records_right_and_accessibility
    {source : Node → Node → Prop} {right : Node → Prop}
    {item : Node} (shown : FullActualWarrant source right item) :
    right item ∧ Acc source item := by
  induction shown with
  | original actual sourceFree =>
    exact ⟨actual, .intro _ (fun basis arrow => False.elim (sourceFree basis arrow))⟩
  | transferred actual _ _ inherited =>
    exact ⟨actual, .intro _ (fun basis arrow => (inherited basis arrow).2)⟩

theorem full_warrant_iff_right_and_local_accessibility
    (source : Node → Node → Prop) (right : Node → Prop)
    (decidesSources : ∀ item, (∃ basis, source basis item) ∨ (∀ basis, ¬ source basis item))
    (rightPassesToSources : ∀ basis item, source basis item → right item → right basis)
    (item : Node) :
    FullActualWarrant source right item ↔ right item ∧ Acc source item :=
  ⟨full_warrant_records_right_and_accessibility, fun h =>
    accessible_actual_right_has_full_warrant source right decidesSources
      rightPassesToSources h.2 h.1⟩

theorem every_full_actual_warrant_reaches_a_nontransferred_right
    {source : Node → Node → Prop} {right : Node → Prop}
    {item : Node} (shown : FullActualWarrant source right item) :
    ∃ basis, NonTransferredRight source right basis ∧ Reaches source basis item := by
  induction shown with
  | original actual sourceFree => exact ⟨_, ⟨actual, sourceFree⟩, .same⟩
  | transferred _ hasSource _ inherited =>
    obtain ⟨basis, arrow⟩ := hasSource
    obtain ⟨origin, primitive, reach⟩ := inherited basis arrow
    exact ⟨origin, primitive, .along reach arrow⟩

theorem every_accessible_used_right_has_origin_inside_its_footprint
    (source : Node → Node → Prop) (right footprint : Node → Prop)
    (decidesSources : ∀ item, (∃ basis, source basis item) ∨ (∀ basis, ¬ source basis item))
    (rightPassesToSources : ∀ basis item, source basis item → right item → right basis)
    (keepsUsed : ∀ basis item, source basis item → footprint item → footprint basis)
    {item : Node} (accessible : Acc source item) (actual : right item) (used : footprint item) :
    ∃ basis, NonTransferredRight source right basis ∧ footprint basis ∧ Reaches source basis item := by
  obtain ⟨basis, primitive, reach⟩ := every_full_actual_warrant_reaches_a_nontransferred_right
    (accessible_actual_right_has_full_warrant source right decidesSources
      rightPassesToSources accessible actual)
  exact ⟨basis, primitive, used_path_retains_source keepsUsed reach used, reach⟩

/-- An exact local solution preserves all grounds and enforces the local
step equations in both directions. It says nothing about which such
solution is selected as the actual valuation. -/
def ExactValuation (ground : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node) (right : Node → Prop) : Prop :=
  ∀ node, right node ↔ Step ground source target right node

end WaslFasl.PreliminariesGeneralFoundation

namespace WaslFasl.PreliminariesActualGrounds

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.FoundationCutReconstruction
open WaslFasl.PreliminariesGeneralFoundation
open WaslFasl.PreliminariesTwoDeletionAudit

theorem preservation_in_exact_actual_subprofiles_iff_derivation
    {Node Rule : Type} (ground : Node → Prop) (sources : Rule → Node → Prop)
    (output : Rule → Node) (actual : Node → Prop) (item : Node)
    (actualExact : ExactValuation ground sources output actual) :
    (∀ candidate, ExactValuation ground sources output candidate →
      (∀ node, candidate node → actual node) → candidate item) ↔
        JointDerivation ground sources output item := by
  constructor
  · intro preserved
    apply (least_iff_joint_derivation ground sources output item).mp
    refine preserved (Least ground sources output)
      (least_is_exact_solution ground sources output) ?_
    intro node least
    exact least actual (fun entry justified => (actualExact entry).mpr justified)
  · intro derived candidate exactCandidate _
    apply (least_iff_all_exact_solutions ground sources output item).mp _ candidate exactCandidate
    exact (least_iff_joint_derivation ground sources output item).mpr derived

open WaslFasl.PreliminariesZeroRevision
open WaslFasl.PreliminariesTwoGrantProvenance

universe proofState proofContext proofContent proofGrade

variable {State : Type proofState} {Context : Type proofContext}
  {Content : Type proofContent} {Grade : Type proofGrade} {Node : Type}

theorem certified_path_maps_to_original_network
    {laws : Laws State Context Content Grade} {k : Context}
    {link : Node → Node → Prop} (project : ProposedDerivation State → Node)
    (edgeSound : ∀ ⦃source target⦄, GrantEdge laws k source target →
      link (project source) (project target))
    {first last : ProposedDerivation State} (path : GrantPath laws k first last) :
    Reaches link (project first) (project last) := by
  induction path with
  | same => exact .same
  | along _ edge mapped => exact .along mapped (edgeSound edge)

theorem certified_grant_needs_reflection_only_at_direct_grounds
    {laws : Laws State Context Content Grade} {k : Context}
    {link : Node → Node → Prop} {right footprint : Node → Prop}
    (project : ProposedDerivation State → Node)
    (edgeSound : ∀ ⦃source target⦄, GrantEdge laws k source target →
      link (project source) (project target))
    (originalGroundSound : ∀ state, laws.originalGround k state →
      right (project (.original state)))
    (reflectionAtOriginal : ∀ state, laws.originalGround k state →
      ∀ source, link source (project (.original state)) →
        ∃ proof, GrantEdge laws k proof (.original state))
    (retains : ∀ source target, link source target → footprint target → footprint source)
    {proof : ProposedDerivation State} (checked : Valid laws k proof)
    (used : footprint (project proof)) :
    ∃ origin, NonTransferredRight link right origin ∧ footprint origin ∧
      Reaches link origin (project proof) := by
  obtain ⟨state, ground, proofPath⟩ := certified_grant_reaches_direct_ground checked
  have actualPath := certified_path_maps_to_original_network project edgeSound proofPath
  refine ⟨project (.original state), ⟨originalGroundSound state ground, ?_⟩,
    used_path_retains_source retains actualPath used, actualPath⟩
  intro source edge
  obtain ⟨_, originalEdge⟩ := reflectionAtOriginal state ground source edge
  exact direct_grant_has_no_incoming originalEdge

end WaslFasl.PreliminariesActualGrounds

namespace WaslFasl.PreliminariesTwoThreeProofRepair

open PreliminariesThreeAudit
open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit

/-- The inferential rule actually used belongs to every domain that
covers the occurrence. This conclusion concerns the operation of the
rule, independently of any derivation about its right of use. -/
theorem operative_rule_is_retained_in_every_cover
    {Occurrence Evidence : Type}
    (active : Occurrence → Prop) (requires : Occurrence → Evidence → Prop)
    {occurrence : Occurrence} {rule : Evidence}
    (occurs : active occurrence) (operates : requires occurrence rule) :
    ∀ domain, CoversUse active requires domain → domain rule :=
  (footprint_is_exactly_what_every_cover_retains active requires rule).mp
    ⟨occurrence, occurs, operates⟩

/-- The argument about an operating rule and the argument about the
propositional right to use it have different inputs. When the latter
has a foundational source, its root is retained in the actual domain. -/
theorem operative_rule_and_root_of_its_warrant_are_retained
    {Occurrence Evidence : Type}
    (active : Occurrence → Prop) (requires : Occurrence → Evidence → Prop)
    {occurrence : Occurrence} {rule warrant : Evidence}
    (occurs : active occurrence)
    (operates : requires occurrence rule) (citesWarrant : requires occurrence warrant)
    (right : Evidence → Prop) (link : Evidence → Evidence → Prop)
    (retainsSource : ∀ source target, link source target →
      ActualFootprint active requires target → ActualFootprint active requires source)
    (warrantRooted : Rooted right link warrant) :
    ActualFootprint active requires rule ∧
    ∃ root, NonTransferredRight link right root ∧
      ActualFootprint active requires root ∧ Reaches link root warrant := by
  obtain ⟨basis, independent, path⟩ := warrantRooted
  exact ⟨⟨occurrence, occurs, operates⟩,
    ⟨basis, independent,
      used_path_retains_source retainsSource path ⟨occurrence, occurs, citesWarrant⟩, path⟩⟩

end WaslFasl.PreliminariesTwoThreeProofRepair


namespace WaslFasl.PreliminariesTwoThreeRebuild
open WaslFasl.PreliminariesTwoAudit

/-- A seed is a material actually used in the occurrence. The dependence
    relation includes constitutive prerequisites, not only transfers of rights. -/
def FullUse {Node : Type} (seed : Node → Prop)
    (requires : Node → Node → Prop) (item : Node) : Prop :=
  ∃ target, seed target ∧ Reaches requires item target

def CompleteCover {Node : Type} (seed : Node → Prop)
    (requires : Node → Node → Prop) (domain : Node → Prop) : Prop :=
  (∀ item, seed item → domain item) ∧
    (∀ source target, requires source target → domain target → domain source)

theorem compose_dependency_paths {Node : Type} {requires : Node → Node → Prop}
    {a b c : Node} (first : Reaches requires a b) (second : Reaches requires b c) :
    Reaches requires a c := by
  induction second with
  | same => exact first
  | along _ edge ih => exact .along ih edge

theorem seed_in_full_use {Node : Type} {seed : Node → Prop}
    {requires : Node → Node → Prop} {item : Node} (used : seed item) :
    FullUse seed requires item := ⟨item, used, .same⟩

theorem full_use_retains_prerequisite {Node : Type} {seed : Node → Prop}
    {requires : Node → Node → Prop} {a b : Node}
    (edge : requires a b) (used : FullUse seed requires b) :
    FullUse seed requires a := by
  obtain ⟨target, actual, path⟩ := used
  exact ⟨target, actual, compose_dependency_paths (.along .same edge) path⟩

theorem full_use_is_complete_cover {Node : Type} (seed : Node → Prop)
    (requires : Node → Node → Prop) :
    CompleteCover seed requires (FullUse seed requires) :=
  ⟨fun _ h => seed_in_full_use h, fun _ _ edge used =>
    full_use_retains_prerequisite edge used⟩

theorem every_complete_cover_retains_path {Node : Type}
    {seed domain : Node → Prop} {requires : Node → Node → Prop}
    (cover : CompleteCover seed requires domain)
    {a b : Node} (path : Reaches requires a b) :
    domain b → domain a := by
  induction path with
  | same => exact id
  | along _ edge ih => exact fun h => ih (cover.2 _ _ edge h)

theorem full_use_in_every_cover {Node : Type} {seed domain : Node → Prop}
    {requires : Node → Node → Prop}
    (cover : CompleteCover seed requires domain) {item : Node}
    (used : FullUse seed requires item) : domain item := by
  obtain ⟨target, actual, path⟩ := used
  exact every_complete_cover_retains_path cover path (cover.1 target actual)

theorem full_use_exactly_intersection {Node : Type} (seed : Node → Prop)
    (requires : Node → Node → Prop) (item : Node) :
    FullUse seed requires item ↔
      ∀ domain, CompleteCover seed requires domain → domain item := by
  constructor
  · intro used domain cover
    exact full_use_in_every_cover cover used
  · intro each
    exact each _ (full_use_is_complete_cover seed requires)

/-- The disjunctive definition in Qabli Three d02783: a prerequisite
    belongs to the operative totality or ends in an untransferred right
    within it. Inclusion proves the stated disjunction, not its stronger
    existential-root conjunct in the later thesis. -/
theorem stated_closure_definition_without_M4_M8 {Node : Type}
    (seed : Node → Prop) (requires link : Node → Node → Prop)
    (right domain : Node → Prop)
    (cover : CompleteCover seed requires domain) :
    ∀ item, FullUse seed requires item →
      domain item ∨
      (∃ root, NonTransferredRight link right root ∧ domain root ∧
        Reaches link root item) := by
  intro item used
  exact Or.inl (full_use_in_every_cover cover used)

theorem outside_complete_cover_refutes_actual_requirement {Node : Type}
    {seed domain : Node → Prop} {requires : Node → Node → Prop}
    (cover : CompleteCover seed requires domain) {item : Node}
    (outside : ¬ domain item) : ¬ FullUse seed requires item :=
  fun used => outside (full_use_in_every_cover cover used)

theorem separate_states_each_retain_their_dependencies {State Node : Type}
    (seed : State → Node → Prop) (requires : State → Node → Node → Prop) :
    ∀ state, CompleteCover (seed state) (requires state)
      (FullUse (seed state) (requires state)) :=
  fun state => full_use_is_complete_cover (seed state) (requires state)

end WaslFasl.PreliminariesTwoThreeRebuild


namespace WaslFasl.PreliminariesTwoThreeContextElimination

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoThreeRebuild

def Direct {Node Rule : Type} (right : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) : Node → Prop :=
  NonTransferredRight (JointLink source target) right

/-- Restrict a contextual derivation to the open assumptions on actual
    ancestor paths. All jointly used premises are kept. -/
theorem restrict_open_material {Node Rule : Type}
    {base ctx : Node → Prop} {source : Rule → Node → Prop} {target : Rule → Node}
    {item endpoint : Node}
    (proof : JointDerivation (fun n => base n ∨ ctx n) source target item) :
    Reaches (JointLink source target) item endpoint →
      JointDerivation (fun n => base n ∨
        (ctx n ∧ Reaches (JointLink source target) n endpoint)) source target item := by
  induction proof with
  | grounded h =>
    intro suffix
    cases h with
    | inl independent => exact .grounded (Or.inl independent)
    | inr assumed => exact .grounded (Or.inr ⟨assumed, suffix⟩)
  | transferred rule _ ih =>
    intro suffix
    apply JointDerivation.transferred
    intro n member
    exact ih n member (compose_dependency_paths
      (.along .same ⟨rule, member, rfl⟩) suffix)

theorem substitute_joint_material {Node Rule : Type}
    {base replacement : Node → Prop} {source : Rule → Node → Prop} {target : Rule → Node}
    (replace : ∀ n, base n → JointDerivation replacement source target n)
    {item : Node} (proof : JointDerivation base source target item) :
    JointDerivation replacement source target item := by
  induction proof with
  | grounded h => exact replace _ h
  | transferred rule _ ih => exact .transferred rule ih

theorem context_restriction_is_exact {Node Rule : Type}
    (base ctx : Node → Prop) (source : Rule → Node → Prop) (target : Rule → Node)
    (item : Node) :
    JointDerivation (fun n => base n ∨ ctx n) source target item ↔
    JointDerivation (fun n => base n ∨ (ctx n ∧ Reaches (JointLink source target) n item))
      source target item := by
  constructor
  · intro d
    exact restrict_open_material d .same
  · intro d
    apply substitute_joint_material (proof := d)
    intro n h
    cases h with
    | inl direct => exact .grounded (Or.inl direct)
    | inr assumed => exact .grounded (Or.inr assumed.1)

/-- Only the open premises that actually lie in the target's ancestor
    cone need to be discharged. This is a substitution theorem, not an
    assertion that every actual right comes with such a derivation. -/
theorem discharge_reachable_material {Node Rule : Type}
    {base ctx : Node → Prop} {source : Rule → Node → Prop} {target : Rule → Node}
    {item : Node}
    (proof : JointDerivation (fun n => base n ∨ ctx n) source target item)
    (discharge : ∀ n, ctx n → Reaches (JointLink source target) n item →
      JointDerivation base source target n) :
    JointDerivation base source target item := by
  apply substitute_joint_material (proof := restrict_open_material proof Reaches.same)
  intro n h
  cases h with
  | inl direct => exact .grounded direct
  | inr assumed => exact discharge n assumed.1 assumed.2

theorem derivation_reaches_material {Node Rule : Type}
    {base : Node → Prop} {source : Rule → Node → Prop} {target : Rule → Node}
    (nonempty : ∀ r, ∃ n, source r n)
    {item : Node} (proof : JointDerivation base source target item) :
    ∃ n, base n ∧ Reaches (JointLink source target) n item :=
  joint_consequence_has_reaching_ground nonempty
    (joint_consequence_iff_derivation.mpr proof)

theorem no_origin_exposes_undischarged_ancestor {Node Rule : Type}
    {right ctx : Node → Prop} {source : Rule → Node → Prop} {target : Rule → Node}
    (nonempty : ∀ r, ∃ n, source r n)
    {item : Node}
    (proof : JointDerivation (fun n => Direct right source target n ∨ ctx n)
      source target item)
    (noOrigin : ¬ ∃ n, Direct right source target n ∧
      Reaches (JointLink source target) n item) :
    ∃ n, ctx n ∧ Reaches (JointLink source target) n item ∧
      ¬ JointDerivation (Direct right source target) source target n := by
  obtain ⟨n, material, path⟩ := derivation_reaches_material nonempty proof
  cases material with
  | inl original => exact False.elim (noOrigin ⟨n, original, path⟩)
  | inr assumed =>
    refine ⟨n, assumed, path, ?_⟩
    intro certified
    obtain ⟨basis, original, firstPath⟩ := derivation_reaches_material nonempty certified
    exact noOrigin ⟨basis, original, compose_dependency_paths firstPath path⟩

theorem prior_discharge_gives_origin {Node Rule : Type}
    {right ctx : Node → Prop} {source : Rule → Node → Prop} {target : Rule → Node}
    (nonempty : ∀ r, ∃ n, source r n)
    {item : Node}
    (proof : JointDerivation (fun n => Direct right source target n ∨ ctx n)
      source target item)
    (discharge : ∀ n, ctx n → Reaches (JointLink source target) n item →
      JointDerivation (Direct right source target) source target n) :
    ∃ n, Direct right source target n ∧ Reaches (JointLink source target) n item :=
  derivation_reaches_material nonempty (discharge_reachable_material proof discharge)

theorem transport_path_into_use {Node : Type}
    {link requires : Node → Node → Prop}
    (includes : ∀ a b, link a b → requires a b)
    {a b : Node} (path : Reaches link a b) : Reaches requires a b := by
  induction path with
  | same => exact .same
  | along _ edge ih => exact .along ih (includes _ _ edge)

theorem prior_discharge_closes_actual_cover {Node Rule : Type}
    {right ctx seed domain : Node → Prop}
    {source : Rule → Node → Prop} {target : Rule → Node}
    {requires : Node → Node → Prop}
    (includes : ∀ a b, JointLink source target a b → requires a b)
    (cover : CompleteCover seed requires domain)
    (nonempty : ∀ r, ∃ n, source r n)
    {item : Node} (used : FullUse seed requires item)
    (proof : JointDerivation (fun n => Direct right source target n ∨ ctx n)
      source target item)
    (discharge : ∀ n, ctx n → Reaches (JointLink source target) n item →
      JointDerivation (Direct right source target) source target n) :
    ∃ n, Direct right source target n ∧ domain n ∧
      Reaches (JointLink source target) n item := by
  obtain ⟨n, original, path⟩ := prior_discharge_gives_origin nonempty proof discharge
  exact ⟨n, original,
    every_complete_cover_retains_path cover (transport_path_into_use includes path)
      (full_use_in_every_cover cover used), path⟩

/-- If the strong foundational conclusion fails for a presented
    contextual proof, the remaining open premise is itself in every
    complete cover. No completeness postulate is used. -/
theorem no_origin_retains_open_ancestor {Node Rule : Type}
    {right ctx seed domain : Node → Prop}
    {source : Rule → Node → Prop} {target : Rule → Node}
    {requires : Node → Node → Prop}
    (includes : ∀ a b, JointLink source target a b → requires a b)
    (cover : CompleteCover seed requires domain)
    (nonempty : ∀ r, ∃ n, source r n)
    {item : Node} (used : FullUse seed requires item)
    (proof : JointDerivation (fun n => Direct right source target n ∨ ctx n)
      source target item)
    (noOrigin : ¬ ∃ n, Direct right source target n ∧
      Reaches (JointLink source target) n item) :
    ∃ n, ctx n ∧ domain n ∧ Reaches (JointLink source target) n item ∧
      ¬ JointDerivation (Direct right source target) source target n := by
  obtain ⟨n, assumed, path, undischarged⟩ :=
    no_origin_exposes_undischarged_ancestor nonempty proof noOrigin
  exact ⟨n, assumed,
    every_complete_cover_retains_path cover (transport_path_into_use includes path)
      (full_use_in_every_cover cover used), path, undischarged⟩

end WaslFasl.PreliminariesTwoThreeContextElimination

namespace WaslFasl.ChapterOne.PropositionZero.Reconstruction

open WaslFasl.ChapterOneFoundations

/-- Variables of one actual truth evaluation; the two source links are the
previously proved results of propositions -1 and -2, with a fixed respect. -/
structure Context where
  Meaning : Type
  Respect : Type
  grounds : Grounds Meaning Respect
  report : Report Meaning Respect
  actual : TruthJudgment grounds report

def Goal (x : Context) : Prop :=
  UsesIntellect x.grounds x.report ∧
  MentalPresence x.grounds x.report.subject x.report.respect ∧
  Appears x.grounds x.report.subject x.report.respect

def Affirmative (x : Context) : Prop := x.report.polarity = .affirmation

theorem exhaustive_division (x : Context) : Affirmative x ∨ ¬ Affirmative x := by
  cases h : x.report.polarity with
  | affirmation => exact Or.inl h
  | negation => exact Or.inr (fun impossible => Polarity.noConfusion (h.symm.trans impossible))

theorem divided_under_denial (x : Context) (_denial : ¬ Goal x) :
    Affirmative x ∨ ¬ Affirmative x := exhaustive_division x

theorem no_outside_division (x : Context) :
    ¬ (¬ Affirmative x ∧ ¬ ¬ Affirmative x) :=
  fun h => h.2 h.1

theorem disjoint_division (x : Context) :
    ¬ (Affirmative x ∧ ¬ Affirmative x) := fun h => h.2 h.1

theorem negative_form (x : Context) (negative : ¬ Affirmative x) :
    x.report.polarity = .negation := by
  cases (actual_polarity_partition x.report).1 with
  | inl positive => exact (negative positive).elim
  | inr result => exact result

theorem affirmative_result (x : Context) (positive : Affirmative x) : Goal x := by
  have exercise : UsesIntellect x.grounds x.report :=
    ⟨.affirmation, x.actual.1, positive⟩
  have taking := (actual_judging_relation x.grounds x.report x.actual.1).1
  exact ⟨exercise, present_through_own_taking x.grounds _ _ taking,
    taking_yields_appearance x.grounds _ _ taking⟩

theorem negative_result (x : Context) (negative : ¬ Affirmative x) : Goal x := by
  have exercise : UsesIntellect x.grounds x.report :=
    ⟨.negation, x.actual.1, negative_form x negative⟩
  have taking := (actual_judging_relation x.grounds x.report x.actual.1).1
  exact ⟨exercise, present_through_own_taking x.grounds _ _ taking,
    taking_yields_appearance x.grounds _ _ taking⟩

theorem affirmative_refuted (x : Context) (h : (¬ Goal x) ∧ Affirmative x) : False :=
  h.1 (affirmative_result x h.2)

theorem negative_refuted (x : Context) (h : (¬ Goal x) ∧ ¬ Affirmative x) : False :=
  h.1 (negative_result x h.2)

theorem original_claim (x : Context) : Goal x := by
  cases exhaustive_division x with
  | inl positive => exact affirmative_result x positive
  | inr negative => exact negative_result x negative

/-- Recovery retains the same positive branch witnesses; it does not add
double-negation elimination as a new logical axiom. -/
theorem recover_goal (x : Context) (_notnot : ¬ ¬ Goal x) : Goal x := original_claim x

theorem withdrawal_of_subject (x : Context)
    (absent : ¬ MentalPresence x.grounds x.report.subject x.report.respect) :
    ¬ x.grounds.taken x.report.subject x.report.respect ∧
    ¬ JudgingRelation x.grounds x.report.subject x.report.content x.report.respect ∧
    ¬ TruthJudgment x.grounds x.report :=
  mental_withdrawal_suppresses_relation_and_truth_report x.grounds x.report absent

/-- The result holds for every actual evaluation, independently of any
classification of truth bearers or interpretation of non-occurrent knowledge. -/
theorem no_discarded_premise_used (x : Context) (extra : Prop) :
    (extra → Goal x) ∧ (¬ extra → Goal x) :=
  ⟨fun _ => original_claim x, fun _ => original_claim x⟩

#print axioms exhaustive_division
#print axioms affirmative_result
#print axioms negative_result
#print axioms original_claim
#print axioms recover_goal
#print axioms withdrawal_of_subject
#print axioms no_discarded_premise_used

end WaslFasl.ChapterOne.PropositionZero.Reconstruction

namespace WaslFasl.PreliminariesFourTransition

-- All semantic claims are indexed by the same explicitly supplied domain.
def Holds {V : Type u} (D : V → Prop) (G : List (V → Prop)) : Prop :=
  ∀ v, D v → ∀ p, p ∈ G → p v

def Entails {V : Type u} (D : V → Prop) (G : List (V → Prop)) (p : V → Prop) : Prop :=
  ∀ v, D v → (∀ q, q ∈ G → q v) → p v

theorem entailment_no_counter {V : Type u} {D : V → Prop} {G : List (V → Prop)}
    {p : V → Prop} (e : Entails D G p) :
    ¬ ∃ v, D v ∧ (∀ q, q ∈ G → q v) ∧ ¬ p v := by
  intro h
  obtain ⟨v, dv, gv, np⟩ := h
  exact np (e v dv gv)

theorem premise_entails {V : Type u} {D : V → Prop} {G : List (V → Prop)}
    {p : V → Prop} (m : p ∈ G) : Entails D G p :=
  fun _ _ h => h p m

theorem compose {V : Type u} {D : V → Prop} {G H : List (V → Prop)}
    {p : V → Prop} (sources : ∀ q, q ∈ H → Entails D G q)
    (last : Entails D H p) : Entails D G p := by
  intro v dv gv
  exact last v dv (fun q m => sources q m v dv gv)

theorem actual_application {V : Type u} {D : V → Prop} {G : List (V → Prop)}
    {p : V → Prop} (e : Entails D G p) (h : Holds D G) :
    ∀ v, D v → p v := fun v dv => e v dv (h v dv)

theorem restrict_domain {V : Type u} {D E : V → Prop} {G : List (V → Prop)}
    {p : V → Prop} (sub : ∀ v, E v → D v) (e : Entails D G p) :
    Entails E G p := fun v ev => e v (sub v ev)

theorem discharge {V : Type u} {D : V → Prop} {G : List (V → Prop)}
    {p q : V → Prop} (e : Entails D (p :: G) q) :
    Entails D G (fun v => p v → q v) := by
  intro v dv gv pv
  apply e v dv
  intro r m
  cases m with
  | head => exact pv
  | tail _ prior => exact gv r prior

theorem apply_discharged {V : Type u} {D : V → Prop} {G : List (V → Prop)}
    {p q : V → Prop} (e : Entails D G (fun v => p v → q v))
    (hp : Entails D G p) : Entails D G q :=
  fun v dv gv => e v dv gv (hp v dv gv)

theorem cover {V : Type u} {D A B : V → Prop} {G : List (V → Prop)}
    {p : V → Prop} (split : ∀ v, D v → A v ∨ B v)
    (left : Entails (fun v => D v ∧ A v) G p)
    (right : Entails (fun v => D v ∧ B v) G p) :
    Entails D G p := by
  intro v dv gv
  cases split v dv with
  | inl av => exact left v ⟨dv, av⟩ gv
  | inr bv => exact right v ⟨dv, bv⟩ gv

theorem cover_no_outside {V : Type u} {D A B : V → Prop}
    (split : ∀ v, D v → A v ∨ B v) (v : V) (dv : D v) :
    ¬ (¬ A v ∧ ¬ B v) := by
  intro h
  cases split v dv with
  | inl av => exact h.1 av
  | inr bv => exact h.2 bv

theorem split_from_decision (p : Prop) (d : Decidable p) : p ∨ ¬ p := by
  cases d with
  | isTrue hp => exact Or.inl hp
  | isFalse hp => exact Or.inr hp

theorem recover_from_decision {p : Prop} (d : Decidable p) (h : ¬ ¬ p) : p := by
  cases d with
  | isTrue hp => exact hp
  | isFalse hp => exact False.elim (h hp)

-- A derivation records all premises of each transition, including joint ones.
inductive Trace {J : Type u} (base : J → Prop) (rule : List J → J → Prop) : J → Prop where
  | initial {j : J} : base j → Trace base rule j
  | transition {j : J} {gs : List J} :
      rule gs j → (∀ g, g ∈ gs → Trace base rule g) → Trace base rule j

theorem trace_sound {J : Type u} {base : J → Prop} {rule : List J → J → Prop}
    {valid : J → Prop} (initial : ∀ j, base j → valid j)
    (step : ∀ gs j, rule gs j → (∀ g, g ∈ gs → valid g) → valid j)
    {j : J} (t : Trace base rule j) : valid j := by
  induction t with
  | initial h => exact initial _ h
  | transition h _ ih => exact step _ _ h ih

theorem trace_substitute {J : Type u} {base other : J → Prop}
    {rule : List J → J → Prop}
    (replace : ∀ j, base j → Trace other rule j)
    {j : J} (t : Trace base rule j) : Trace other rule j :=
  trace_sound replace (fun _ _ r h => Trace.transition r h) t

-- A ranked schedule provides evidence for every used edge, not a global foundation.
theorem ranked_sound {J : Type u} (rank : J → Nat) (valid : J → Prop)
    (base : J → Prop) (edge : J → J → Prop)
    (prior : ∀ a b, edge a b → rank a < rank b)
    (init : ∀ j, base j → valid j)
    (localStep : ∀ j, ¬ base j → (∀ a, edge a j → valid a) → valid j)
    (dec : ∀ j, Decidable (base j)) : ∀ j, valid j := by
  have bounded : ∀ k : Nat, ∀ j, rank j < k → valid j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      exact False.elim (Nat.not_lt_zero _ hj)
    | succ k ih =>
      intro j hj
      cases dec j with
      | isTrue hb => exact init j hb
      | isFalse hb =>
        apply localStep j hb
        intro a ha
        exact ih a (Nat.lt_of_lt_of_le (prior a j ha) (Nat.le_of_lt_succ hj))
  intro j
  exact bounded (Nat.succ (rank j)) j (Nat.lt_succ_self _)

inductive Path {J : Type u} (edge : J → J → Prop) : J → J → Prop where
  | single {a b : J} : edge a b → Path edge a b
  | extend {a b c : J} : Path edge a b → edge b c → Path edge a c

theorem path_rank {J : Type u} {edge : J → J → Prop} {rank : J → Nat}
    (prior : ∀ a b, edge a b → rank a < rank b)
    {a b : J} (path : Path edge a b) : rank a < rank b := by
  induction path with
  | single h => exact prior _ _ h
  | extend _ h ih => exact Nat.lt_trans ih (prior _ _ h)

theorem ranked_no_cycle {J : Type u} {edge : J → J → Prop} {rank : J → Nat}
    (prior : ∀ a b, edge a b → rank a < rank b) (j : J) :
    ¬ Path edge j j := fun h => Nat.lt_irrefl _ (path_rank prior h)

-- Scope and language: a transport requires an independently supplied map.
theorem language_transport {p q : Prop} (forward : p → q)
    (proof : p) (reject : ¬ q) : False := reject (forward proof)

theorem language_preserves_entailment {V U : Type u}
    {D : V → Prop} {E : U → Prop} (decode : U → V)
    (scope : ∀ u, E u → D (decode u))
    {G : List (V → Prop)} {p : V → Prop} (e : Entails D G p) :
    ∀ u, E u → (∀ q, q ∈ G → q (decode u)) → p (decode u) :=
  fun u eu h => e (decode u) (scope u eu) h

theorem opposite_certificates {p : Prop} (h : p) (n : ¬ p) : False := n h

theorem diagonal_obstruction {Code : Type u} (halts : Code → Code → Prop)
    (decision : Code → Code → Bool)
    (correct : ∀ a b, decision a b = true ↔ halts a b)
    (diagonal : ∃ d, halts d d ↔ decision d d = false) : False := by
  obtain ⟨d, hd⟩ := diagonal
  cases h : decision d d with
  | false =>
    have ht : halts d d := hd.mpr h
    have bad : decision d d = true := (correct d d).mpr ht
    rw [h] at bad
    cases bad
  | true =>
    have ht : halts d d := (correct d d).mp h
    have bad : decision d d = false := hd.mp ht
    rw [h] at bad
    cases bad


-- Construct a schedule from a transitive, irreflexive predecessor relation.
-- Every input occurrence is represented; no later item precedes an earlier one.
inductive Ordered {J : Type u} (before : J → J → Prop) : List J → Prop where
  | nil : Ordered before []
  | cons {a : J} {xs : List J} : Ordered before xs →
      (∀ z, z ∈ xs → ¬ before z a) → Ordered before (a :: xs)

theorem insert_ordered {J : Type u} {before : J → J → Prop}
    (irrefl : ∀ a, ¬ before a a)
    (trans : ∀ a b c, before a b → before b c → before a c)
    (dec : ∀ a b, Decidable (before a b))
    (x : J) {xs : List J} (o : Ordered before xs) :
    ∃ ys, Ordered before ys ∧ (∀ z, z ∈ ys ↔ z ∈ x :: xs) := by
  induction o with
  | nil =>
    exact ⟨[x], .cons .nil (fun _ h => nomatch h), fun _ => Iff.rfl⟩
  | @cons a xs ordered noBack ih =>
    cases dec x a with
    | isTrue hxa =>
      have nb : ∀ z, z ∈ a :: xs → ¬ before z x := by
        intro z hz hzx
        cases hz with
        | head => exact irrefl x (trans x a x hxa hzx)
        | tail _ ht => exact noBack z ht (trans z x a hzx hxa)
      exact ⟨x :: a :: xs, .cons (.cons ordered noBack) nb, fun _ => Iff.rfl⟩
    | isFalse hxa =>
      obtain ⟨ys, oy, mem⟩ := ih
      have nb : ∀ z, z ∈ ys → ¬ before z a := by
        intro z hz
        have h := (mem z).mp hz
        cases h with
        | head => exact hxa
        | tail _ ht => exact noBack z ht
      refine ⟨a :: ys, .cons oy nb, ?_⟩
      intro z
      constructor
      · intro hz
        cases hz with
        | head => exact List.Mem.tail _ List.mem_cons_self
        | tail _ ht =>
          have h := (mem z).mp ht
          cases h with
          | head => exact List.mem_cons_self
          | tail _ h => exact List.Mem.tail _ (List.Mem.tail _ h)
      · intro hz
        cases hz with
        | head => exact List.Mem.tail _ ((mem x).mpr List.mem_cons_self)
        | tail _ ht =>
          cases ht with
          | head => exact List.mem_cons_self
          | tail _ h =>
            exact List.Mem.tail _ ((mem z).mpr (List.Mem.tail _ h))

theorem order_finite_list {J : Type u} {before : J → J → Prop}
    (irrefl : ∀ a, ¬ before a a)
    (trans : ∀ a b c, before a b → before b c → before a c)
    (dec : ∀ a b, Decidable (before a b))
    (xs : List J) : ∃ ys, Ordered before ys ∧ (∀ z, z ∈ ys ↔ z ∈ xs) := by
  induction xs with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, oy, mem⟩ := ih
    obtain ⟨zs, oz, memz⟩ := insert_ordered irrefl trans dec x oy
    refine ⟨zs, oz, ?_⟩
    intro z
    constructor
    · intro hz
      have h := (memz z).mp hz
      cases h with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.Mem.tail _ ((mem z).mp ht)
    · intro hz
      apply (memz z).mpr
      cases hz with
      | head => exact List.mem_cons_self
      | tail _ ht => exact List.Mem.tail _ ((mem z).mpr ht)

theorem path_concat {J : Type u} {edge : J → J → Prop} {a b c : J}
    (p : Path edge a b) (q : Path edge b c) : Path edge a c := by
  induction q with
  | single h => exact .extend p h
  | extend _ h ih => exact .extend ih h

theorem finite_acyclic_order {J : Type u} (edge : J → J → Prop)
    (acyclic : ∀ j, ¬ Path edge j j)
    (dec : ∀ a b, Decidable (Path edge a b)) (vertices : List J) :
    ∃ ys, Ordered (Path edge) ys ∧ (∀ z, z ∈ ys ↔ z ∈ vertices) :=
  order_finite_list acyclic (fun _ _ _ p q => path_concat p q) dec vertices

-- Soundness of the actual syntax tree with a semantic rule and its full context.
theorem trace_entails {V : Type u} {D : V → Prop} {G : List (V → Prop)}
    {p : V → Prop}
    (t : Trace (fun q => q ∈ G) (Entails D) p) : Entails D G p :=
  trace_sound (fun _ h => premise_entails h)
    (fun _ _ h hs => compose hs h) t

-- Explicit distinction between semantic support and absence of counterevidence.
theorem no_counter_recovers_entailment {V : Type u} {D : V → Prop}
    {G : List (V → Prop)} {p : V → Prop}
    (dec : ∀ v, Decidable (p v))
    (h : ¬ ∃ v, D v ∧ (∀ q, q ∈ G → q v) ∧ ¬ p v) :
    Entails D G p := by
  intro v dv gv
  exact recover_from_decision (dec v) (fun np => h ⟨v, dv, gv, np⟩)

-- A failed test of one proof cannot count as a proof of its target's negation.
theorem local_failure_does_not_supply_rejection {Certificate : Type u}
    {accepts : Certificate → Prop} {p : Prop}
    (sound : ∀ c, accepts c → p)
    (accepted : ∃ c, accepts c) : ¬ (¬ p) := by
  intro np
  obtain ⟨c, hc⟩ := accepted
  exact np (sound c hc)


-- A bounded proof stage is generated by its sources, not by a rank assigned
-- to propositions in an epistemic network. Repeated conclusions are allowed.
inductive Stage {J : Type u} (base : J → Prop) (rule : List J → J → Prop) :
    Nat → J → Prop where
  | initial {j : J} : base j → Stage base rule 0 j
  | transition {n : Nat} {j : J} {gs : List J} :
      rule gs j → (∀ g, g ∈ gs → Stage base rule n g) → Stage base rule (n+1) j
  | lift {n : Nat} {j : J} : Stage base rule n j → Stage base rule (n+1) j

theorem stage_mono {J : Type u} {base : J → Prop} {rule : List J → J → Prop}
    {n m : Nat} (h : n ≤ m) {j : J} (t : Stage base rule n j) :
    Stage base rule m j := by
  induction h with
  | refl => exact t
  | step _ ih => exact .lift ih

theorem le_add_first (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le.refl
  | succ b ih => exact Nat.le.step ih

theorem le_add_second (a b : Nat) : b ≤ a + b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih => exact Nat.succ_le_succ ih

theorem finite_common_bound {J : Type u} (P : Nat → J → Prop)
    (mono : ∀ n m, n ≤ m → ∀ j, P n j → P m j)
    (xs : List J) (h : ∀ x, x ∈ xs → ∃ n, P n x) :
    ∃ n, ∀ x, x ∈ xs → P n x := by
  induction xs with
  | nil => exact ⟨0, fun _ hx => nomatch hx⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x List.mem_cons_self
    obtain ⟨b, hb⟩ := ih (fun z hz => h z (List.Mem.tail _ hz))
    refine ⟨a + b, ?_⟩
    intro z hz
    cases hz with
    | head => exact mono a (a + b) (le_add_first a b) x ha
    | tail _ ht => exact mono b (a + b) (le_add_second a b) z (hb z ht)

theorem trace_has_stage {J : Type u} {base : J → Prop} {rule : List J → J → Prop}
    {j : J} (t : Trace base rule j) : ∃ n, Stage base rule n j := by
  induction t with
  | initial h => exact ⟨0, .initial h⟩
  | @transition j gs r children ih =>
    obtain ⟨n, hn⟩ := finite_common_bound (Stage base rule)
      (fun _ _ h _ t => stage_mono h t) gs ih
    exact ⟨n+1, .transition r hn⟩

theorem stage_has_trace {J : Type u} {base : J → Prop} {rule : List J → J → Prop}
    {n : Nat} {j : J} (t : Stage base rule n j) : Trace base rule j := by
  induction t with
  | initial h => exact .initial h
  | transition h children ih => exact .transition h ih
  | lift t ih => exact ih

theorem trace_stage_equiv {J : Type u} {base : J → Prop} {rule : List J → J → Prop}
    (j : J) : Trace base rule j ↔ ∃ n, Stage base rule n j :=
  ⟨trace_has_stage, fun h => by
    obtain ⟨_, t⟩ := h
    exact stage_has_trace t⟩

def RuleEdge {J : Type u} (rule : List J → J → Prop) (a b : J) : Prop :=
  ∃ gs, rule gs b ∧ a ∈ gs

theorem trace_has_start {J : Type u} {base : J → Prop} {rule : List J → J → Prop}
    {j : J} (t : Trace base rule j) :
    ∃ s, (base s ∨ rule [] s) ∧ (s = j ∨ Path (RuleEdge rule) s j) := by
  induction t with
  | initial h => exact ⟨_, Or.inl h, Or.inl rfl⟩
  | @transition j gs r children ih =>
    cases gs with
    | nil => exact ⟨j, Or.inr r, Or.inl rfl⟩
    | cons g gs =>
      obtain ⟨s, hs, hp⟩ := ih g List.mem_cons_self
      have edge : RuleEdge rule g j := ⟨g :: gs, r, List.mem_cons_self⟩
      cases hp with
      | inl eq =>
        cases eq
        exact ⟨g, hs, Or.inr (.single edge)⟩
      | inr route => exact ⟨s, hs, Or.inr (.extend route edge)⟩

-- Certificates for the two polarities have distinct soundness conditions.
inductive InquiryState (positive negative : Prop) : Prop where
  | positiveOnly : positive → ¬ negative → InquiryState positive negative
  | negativeOnly : negative → ¬ positive → InquiryState positive negative
  | unresolved : ¬ positive → ¬ negative → InquiryState positive negative

theorem inquiry_cases (p pos neg : Prop)
    (soundPos : pos → p) (soundNeg : neg → ¬ p)
    (dp : Decidable pos) (dn : Decidable neg) : InquiryState pos neg := by
  cases dp with
  | isTrue hp =>
    exact .positiveOnly hp (fun hn => soundNeg hn (soundPos hp))
  | isFalse hp =>
    cases dn with
    | isTrue hn => exact .negativeOnly hn hp
    | isFalse hn => exact .unresolved hp hn

theorem inquiry_no_both {p pos neg : Prop}
    (soundPos : pos → p) (soundNeg : neg → ¬ p) :
    ¬ (pos ∧ neg) := fun h => soundNeg h.2 (soundPos h.1)

-- At a fixed interpretation, Aristotelian inclusion and exclusion
-- syllogisms can be validated without assuming their universal completeness.
theorem inclusion_chain {D : Type u} {A B C : D → Prop}
    (ab : ∀ x, A x → B x) (bc : ∀ x, B x → C x) :
    ∀ x, A x → C x := fun x ax => bc x (ab x ax)

theorem exclusion_chain {D : Type u} {A B C : D → Prop}
    (ab : ∀ x, A x → B x) (bc : ∀ x, B x → ¬ C x) :
    ∀ x, A x → ¬ C x := fun x ax => bc x (ab x ax)

theorem particular_from_witness {D : Type u} {A B C : D → Prop}
    (witness : ∃ x, A x ∧ B x) (bc : ∀ x, B x → C x) :
    ∃ x, A x ∧ C x := by
  obtain ⟨x, ax, bx⟩ := witness
  exact ⟨x, ax, bc x bx⟩

theorem particular_requires_witness {D : Type u} {A C : D → Prop}
    (h : ∃ x, A x ∧ C x) : ∃ x, A x := by
  obtain ⟨x, ax, _⟩ := h
  exact ⟨x, ax⟩


-- Necessity is tested on the raw syntax, independently of the truth predicate.
def RuleSound {J : Type u} (rule : List J → J → Prop) (valid : J → Prop) : Prop :=
  ∀ gs j, rule gs j → (∀ g, g ∈ gs → valid g) → valid j

def UniformTraceSound {J : Type u} (rule : List J → J → Prop) (valid : J → Prop) : Prop :=
  ∀ base : J → Prop, (∀ j, base j → valid j) → ∀ j, Trace base rule j → valid j

theorem rule_sound_iff_uniform_trace {J : Type u} (rule : List J → J → Prop)
    (valid : J → Prop) :
    RuleSound rule valid ↔ UniformTraceSound rule valid := by
  constructor
  · intro h base hb j t
    exact trace_sound hb h t
  · intro h gs j r sources
    apply h (fun g => g ∈ gs) sources j
    exact .transition r (fun g hg => .initial hg)

theorem actual_trace_sound_iff_local {J : Type u} (base : J → Prop)
    (rule : List J → J → Prop) (valid : J → Prop) :
    (∀ j, Trace base rule j → valid j) ↔
      ((∀ j, base j → valid j) ∧
       (∀ gs j, rule gs j → (∀ g, g ∈ gs → Trace base rule g) →
         (∀ g, g ∈ gs → valid g) → valid j)) := by
  constructor
  · intro h
    exact ⟨fun j b => h j (.initial b),
      fun _ j r sub _ => h j (.transition r sub)⟩
  · intro h j t
    induction t with
    | initial b => exact h.1 _ b
    | transition r sub ih => exact h.2 _ _ r sub ih

-- Exhaustiveness is necessary for a uniform argument by these very branches:
-- choose the disjunction of branch membership as the conclusion.
theorem coverage_iff_uniform_cases {V : Type u} (D A B : V → Prop) :
    (∀ v, D v → A v ∨ B v) ↔
    (∀ p : V → Prop,
       (∀ v, D v → A v → p v) →
       (∀ v, D v → B v → p v) →
       ∀ v, D v → p v) := by
  constructor
  · intro split p left right v dv
    cases split v dv with
    | inl av => exact left v dv av
    | inr bv => exact right v dv bv
  · intro uniform v dv
    exact uniform (fun w => A w ∨ B w)
      (fun _ _ av => Or.inl av) (fun _ _ bv => Or.inr bv) v dv

-- Replacing a target preserves proof in every context exactly when the
-- replacement entails the original in the same domain.
theorem target_replacement_iff {V : Type u} (D : V → Prop) (old new : V → Prop) :
    (∀ v, D v → new v → old v) ↔
      (∀ G : List (V → Prop), Entails D G new → Entails D G old) := by
  constructor
  · intro h G e v dv gv
    exact h v dv (e v dv gv)
  · intro h v dv nv
    apply h [new] (premise_entails List.mem_cons_self) v dv
    intro q mq
    cases mq with
    | head => exact nv
    | tail _ m => nomatch m

theorem preserve_target_both_directions {V : Type u} (D : V → Prop) (old new : V → Prop)
    (equiv : ∀ v, D v → (old v ↔ new v)) :
    ∀ G : List (V → Prop), Entails D G old ↔ Entails D G new :=
  fun G => ⟨(target_replacement_iff D new old).mp
      (fun v dv => (equiv v dv).mp) G,
    (target_replacement_iff D old new).mp
      (fun v dv => (equiv v dv).mpr) G⟩

end WaslFasl.PreliminariesFourTransition
