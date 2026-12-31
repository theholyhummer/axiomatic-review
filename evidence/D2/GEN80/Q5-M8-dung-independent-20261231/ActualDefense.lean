import Init
namespace ActualDefense
universe u
variable {J : Type u}
structure Network (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  actualEdge : ∀ i j,N i j → H i ∧ H j
  classify : ∀ i,H i → (∀ s,¬ N s i) ∨ ∃ s,N s i
variable (G : Network J)
def Origin (x : J) := G.H x ∧ ∀ s,¬ G.N s x
inductive Path : J → J → Prop
| refl (x : J) : Path x x
| tail {a b c : J} : Path a b → G.N b c → Path a c

def B (x : J) := ∃ r,Origin G r ∧ Path G r x

theorem join {a b c : J} (p : Path G a b) (q : Path G b c) : Path G a c := by
  induction q with
  | refl => exact p
  | tail _ e ih => exact Path.tail ih e

theorem rootCarries {a b : J} (h : B G a) (p : Path G a b) : B G b := by
  rcases h with ⟨r,root,q⟩
  exact ⟨r,root,join G q p⟩

-- A precise formal source-removal challenge representation, not a claim
-- that every ordinary philosophical attack is a decisive rebuttal. Each
-- P represents an ACTUALLY granted right; challenge C(s,x) is indexed by
-- the very actual working prior-right edge (N*/6), not an alternative proof.
abbrev Site := {x : J // G.H x}
inductive Arg : Type u
| positive (x : Site G)
| challenge (s x : Site G) (actual : G.N s.val x.val)

inductive Attack : Arg G → Arg G → Prop
| sourceMissing (s x : Site G) (e : G.N s.val x.val) :
    Attack (.challenge s x e) (.positive x)
| sourceAnswers (s x : Site G) (e : G.N s.val x.val) :
    Attack (.positive s) (.challenge s x e)
-- Self-attack is a stipulated SYMBOLIC challenge behavior used to test
-- the insufficiency of preferred/stable skepticism even with a unique
-- extension. It does not assert these challenges are actual propositions
-- with decisive proof, or impose a new normative premise on the book.
| challengeSelf (s x : Site G) (e : G.N s.val x.val) :
    Attack (.challenge s x e) (.challenge s x e)

def AllPositive : Arg G → Prop
| .positive _ => True
| .challenge _ _ _ => False

def RootedPositive : Arg G → Prop
| .positive x => B G x.val
| .challenge _ _ _ => False

def Defends (S : Arg G → Prop) (a : Arg G) : Prop :=
  ∀ b,Attack G b a → ∃ c,S c ∧ Attack G c b

def Closed (S : Arg G → Prop) : Prop := ∀ a,Defends G S a → S a

def ConflictFree (S : Arg G → Prop) : Prop :=
  ∀ a b,S a → S b → ¬ Attack G a b

def Admissible (S : Arg G → Prop) : Prop :=
  ConflictFree G S ∧ ∀ a,S a → Defends G S a

def Complete (S : Arg G → Prop) : Prop :=
  ConflictFree G S ∧ ∀ a,S a ↔ Defends G S a

def Preferred (S : Arg G → Prop) : Prop :=
  Admissible G S ∧ ∀ T,Admissible G T → (∀ a,S a → T a) → ∀a,T a → S a

def Stable (S : Arg G → Prop) : Prop :=
  ConflictFree G S ∧ ∀ a,¬ S a → ∃ b,S b ∧ Attack G b a

-- Least pre-fixed point, impredicatively specified without assuming finite
-- stages or computing a finite grounded proof. We prove fixpoint and
-- conflict-freeness for this exact challenge representation below.
def Grounded (a : Arg G) : Prop := ∀ S,Closed G S → S a

theorem defends_mono {S T : Arg G → Prop} {a : Arg G}
    (sub : ∀ b,S b → T b) (d : Defends G S a) : Defends G T a := by
  intro b attack
  rcases d b attack with ⟨c,mem,answer⟩
  exact ⟨c,sub c mem,answer⟩

theorem grounded_closed : Closed G (Grounded G) := by
  intro a d S closed
  exact closed a (defends_mono G (fun b h => h S closed) d)

theorem grounded_defended {a : Arg G} (h : Grounded G a) : Defends G (Grounded G) a := by
  apply h (Defends G (Grounded G))
  intro b d
  exact defends_mono G (grounded_closed G) d

theorem no_positive_attacks_positive {s x : Site G} :
    ¬ Attack G (.positive s) (.positive x) := by
  intro h
  cases h

theorem positive_set_conflict_free : ConflictFree G (AllPositive G) := by
  intro a b ha hb e
  cases e with
  | sourceMissing _ _ _ => exact ha
  | sourceAnswers _ _ _ => exact hb
  | challengeSelf _ _ _ => exact ha

theorem no_all_positive_attacker_of_positive {b : Arg G} {x : Site G}
    (mem : AllPositive G b) (attacks : Attack G b (.positive x)) : False := by
  cases attacks with
  | sourceMissing _ _ _ => exact mem

theorem no_rooted_attacker_of_positive {b : Arg G} {x : Site G}
    (mem : RootedPositive G b) (attacks : Attack G b (.positive x)) : False := by
  cases attacks with
  | sourceMissing _ _ _ => exact mem

-- Exact joint fidelity: in a positive-only extension, defending P_x
-- requires all actually working N-source rights, and conversely. A real
-- joint source is not replaced by one mere alternative defeater.
theorem positive_defense_iff_all_actual_sources
    {S : Arg G → Prop} (positiveOnly : ∀ a,S a → AllPositive G a) (x : Site G) :
    Defends G S (.positive x) ↔ ∀ s : Site G,G.N s.val x.val → S (.positive s) := by
  constructor
  · intro d s e
    rcases d (.challenge s x e) (.sourceMissing s x e) with ⟨b,mem,answer⟩
    cases answer with
    | sourceAnswers _ _ _ => exact mem
    | challengeSelf _ _ _ => exact False.elim (positiveOnly _ mem)
  · intro all b e
    cases e with
    | sourceMissing s _ e => exact ⟨.positive s,all s e,.sourceAnswers s x e⟩

theorem all_positive_closed : Closed G (AllPositive G) := by
  intro a d
  cases a with
  | positive _ => trivial
  | challenge s x e =>
    rcases d (.positive s) (.sourceAnswers s x e) with ⟨b,mem,atk⟩
    exact no_all_positive_attacker_of_positive G mem atk

theorem grounded_positive {a : Arg G} (h : Grounded G a) : AllPositive G a :=
  h _ (all_positive_closed G)

theorem grounded_complete : Complete G (Grounded G) := by
  constructor
  · intro a b ha hb e
    exact positive_set_conflict_free G a b (grounded_positive G ha) (grounded_positive G hb) e
  · intro a
    exact ⟨grounded_defended G,grounded_closed G a⟩

-- The symbolic normative-root predicate lifted to this very AF is a
-- pre-fixed defense set. One source suffices for actual root-reachability,
-- but defending P_x required ALL source challenges above.
theorem rooted_positive_closed : Closed G (RootedPositive G) := by
  intro a d
  cases a with
  | challenge s x e =>
    rcases d (.positive s) (.sourceAnswers s x e) with ⟨b,mem,atk⟩
    exact no_rooted_attacker_of_positive G mem atk
  | positive x =>
    rcases G.classify x.val x.property with noPrior | ⟨s,e⟩
    · exact ⟨x.val,⟨x.property,noPrior⟩,Path.refl x.val⟩
    · let src : Site G := ⟨s,(G.actualEdge _ _ e).1⟩
      rcases d (.challenge src x e) (.sourceMissing src x e) with ⟨b,mem,atk⟩
      cases atk with
      | sourceAnswers _ _ _ =>
        have r : B G s := mem
        exact rootCarries G r (Path.tail (Path.refl s) e)
      | challengeSelf _ _ _ => exact False.elim mem

theorem grounded_actual_positive_has_connected_origin (x : Site G)
    (h : Grounded G (.positive x)) : B G x.val :=
  h (RootedPositive G) (rooted_positive_closed G)

-- This exact skeptical-complete theorem is constructively independent of
-- possible infinite graph width and length. Its *application* needs proof
-- that actual H entails all-complete membership in this very AF.
def SkepticalComplete (a : Arg G) := ∀ S,Complete G S → S a

theorem skeptical_complete_iff_grounded {a : Arg G} :
    SkepticalComplete G a ↔ Grounded G a := by
  constructor
  · intro h; exact h _ (grounded_complete G)
  · intro h S c
    exact h S (fun a d => (c.2 a).2 d)

theorem skeptical_complete_actual_has_connected_origin (x : Site G)
    (skeptical : SkepticalComplete G (.positive x)) : B G x.val :=
  grounded_actual_positive_has_connected_origin G x ((skeptical_complete_iff_grounded G).1 skeptical)

-- Even UNIQUE preferred/stable cannot supply this. All actual P's form
-- the maximal/stable extension in the above representation. These are
-- conditional theorems about a supplied actual N/H network; no existence
-- of a rootless actual epistemic H network is claimed.
theorem actual_all_positive_admissible : Admissible G (AllPositive G) := by
  refine ⟨positive_set_conflict_free G,?_⟩
  intro a mem
  cases a with
  | positive x =>
    exact (positive_defense_iff_all_actual_sources G (fun _ h => h) x).2 (fun _ _ => trivial)
  | challenge _ _ _ => exact False.elim mem

theorem admissible_subset_all_positive {S : Arg G → Prop} (h : Admissible G S) :
    ∀ a,S a → AllPositive G a := by
  intro a mem
  cases a with
  | positive _ => trivial
  | challenge s x e => exact h.1 _ _ mem mem (.challengeSelf s x e)

theorem all_positive_preferred : Preferred G (AllPositive G) := by
  refine ⟨actual_all_positive_admissible G,?_⟩
  intro T adm _
  exact admissible_subset_all_positive G adm

theorem all_actual_positive_skeptical_preferred (x : Site G) :
    ∀ S,Preferred G S → S (.positive x) := by
  intro S p
  exact p.2 _ (actual_all_positive_admissible G)
    (admissible_subset_all_positive G p.1) _ trivial

theorem all_positive_stable : Stable G (AllPositive G) := by
  refine ⟨positive_set_conflict_free G,?_⟩
  intro a outside
  cases a with
  | positive _ => exact False.elim (outside trivial)
  | challenge s x e => exact ⟨.positive s,trivial,.sourceAnswers s x e⟩

-- Explicit local case-classification for membership suffices for stable
-- positive membership; without importing classical axioms, the purely
-- constructive statement is that its exclusion is impossible.
theorem stable_positive_not_excluded (x : Site G) {S : Arg G → Prop}
    (s : Stable G S) : ¬¬ S (.positive x) := by
  intro outside
  rcases s.2 _ outside with ⟨b,mem,atk⟩
  cases atk with
  | sourceMissing y _ e => exact s.1 _ _ mem mem (.challengeSelf y x e)

theorem all_actual_positive_skeptical_stable_if_classified (x : Site G)
    (classified : ∀ S : Arg G → Prop,Decidable (S (.positive x))) :
    ∀ S,Stable G S → S (.positive x) := by
  intro S s
  cases classified S with
  | isTrue h => exact h
  | isFalse n => exact False.elim (stable_positive_not_excluded G x s n)

-- The conditional separation uses only verified actual H as supplied data.
-- If the title's root is denied, the same exact actual source-challenge AF
-- still has all P's skeptical preferred, but not skeptical complete.
theorem no_root_separates_skeptical_preferred_from_complete (x : Site G)
    (noRoot : ¬ B G x.val) :
    (∀ S,Preferred G S → S (.positive x)) ∧ ¬ SkepticalComplete G (.positive x) :=
  ⟨all_actual_positive_skeptical_preferred G x,
    fun h => noRoot (skeptical_complete_actual_has_connected_origin G x h)⟩

-- Exact link to M1's preservation requirement: the profile of every
-- complete extension preserves direct sources and pure joint transfer
-- conditionals, not automatically the actual EXTRA laws/field conditions.
def Profile (S : Arg G → Prop) (x : J) := ∃ h : G.H x,S (.positive ⟨x,h⟩)

theorem complete_profile_preserves_direct {S : Arg G → Prop} (c : Complete G S)
    {x : J} (o : Origin G x) : Profile G S x := by
  refine ⟨o.1,(c.2 (.positive ⟨x,o.1⟩)).2 ?_⟩
  intro b atk
  cases atk with
  | sourceMissing s _ e => exact False.elim (o.2 s.val e)

theorem complete_profile_preserves_pure_joint_transfer {S : Arg G → Prop}
    (c : Complete G S) {x : J} (ne : ∃ s,G.N s x)
    (all : ∀ s,G.N s x → Profile G S s) : Profile G S x := by
  rcases ne with ⟨r,e⟩
  have actual := (G.actualEdge _ _ e).2
  let xSite : Site G := ⟨x,actual⟩
  refine ⟨actual,(c.2 (.positive xSite)).2 ?_⟩
  intro b atk
  cases atk with
  | sourceMissing s _ edge =>
    rcases all s.val edge with ⟨h,mem⟩
    have sm : S (.positive s) := mem
    exact ⟨.positive s,sm,.sourceAnswers s xSite edge⟩

-- This is the exact independent adequacy receipt needed to transport
-- Dung skeptical-complete/grounded membership into the book. M1 can use
-- a complete-extension profile only if it preserves actual original
-- field/operative material; this is NOT inferred from completeness alone.
theorem actual_all_complete_profiles_admitted_supplies_origin
    {x : J} (hx : G.H x) (D : (J → Prop) → Prop)
    (adequacy : ∀ S,Complete G S → D (Profile G S))
    (entails : ∀ v,D v → v x) : B G x := by
  have h := entails (Profile G (Grounded G)) (adequacy _ (grounded_complete G))
  rcases h with ⟨actual,mem⟩
  exact grounded_actual_positive_has_connected_origin G ⟨x,hx⟩ mem

theorem absent_connected_origin_means_grounded_profile_not_admitted
    {x : J} (D : (J → Prop) → Prop) (entails : ∀ v,D v → v x)
    (noRoot : ¬ B G x) : ¬ D (Profile G (Grounded G)) := by
  intro good
  rcases entails _ good with ⟨h,mem⟩
  exact noRoot (grounded_actual_positive_has_connected_origin G ⟨x,h⟩ mem)

-- General actual-role-aligned defense bridge, independent of the constructed
-- AF. `Rep` names the SAME original grant occurrence, not just proposition.
-- For a transferred represented right, a designated attack must be such
-- that every available defender of it has an actual operative source path
-- into that right. Other attackers/defenders need not obey this condition.
universe v
variable {A : Type v}
def DefendsBy (attack : A → A → Prop) (S : A → Prop) (a : A) : Prop :=
  ∀ b,attack b a → ∃ c,S c ∧ attack c b
def ClosedBy (attack : A → A → Prop) (S : A → Prop) : Prop :=
  ∀ a,DefendsBy attack S a → S a
def LeastDefense (attack : A → A → Prop) (a : A) : Prop :=
  ∀ S,ClosedBy attack S → S a

theorem independently_role_aligned_least_defense_supplies_origin
    (attack : A → A → Prop) (Rep : A → J → Prop)
    (roleReceipt : ∀ a x,Rep a x → G.H x → (∃ s,G.N s x) →
       ∃ b,attack b a ∧ ∀ c,attack c b →
         ∃ y,Rep c y ∧ G.H y ∧ Path G y x)
    {a : A} {x : J} (grounded : LeastDefense attack a)
    (represented : Rep a x) (actual : G.H x) : B G x := by
  let P : A → Prop := fun arg => ∀ z,Rep arg z → G.H z → B G z
  have closed : ClosedBy attack P := by
    intro arg d z rep hz
    rcases G.classify z hz with direct | transfer
    · exact ⟨z,⟨hz,direct⟩,Path.refl z⟩
    · rcases roleReceipt arg z rep hz transfer with ⟨b,attackArg,receipt⟩
      rcases d b attackArg with ⟨c,cp,defender⟩
      rcases receipt c defender with ⟨y,repC,hy,actualPath⟩
      exact rootCarries G (cp y repC hy) actualPath
  exact grounded P closed x represented actual

-- The actual source-removal challenge construction WITHOUT added symbolic
-- self-attacks meets the above role receipt by the exact source indexing.
-- Self-attacks in the earlier AF served only the stronger preferred/stable
-- diagnostic; the constructive affirmative route does not require them.
inductive PureAttack : Arg G → Arg G → Prop
| sourceMissing (s x : Site G) (e : G.N s.val x.val) :
    PureAttack (.challenge s x e) (.positive x)
| sourceAnswers (s x : Site G) (e : G.N s.val x.val) :
    PureAttack (.positive s) (.challenge s x e)

def SameActualOccurrence : Arg G → J → Prop
| .positive x, z => x.val = z
| .challenge _ _ _, _ => False

theorem pure_challenge_actual_role_receipt :
    ∀ a x,SameActualOccurrence G a x → G.H x → (∃ s,G.N s x) →
       ∃ b,PureAttack G b a ∧ ∀ c,PureAttack G c b →
         ∃ y,SameActualOccurrence G c y ∧ G.H y ∧ Path G y x := by
  intro a x rep hx transfer
  cases a with
  | challenge _ _ _ => exact False.elim rep
  | positive loc =>
    change loc.val = x at rep
    cases rep
    rcases transfer with ⟨s,e⟩
    let src : Site G := ⟨s,(G.actualEdge _ _ e).1⟩
    refine ⟨.challenge src loc e,.sourceMissing src loc e,?_⟩
    intro c defender
    cases defender with
    | sourceAnswers _ _ _ =>
      exact ⟨s,rfl,(G.actualEdge _ _ e).1,Path.tail (Path.refl s) e⟩

theorem pure_grounded_actual_source_has_origin (x : Site G)
    (h : LeastDefense (PureAttack G) (.positive x)) : B G x.val :=
  independently_role_aligned_least_defense_supplies_origin G (PureAttack G)
    (SameActualOccurrence G) (pure_challenge_actual_role_receipt G) h rfl x.property

-- A genuinely well-founded winning defense receipt, arbitrary branching.
-- This is a sufficient structural strategy certificate, not an assertion
-- that every H or every arbitrary infinite dialogue is so certified.
universe w
structure TerminatingDefense (attack : A → A → Prop) (a : A) where
  Position : Type w
  claim : Position → A
  smaller : Position → Position → Prop
  terminates : WellFounded smaller
  start : Position
  startsAt : claim start = a
  checkedReply : ∀ p b,attack b (claim p) →
    ∃ q,smaller q p ∧ attack (claim q) b

theorem terminating_defense_certificate_is_least_grounded
    {attack : A → A → Prop} {a : A} (s : TerminatingDefense.{v,w} attack a) :
    LeastDefense attack a := by
  intro P closed
  have all : ∀ p : s.Position,P (s.claim p) := by
    intro p
    apply s.terminates.induction p
    intro p ih
    apply closed _
    intro b atk
    rcases s.checkedReply p b atk with ⟨q,smaller,answer⟩
    exact ⟨s.claim q,ih q smaller,answer⟩
  exact s.startsAt ▸ all s.start

theorem actual_winning_source_challenge_strategy_supplies_origin (x : Site G)
    (winning : TerminatingDefense.{u,w} (PureAttack G) (.positive x)) : B G x.val :=
  pure_grounded_actual_source_has_origin G x (terminating_defense_certificate_is_least_grounded winning)

-- Direct self-free complete/grounded bridge; the optional symbolic
-- self-attack case above is NOT used by this affirmative theorem.
def PureComplete (S : Arg G → Prop) : Prop :=
  (∀ a b,S a → S b → ¬ PureAttack G a b) ∧
  ∀ a,S a ↔ DefendsBy (PureAttack G) S a

theorem pure_least_closed : ClosedBy (PureAttack G) (LeastDefense (PureAttack G)) := by
  intro a d S closed
  apply closed a
  intro b atk
  rcases d b atk with ⟨c,least,answer⟩
  exact ⟨c,least S closed,answer⟩

theorem pure_least_defended {a : Arg G} (h : LeastDefense (PureAttack G) a) :
    DefendsBy (PureAttack G) (LeastDefense (PureAttack G)) a := by
  apply h (DefendsBy (PureAttack G) (LeastDefense (PureAttack G)))
  intro a d
  intro b atk
  rcases d b atk with ⟨c,mem,answer⟩
  exact ⟨c,pure_least_closed G c mem,answer⟩

theorem pure_all_positive_closed : ClosedBy (PureAttack G) (AllPositive G) := by
  intro a d
  cases a with
  | positive _ => trivial
  | challenge s x e =>
    rcases d (.positive s) (.sourceAnswers s x e) with ⟨b,mem,atk⟩
    cases atk with
    | sourceMissing _ _ _ => exact mem

theorem pure_least_is_complete : PureComplete G (LeastDefense (PureAttack G)) := by
  refine ⟨?_,fun a => ⟨pure_least_defended G,pure_least_closed G a⟩⟩
  intro a b ha hb e
  have aPos := ha _ (pure_all_positive_closed G)
  have bPos := hb _ (pure_all_positive_closed G)
  cases e with
  | sourceMissing _ _ _ => exact aPos
  | sourceAnswers _ _ _ => exact bPos

theorem pure_skeptical_complete_actual_has_origin (x : Site G)
    (skeptical : ∀ S,PureComplete G S → S (.positive x)) : B G x.val :=
  pure_grounded_actual_source_has_origin G x (skeptical _ (pure_least_is_complete G))

theorem pure_complete_profile_preserves_direct {S : Arg G → Prop}
    (c : PureComplete G S) {x : J} (o : Origin G x) : Profile G S x := by
  refine ⟨o.1,(c.2 (.positive ⟨x,o.1⟩)).2 ?_⟩
  intro b atk
  cases atk with
  | sourceMissing s _ e => exact False.elim (o.2 s.val e)

theorem pure_complete_profile_preserves_joint_transfer {S : Arg G → Prop}
    (c : PureComplete G S) {x : J} (ne : ∃ s,G.N s x)
    (all : ∀ s,G.N s x → Profile G S s) : Profile G S x := by
  rcases ne with ⟨r,e⟩
  have actual := (G.actualEdge _ _ e).2
  let loc : Site G := ⟨x,actual⟩
  refine ⟨actual,(c.2 (.positive loc)).2 ?_⟩
  intro b atk
  cases atk with
  | sourceMissing s _ edge =>
    rcases all s.val edge with ⟨h,mem⟩
    have sm : S (.positive s) := mem
    exact ⟨.positive s,sm,.sourceAnswers s loc edge⟩

theorem pure_complete_adequacy_to_actual_field_supplies_origin
    {x : J} (D : (J → Prop) → Prop)
    (adequacy : ∀ S,PureComplete G S → D (Profile G S))
    (entails : ∀ v,D v → v x) : B G x := by
  rcases entails _ (adequacy _ (pure_least_is_complete G)) with ⟨h,mem⟩
  exact pure_grounded_actual_source_has_origin G ⟨x,h⟩ mem

#print axioms positive_defense_iff_all_actual_sources
#print axioms grounded_closed
#print axioms grounded_defended
#print axioms grounded_complete
#print axioms rooted_positive_closed
#print axioms grounded_actual_positive_has_connected_origin
#print axioms skeptical_complete_iff_grounded
#print axioms skeptical_complete_actual_has_connected_origin
#print axioms actual_all_positive_admissible
#print axioms all_positive_preferred
#print axioms all_actual_positive_skeptical_preferred
#print axioms all_positive_stable
#print axioms stable_positive_not_excluded
#print axioms all_actual_positive_skeptical_stable_if_classified
#print axioms no_root_separates_skeptical_preferred_from_complete
#print axioms complete_profile_preserves_direct
#print axioms complete_profile_preserves_pure_joint_transfer
#print axioms actual_all_complete_profiles_admitted_supplies_origin
#print axioms absent_connected_origin_means_grounded_profile_not_admitted
#print axioms independently_role_aligned_least_defense_supplies_origin
#print axioms pure_challenge_actual_role_receipt
#print axioms pure_grounded_actual_source_has_origin
#print axioms terminating_defense_certificate_is_least_grounded
#print axioms actual_winning_source_challenge_strategy_supplies_origin
#print axioms pure_least_is_complete
#print axioms pure_skeptical_complete_actual_has_origin
#print axioms pure_complete_profile_preserves_direct
#print axioms pure_complete_profile_preserves_joint_transfer
#print axioms pure_complete_adequacy_to_actual_field_supplies_origin
end ActualDefense
