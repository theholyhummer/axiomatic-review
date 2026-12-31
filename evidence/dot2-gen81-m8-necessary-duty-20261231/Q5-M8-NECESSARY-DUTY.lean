import Lean
namespace D2M8NecessaryDuty

universe u
variable {I : Type u}

-- Exact material rights of the actual granting occurrences, not just
-- truth values of their contents or alternative grants of same content.
def Duty (e : I → I → Prop) (H : I → Prop) : Prop :=
  ∀ s t, e s t → H t → H s

inductive Path (e : I → I → Prop) : I → I → Prop where
  | self (x) : Path e x x
  | step {a b c} : Path e a b → e b c → Path e a c

theorem path_extend {e : I → I → Prop} {a b c : I}
    (p : Path e a b) (h : e b c) : Path e a c :=
  Path.step p h

theorem path_concat {e : I → I → Prop} {a b c : I}
    (p : Path e a b) (q : Path e b c) : Path e a c := by
  induction q with
  | self => exact p
  | step q h ih => exact Path.step ih h

theorem path_duty {e : I → I → Prop} {H : I → Prop}
    (necessary : Duty e H) {s t : I} (p : Path e s t) :
    H t → H s := by
  induction p with
  | self => exact fun h => h
  | step p h ih => exact fun ht => ih (necessary _ _ h ht)

-- Q2 M22 gives actual antecedent necessity, not reverse sufficiency.
theorem all_materials_necessary {e : I → I → Prop} {H : I → Prop}
    (necessary : Duty e H) (t : I) (ht : H t) :
    ∀ s, e s t → H s := by
  intro s he
  exact necessary s t he ht

theorem all_exact_ancestors_positive {e : I → I → Prop} {H : I → Prop}
    (necessary : Duty e H) (t : I) (ht : H t) :
    ∀ s, Path e s t → H s := by
  intro s hs
  exact path_duty necessary hs ht

def Cone (e : I → I → Prop) (t : I) : I → Prop :=
  fun s => Path e s t

def ConeSub (e : I → I → Prop) (s t : I) : Prop :=
  ∀ i, Cone e s i → Cone e t i

-- Proper inclusion has a positive witness of a member of the upper cone
-- absent from the lower, rather than a classical inequality of functions.
def StrictCone (e : I → I → Prop) (s t : I) : Prop :=
  ConeSub e s t ∧ ∃ i, Cone e t i ∧ ¬ Cone e s i

theorem source_cone_inclusion {e : I → I → Prop} {s t : I}
    (he : e s t) : ConeSub e s t := by
  intro i hi
  exact Path.step hi he

theorem path_cone_inclusion {e : I → I → Prop} {s t : I}
    (he : Path e s t) : ConeSub e s t := by
  intro i hi
  exact path_concat hi he

theorem source_cone_shrinks {e : I → I → Prop} {s t : I}
    (he : e s t) (noReturn : ¬ Path e t s) : StrictCone e s t :=
  ⟨source_cone_inclusion he,⟨t,Path.self t,noReturn⟩⟩

theorem equal_cone_if_return {e : I → I → Prop} {s t : I}
    (he : e s t) (hret : Path e t s) :
    ConeSub e s t ∧ ConeSub e t s :=
  ⟨source_cone_inclusion he,path_cone_inclusion hret⟩

theorem no_strict_cone_if_return {e : I → I → Prop} {s t : I}
    (he : e s t) (hret : Path e t s) : ¬ StrictCone e s t := by
  intro hs
  obtain ⟨i,hi,hnot⟩ := hs.2
  exact hnot ((equal_cone_if_return he hret).2 i hi)

theorem strict_cone_trans {e : I → I → Prop} {a b c : I}
    (hab : StrictCone e a b) (hbc : StrictCone e b c) :
    StrictCone e a c := by
  refine ⟨(fun i hi => hbc.1 i (hab.1 i hi)),?_⟩
  obtain ⟨i,hi,hnot⟩ := hbc.2
  exact ⟨i,hi,fun hai => hnot (hab.1 i hai)⟩

theorem strict_cone_irrefl {e : I → I → Prop} (t : I) :
    ¬ StrictCone e t t := by
  intro h
  obtain ⟨i,hi,hnot⟩ := h.2
  exact hnot hi

def A (H : I → Prop) (e : I → I → Prop) (r : I) : Prop :=
  H r ∧ ¬ ∃ s, e s r ∧ H s

-- A criterion can be a root when its actual right works in the grant
-- and that exact granting occurrence is independently known to have
-- no incoming normative transfer. Its positive right is recovered from
-- target positivity by exact source duty rather than from a label.
theorem positive_criterion_from_actual_duty
    {H : I → Prop} {e : I → I → Prop} (duty : Duty e H)
    {c t : I} (ht : H t) (actualCriterionRightSource : e c t)
    (independent : ¬ ∃ s, e s c ∧ H s) :
    A H e c ∧ Path e c t :=
  ⟨⟨duty c t actualCriterionRightSource ht,independent⟩,
    Path.step (Path.self c) actualCriterionRightSource⟩

-- Stronger source-duty receipt classification, stronger than native Q2 M10:
-- (1) no prior actual right worked; (2) criterion-point source verified
-- independent; (3) one actual necessary source with a strictly smaller
-- exact-duty cone. No appeal to unused alternative grant.
inductive Receipt (H : I → Prop) (e : I → I → Prop) (t : I) : Type u where
  | direct : (¬ ∃ s, e s t ∧ H s) → Receipt H e t
  | criterion (c : I) : e c t → (¬ ∃ s, e s c ∧ H s) → Receipt H e t
  | source (s : I) : e s t → (¬ Path e t s) → Receipt H e t

def MinimalIn (e : I → I → Prop) (target m : I) : Prop :=
  Path e m target ∧
    ∀ s, Path e s target → ¬ StrictCone e s m

-- A structural minimum, IF independently supplied, becomes positive via
-- actual necessity of the original target. It need not be asserted H
-- separately as part of the minimum witness.
theorem minimum_positive {H : I → Prop} {e : I → I → Prop}
    (duty : Duty e H) {t m : I} (ht : H t) (hm : MinimalIn e t m) :
    H m := path_duty duty hm.1 ht

theorem root_from_minimum_or_criterion {H : I → Prop} {e : I → I → Prop}
    (duty : Duty e H) (receipts : ∀ t, H t → Nonempty (Receipt H e t))
    (t m : I) (ht : H t) (hm : MinimalIn e t m) :
    ∃ r, A H e r ∧ Path e r t := by
  have hpos := minimum_positive duty ht hm
  obtain ⟨g⟩ := receipts m hpos
  cases g with
  | direct h => exact ⟨m,⟨hpos,h⟩,hm.1⟩
  | criterion c hs hi =>
    have h := positive_criterion_from_actual_duty duty hpos hs hi
    exact ⟨c,h.1,path_concat h.2 hm.1⟩
  | source s hs hret =>
    have hp : Path e s t := path_concat (Path.step (Path.self s) hs) hm.1
    exact False.elim (hm.2 s hp (source_cone_shrinks hs hret))

-- Alternative non-finite constructive branch: accessibility of strict
-- inclusion of actual necessary-duty cones, not size of proof syntax,
-- and no blanket well-foundedness of every edge. If a direct criterion
-- receipt is found, it terminates immediately.
theorem root_from_accessible_duty_cone {H : I → Prop} {e : I → I → Prop}
    (duty : Duty e H) (receipts : ∀ t, H t → Nonempty (Receipt H e t))
    (t : I) (acc : Acc (StrictCone e) t) :
    H t → ∃ r, A H e r ∧ Path e r t := by
  induction acc with
  | intro t prev ih =>
    intro ht
    obtain ⟨g⟩ := receipts t ht
    cases g with
    | direct h => exact ⟨t,⟨ht,h⟩,Path.self t⟩
    | criterion c hs hi =>
      have hh := positive_criterion_from_actual_duty duty ht hs hi
      exact ⟨c,hh.1,hh.2⟩
    | source s hs hret =>
      have hpos := duty s t hs ht
      obtain ⟨r,hr,hp⟩ := ih s (source_cone_shrinks hs hret) hpos
      exact ⟨r,hr,Path.step hp hs⟩

theorem whole_from_accessible_duty_cones
    {H Used : I → Prop} {e : I → I → Prop}
    (duty : Duty e H) (receipts : ∀ t, H t → Nonempty (Receipt H e t))
    (actual : ∀ t, Used t → H t)
    (access : ∀ t, Used t → Acc (StrictCone e) t) :
    ∀ t, Used t → ∃ r, A H e r ∧ Path e r t := by
  intro t ht
  exact root_from_accessible_duty_cone duty receipts t (access t ht) (actual t ht)

-- Restriction: preservation of all necessary duties from exact receipts
-- does not make an independently provable alternative a prior edge.
-- The law-side claim must be given as actual source relation before path
-- transitive necessity applies.
theorem source_claim_of_same_direction {e : I → I → Prop} {H : I → Prop}
    (duty : Duty e H) {t s : I} (ht : H t)
    (sameExactReceipt : Path e s t) : H s :=
  path_duty duty sameExactReceipt ht

-- Exact structural check of the *native* Q4 illustration D1A4001F,
-- not a new normative model. In its Nat graph n+1 -> n, each cone has
-- an explicitly proper smaller predecessor cone; structural minimality
-- cannot follow from acyclicity/local necessity alone.
def NativeQ4Edge (s t : Nat) : Prop := s = t+1

theorem native_path_order {s t : Nat} (p : Path NativeQ4Edge s t) : t ≤ s := by
  induction p with
  | self => exact Nat.le_refl _
  | step p he ih =>
    change _ = _ + 1 at he
    rw [he] at ih
    exact Nat.le_trans (Nat.le_succ _) ih

theorem native_every_cone_has_smaller (n : Nat) :
    NativeQ4Edge (n+1) n ∧ StrictCone NativeQ4Edge (n+1) n := by
  refine ⟨rfl,source_cone_shrinks rfl ?_⟩
  intro h
  exact Nat.not_succ_le_self n (native_path_order h)

theorem native_no_structural_minimum (t : Nat) :
    ¬ ∃ m, MinimalIn NativeQ4Edge t m := by
  intro h
  obtain ⟨m,hm⟩ := h
  have hsmall := native_every_cone_has_smaller m
  have hp : Path NativeQ4Edge (m+1) t :=
    path_concat (Path.step (Path.self (m+1)) hsmall.1) hm.1
  exact hm.2 (m+1) hp hsmall.2

-- Still weaker accessibility: only actual right-bearing source steps
-- with strict cone reduction are relevant; no accessibility is required
-- for irrelevant or unavailable smaller cones.
def ActualDescent (H : I → Prop) (e : I → I → Prop) (s t : I) : Prop :=
  H s ∧ e s t ∧ StrictCone e s t

theorem positive_group_from_actual_duty
    {H : I → Prop} {e : I → I → Prop} (duty : Duty e H)
    {c t : I} (ht : H t) (actualGroupSource : Path e c t)
    (independent : ¬ ∃ s, e s c ∧ H s) :
    A H e c ∧ Path e c t :=
  ⟨⟨path_duty duty actualGroupSource ht,independent⟩,actualGroupSource⟩

theorem root_from_accessible_actual_source_descent
    {H : I → Prop} {e : I → I → Prop}
    (duty : Duty e H) (receipts : ∀ t, H t → Nonempty (Receipt H e t))
    (t : I) (acc : Acc (ActualDescent H e) t) :
    H t → ∃ r, A H e r ∧ Path e r t := by
  induction acc with
  | intro t prev ih =>
    intro ht
    obtain ⟨g⟩ := receipts t ht
    cases g with
    | direct h => exact ⟨t,⟨ht,h⟩,Path.self t⟩
    | criterion c hs hi =>
      have hh := positive_criterion_from_actual_duty duty ht hs hi
      exact ⟨c,hh.1,hh.2⟩
    | source s hs hret =>
      have hpos := duty s t hs ht
      obtain ⟨r,hr,hp⟩ := ih s ⟨hpos,hs,source_cone_shrinks hs hret⟩ hpos
      exact ⟨r,hr,Path.step hp hs⟩

theorem whole_from_accessible_actual_source_descent
    {H Used : I → Prop} {e : I → I → Prop}
    (duty : Duty e H) (receipts : ∀ t, H t → Nonempty (Receipt H e t))
    (actual : ∀ t, Used t → H t)
    (access : ∀ t, Used t → Acc (ActualDescent H e) t) :
    ∀ t, Used t → ∃ r, A H e r ∧ Path e r t := by
  intro t ht
  exact root_from_accessible_actual_source_descent duty receipts t (access t ht) (actual t ht)

#print axioms path_extend
#print axioms path_concat
#print axioms path_duty
#print axioms all_materials_necessary
#print axioms all_exact_ancestors_positive
#print axioms source_cone_inclusion
#print axioms path_cone_inclusion
#print axioms source_cone_shrinks
#print axioms equal_cone_if_return
#print axioms no_strict_cone_if_return
#print axioms strict_cone_trans
#print axioms strict_cone_irrefl
#print axioms positive_criterion_from_actual_duty
#print axioms minimum_positive
#print axioms root_from_minimum_or_criterion
#print axioms root_from_accessible_duty_cone
#print axioms whole_from_accessible_duty_cones
#print axioms source_claim_of_same_direction
#print axioms native_path_order
#print axioms native_every_cone_has_smaller
#print axioms native_no_structural_minimum
#print axioms positive_group_from_actual_duty
#print axioms root_from_accessible_actual_source_descent
#print axioms whole_from_accessible_actual_source_descent
end D2M8NecessaryDuty
