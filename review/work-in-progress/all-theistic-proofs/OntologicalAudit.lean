-- These checks express the inferential kernels of the worked drafts only.
def AllK (K P : Bool → Prop) : Prop := ∀ x, K x → P x
theorem empty_title_countermodel :
  AllK (fun _ => False) (fun _ => False) ∧ ¬ (∃ x : Bool, (fun _ => False) x) := by
  constructor
  · intro _ h; exact h
  · intro h; obtain ⟨x, hx⟩ := h; exact hx
theorem conditional_predication_contradiction
  (α : Type) (K E : α → Prop) (a : α)
  (all : ∀ x, K x → E x) (ka : K a) (nea : ¬ E a) : False := nea (all a ka)
-- Frame with universal accessibility; Box/Diamond depend on accessible
-- truth, not on merely being able to understand a string.
def Box (P : Bool → Prop) (_w : Bool) : Prop := ∀ v, P v
def Diamond (P : Bool → Prop) (_w : Bool) : Prop := ∃ v, P v
theorem universal_frame_possible_necessary
  (P : Bool → Prop) (w : Bool) :
  Diamond (Box P) w ↔ Box P w := by
  constructor
  · intro h; obtain ⟨_, hp⟩ := h; exact hp
  · intro h; exact ⟨w, h⟩
theorem dual_modal_possibilities_conflict
  (P : Bool → Prop) (w : Bool)
  (a : Diamond (Box P) w) (b : Diamond (Box fun v => ¬ P v) w) : False := by
  have hp := (universal_frame_possible_necessary P w).mp a
  have hnp := (universal_frame_possible_necessary (fun v => ¬ P v) w).mp b
  exact hnp w (hp w)
theorem no_modal_existential_import :
  (∀ w : Bool, Box (fun _ => True) w) ∧
  ¬ Diamond (Box (fun _ => False)) true := by
  refine ⟨fun _ _ => True.intro, ?_⟩
  intro h; obtain ⟨v, hv⟩ := h; exact hv true
#print axioms empty_title_countermodel
#print axioms conditional_predication_contradiction
#print axioms universal_frame_possible_necessary
#print axioms dual_modal_possibilities_conflict
#print axioms no_modal_existential_import
