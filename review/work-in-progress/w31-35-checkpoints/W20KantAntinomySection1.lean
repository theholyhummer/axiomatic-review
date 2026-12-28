/- W20 Kant antinomy Section I, diagnostic exact scopes.
  No ontic existence inferred from a bare concept.
  The existential witness to an actually performed self-directed judgement
  is the concrete premise of the universal-collapse refutation. -/
namespace W20Kant
theorem noDoubleUplift (p : Prop) : ¬ (¬ p ∧ ¬ ¬ p) :=
  fun h => h.2 h.1

theorem bivalentExhaustion (v : Bool) : v = true ∨ v = false := by
  cases v with
  | false => exact Or.inr rfl
  | true => exact Or.inl rfl

theorem presentationNotExternalIdentity {α : Type}
    (present ext : α → Prop)
    (w : α) (hp : present w) (hn : ¬ ext w) :
    ¬ (∀ x, present x ↔ ext x) := by
  intro h
  exact hn ((h w).mp hp)

theorem soundPredicationNotWithoutGround {α : Type}
    (sound ground : α → Prop)
    (source : ∀ x, sound x → ground x)
    (x : α) : ¬ (sound x ∧ ¬ ground x) :=
  fun h => h.2 (source x h.1)

theorem collapseRefutedByActualJudgement {α : Type}
    (actual judged : α → Prop)
    (self : α) (hActual : actual self) (hJudged : judged self) :
    ¬ (∀ x, actual x → judged x → ¬ actual x) := by
  intro collapse
  exact collapse self hActual hJudged hActual

theorem truthfulExternalPredicationRefutesCollapse {α : Type}
    (ext sound judged : α → Prop)
    (source : ∀ x, sound x → ext x)
    (w : α) (hs : sound w) (hj : judged w) :
    ¬ (∀ x, ext x → judged x → ¬ ext x) := by
  intro collapse
  have he : ext w := source w hs
  exact collapse w he hj he

/-- A mentally presented object need not be externally actual; that fact alone
does not establish that an external witness exists. -/
theorem presentationWithoutExternalWitness :
    ∃ (present ext : Unit → Prop),
      (∃ x, present x ∧ ¬ ext x) ∧ ¬ (∃ x, ext x) := by
  refine ⟨(fun _ => True), (fun _ => False), ?_, ?_⟩
  · exact ⟨(), True.intro, fun f => f⟩
  · intro h
    exact h.elim (fun _ hf => hf)
end W20Kant
#print axioms W20Kant.noDoubleUplift
#print axioms W20Kant.bivalentExhaustion
#print axioms W20Kant.presentationNotExternalIdentity
#print axioms W20Kant.soundPredicationNotWithoutGround
#print axioms W20Kant.collapseRefutedByActualJudgement
#print axioms W20Kant.truthfulExternalPredicationRefutesCollapse
#print axioms W20Kant.presentationWithoutExternalWitness
