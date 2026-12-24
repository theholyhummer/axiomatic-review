namespace Wasl21ScopeAudit

-- 38: membership of the condition and of the relation in the minimal concept.
theorem fourCases (c r : Prop) (dc : c ∨ ¬c) (dr : r ∨ ¬r) :
    (c ∧ r) ∨ (c ∧ ¬r) ∨ (¬c ∧ r) ∨ (¬c ∧ ¬r) := by
  cases dc with
  | inl hc => exact dr.elim (fun hr => .inl ⟨hc, hr⟩) (fun hr => .inr (.inl ⟨hc, hr⟩))
  | inr hc => exact .inr (.inr (dr.elim (fun hr => .inl ⟨hc, hr⟩) (fun hr => .inr ⟨hc, hr⟩)))

-- 40: distinct relata of "external". The objects are the two constituents.
theorem distinctBounds :
    ∃ subject concept : Bool → Prop,
      (¬subject true ∧ ¬subject false) ∧ (concept true ∧ concept false) :=
  ⟨fun _ => False, fun _ => True, ⟨id, id⟩, trivial, trivial⟩

-- The additional premise needed for the last reductio, not its derivation.
theorem excludeImmediate (immediate sufficient : Prop)
    (criterion : immediate → sufficient) (needsExtra : ¬sufficient) :
    ¬immediate := fun h => needsExtra (criterion h)

end Wasl21ScopeAudit
