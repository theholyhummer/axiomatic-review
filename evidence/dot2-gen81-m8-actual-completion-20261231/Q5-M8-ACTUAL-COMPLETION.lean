import Init
namespace ActualCompletion
universe u
structure Net (J : Type u) where
  H : J → Prop
  N : J → J → Prop
  Lawful : J → J → Prop
  Performed : J → J → Prop
  SourceReceipt : ∀ s t, N s t → H s ∧ H t ∧ Lawful s t ∧ Performed s t

variable {J : Type u} (G : Net J)

def Origin (a : J) : Prop := G.H a ∧ ∀ s, ¬ G.N s a

inductive Path : J → J → Prop
| edge {s t} : G.N s t → Path s t
| join {s t u} : Path s t → Path t u → Path s u

def B (t : J) : Prop :=
  ∃ a, Origin G a ∧ (a=t ∨ Path G a t)

-- The native source criterion includes ACTUAL positive right as input
-- and actual lawful performance. A merely available reason is a different
-- premise; a causal supporting belief can still lack its own H.
structure KleinData (J : Type u) where
  objective : J → J → Prop
  subjective : J → J → Prop
  causalSustain : J → J → Prop

def Available (K : KleinData J) (s t : J) : Prop :=
  K.objective s t ∧ K.subjective s t

def ProvisionalBy (K : KleinData J) (s t : J) : Prop :=
  Available K s t ∧ K.causalSustain s t

theorem native_edge_requires_actual_positive_rights {s t : J}
    (n : G.N s t) : G.H s ∧ G.H t :=
  ⟨(G.SourceReceipt s t n).1,(G.SourceReceipt s t n).2.1⟩

theorem available_causal_receipt_without_prior_H_not_N
    (K : KleinData J) {s t : J}
    (p : ProvisionalBy K s t) (noH : ¬ G.H s) :
    ProvisionalBy K s t ∧ ¬ G.N s t :=
  ⟨p,fun n => noH (native_edge_requires_actual_positive_rights G n).1⟩

-- A nontransferred ACTUAL right excludes operative N into its own
-- grant; it does not assert absence of every potentially available reason.
theorem available_reason_does_not_cancel_original_A
    (K : KleinData J) {a s : J}
    (origin : Origin G a) (available : Available K s a) :
    Origin G a ∧ Available K s a ∧ ¬ G.N s a :=
  ⟨origin,available,origin.2 s⟩

-- Complete LOCAL act is a genuine original transfer with all actual
-- receipts required here; it imports an actual source right, not a
-- hypothetical/source-availability flag. No root claimed by its type.
structure CompleteLocal (s t : J) : Prop where
  actualSource : G.H s
  actualTarget : G.H t
  actualEdge : G.N s t
  lawVerified : G.Lawful s t
  actualPerformance : G.Performed s t

theorem original_N_supplies_completed_local_receipt {s t : J}
    (n : G.N s t) : CompleteLocal G s t :=
  ⟨(G.SourceReceipt s t n).1,(G.SourceReceipt s t n).2.1,n,
    (G.SourceReceipt s t n).2.2.1,(G.SourceReceipt s t n).2.2.2⟩

-- An audit prefix of ANY specified finite depth records original
-- completed transfers AND the actual frontier H. It does not certify
-- that the frontier right is directly grounded; it may import it.
inductive OpenAudit : Nat → J → Type u
| atBoundary {t : J} : G.H t → OpenAudit 0 t
| inspect {d : Nat} {s t : J} :
    CompleteLocal G s t → OpenAudit d s → OpenAudit (d+1) t

theorem open_audit_target_actual {d : Nat} {t : J} (a : OpenAudit G d t) :
    G.H t := by
  cases a with
  | atBoundary h => exact h
  | inspect c _ => exact c.actualTarget

theorem open_audit_has_actual_frontier {d : Nat} {t : J} (a : OpenAudit G d t) :
    ∃ s, G.H s ∧ (s=t ∨ Path G s t) := by
  induction a with
  | atBoundary h => exact ⟨_,h,Or.inl rfl⟩
  | inspect c _ ih =>
    rcases ih with ⟨s,h,e | p⟩
    · subst s
      exact ⟨_,h,Or.inr (Path.edge c.actualEdge)⟩
    · exact ⟨_,h,Or.inr (Path.join p (Path.edge c.actualEdge))⟩

def StrongActualSerial : Prop :=
  ∀ t, G.H t → ∃ s, G.N s t

-- This is the strengthened actual-infinitist hypothesis, not a claim
-- about the truth of that hypothesis. No merely available input, nor
-- global classical choice: each finite audit is built from actual N.
theorem every_finite_actual_audit_under_strong_serial
    (serial : StrongActualSerial G) (d : Nat) (t : J) (h : G.H t) :
    Nonempty (OpenAudit G d t) := by
  induction d generalizing t with
  | zero => exact ⟨OpenAudit.atBoundary h⟩
  | succ d ih =>
    rcases serial t h with ⟨s,n⟩
    have c := original_N_supplies_completed_local_receipt G n
    rcases ih s c.actualSource with ⟨pre⟩
    exact ⟨OpenAudit.inspect c pre⟩

-- Finite original-source witness of completion of ONE actual root path,
-- not the whole network. The difference from OpenAudit is the verified
-- prior-free actual origin at its frontier.
inductive ClosedRoute : J → Type u
| atOrigin {a : J} : Origin G a → ClosedRoute a
| extend {s t : J} :
    CompleteLocal G s t → ClosedRoute s → ClosedRoute t

theorem closed_route_gives_original_B {t : J} (c : ClosedRoute G t) :
    B G t := by
  induction c with
  | atOrigin h => exact ⟨_,h,Or.inl rfl⟩
  | extend n _ ih =>
    rcases ih with ⟨a,h,e | p⟩
    · subst a
      exact ⟨_,h,Or.inr (Path.edge n.actualEdge)⟩
    · exact ⟨_,h,Or.inr (Path.join p (Path.edge n.actualEdge))⟩

theorem closed_route_extends_original_path {s t : J} (path : Path G s t)
    (c : Nonempty (ClosedRoute G s)) :
    Nonempty (ClosedRoute G t) := by
  induction path with
  | edge n =>
    rcases c with ⟨c⟩
    exact ⟨ClosedRoute.extend (original_N_supplies_completed_local_receipt G n) c⟩
  | join p q ihp ihq =>
    exact ihq (ihp c)

theorem original_B_gives_finite_closed_route {t : J} (h : B G t) :
    Nonempty (ClosedRoute G t) := by
  rcases h with ⟨a,ori,e | p⟩
  · subst a
    exact ⟨ClosedRoute.atOrigin ori⟩
  · exact closed_route_extends_original_path G p ⟨ClosedRoute.atOrigin ori⟩

theorem finite_closed_route_exactly_B (t : J) :
    Nonempty (ClosedRoute G t) ↔ B G t :=
  ⟨fun ⟨c⟩ => closed_route_gives_original_B G c,
    original_B_gives_finite_closed_route G⟩

theorem strong_serial_excludes_any_origin
    (serial : StrongActualSerial G) (a : J) : ¬ Origin G a := by
  intro o
  rcases serial a o.1 with ⟨s,n⟩
  exact o.2 s n

theorem strong_serial_excludes_finite_closed_route
    (serial : StrongActualSerial G) (t : J) :
    ¬ Nonempty (ClosedRoute G t) := by
  intro h
  rcases (finite_closed_route_exactly_B G t).1 h with ⟨a,ori,_⟩
  exact strong_serial_excludes_any_origin G serial a ori

-- Exact gap: every finite depth can have genuine completed normative
-- acts, while no closed original root-path certificate exists, IF the
-- stronger actual serial hypothesis is accepted. This is not a newly
-- asserted normative model or a proof that that hypothesis is true.
theorem strong_serial_all_finite_local_audits_but_no_closed_route
    (serial : StrongActualSerial G) (t : J) (h : G.H t) :
    (∀ d, Nonempty (OpenAudit G d t)) ∧
      ¬ Nonempty (ClosedRoute G t) :=
  ⟨fun d=>every_finite_actual_audit_under_strong_serial G serial d t h,
    strong_serial_excludes_finite_closed_route G serial t⟩

-- Positive, actually useful completion receipt: local source coverage
-- with finite decreasing rank. No finiteness of the original network
-- or of all source branches. It need not display every opaque inner
-- component: it supplies ONE original working prior at each relevant
-- nonorigin actual point, plus the positive independent-root receipt.
structure ClosedLocalAudit where
  Covered : J → Prop
  rank : J → Nat
  actual : ∀ t, Covered t → G.H t
  complete : ∀ t, Covered t →
    Origin G t ∨ ∃ s, Covered s ∧ G.N s t ∧ rank s < rank t

theorem closed_local_audit_produces_finite_route
    (C : ClosedLocalAudit G) {t : J} (covered : C.Covered t) :
    Nonempty (ClosedRoute G t) := by
  have aux : ∀ k, ∀ x, C.rank x = k → C.Covered x →
      Nonempty (ClosedRoute G x) := fun k =>
    Nat.strongRecOn k (fun n ih x e hx => by
      rcases C.complete x hx with o | ⟨s,hs,ns,lt⟩
      · exact ⟨ClosedRoute.atOrigin o⟩
      · have small : C.rank s < n := e ▸ lt
        rcases ih (C.rank s) small s rfl hs with ⟨prior⟩
        exact ⟨ClosedRoute.extend (original_N_supplies_completed_local_receipt G ns) prior⟩)
  exact aux (C.rank t) t rfl covered

theorem closed_local_audit_produces_original_B
    (C : ClosedLocalAudit G) {t : J} (covered : C.Covered t) : B G t :=
  (finite_closed_route_exactly_B G t).1
    (closed_local_audit_produces_finite_route G C covered)

theorem strong_actual_serial_blocks_closed_local_audit
    (serial : StrongActualSerial G) (C : ClosedLocalAudit G) (t : J) :
    ¬ C.Covered t :=
  fun h => strong_serial_excludes_finite_closed_route G serial t
    (closed_local_audit_produces_finite_route G C h)

-- A concrete finite receipt ordered by the rank of its verified ACTUAL
-- source slots. It may represent a tiny selected route of an infinite
-- network; it is not sufficient merely to have finitely many written lines.
structure IndexedCompletion where
  size : Nat
  slot : Fin size → J
  hasRight : ∀ i, G.H (slot i)
  discharged : ∀ i, Origin G (slot i) ∨
    ∃ j : Fin size, j.val < i.val ∧ G.N (slot j) (slot i)

theorem indexed_completion_yields_original_B (C : IndexedCompletion G)
    (i : Fin C.size) : B G (C.slot i) := by
  have aux : ∀ k, ∀ j : Fin C.size, j.val=k →
      Nonempty (ClosedRoute G (C.slot j)) := fun k =>
    Nat.strongRecOn k (fun n ih j eq => by
      rcases C.discharged j with o | ⟨s,lt,edge⟩
      · exact ⟨ClosedRoute.atOrigin o⟩
      · have small : s.val < n := eq ▸ lt
        rcases ih s.val small s rfl with ⟨p⟩
        exact ⟨ClosedRoute.extend (original_N_supplies_completed_local_receipt G edge) p⟩)
  exact (finite_closed_route_exactly_B G (C.slot i)).1 (aux i.val i rfl)

-- One genuine prior-free working condition is sufficient IF its positive
-- right, not just its availability/factual law, is actually used in t.
theorem prior_free_working_condition_gives_B {c t : J}
    (conditionRight : G.H c) (priorFree : ∀ s, ¬ G.N s c)
    (actuallyWorkedQuaRight : G.N c t) : B G t :=
  ⟨c,⟨conditionRight,priorFree⟩,Or.inr (Path.edge actuallyWorkedQuaRight)⟩

#print axioms native_edge_requires_actual_positive_rights
#print axioms available_causal_receipt_without_prior_H_not_N
#print axioms available_reason_does_not_cancel_original_A
#print axioms original_N_supplies_completed_local_receipt
#print axioms open_audit_target_actual
#print axioms open_audit_has_actual_frontier
#print axioms every_finite_actual_audit_under_strong_serial
#print axioms closed_route_gives_original_B
#print axioms closed_route_extends_original_path
#print axioms original_B_gives_finite_closed_route
#print axioms finite_closed_route_exactly_B
#print axioms strong_serial_excludes_any_origin
#print axioms strong_serial_excludes_finite_closed_route
#print axioms strong_serial_all_finite_local_audits_but_no_closed_route
#print axioms closed_local_audit_produces_finite_route
#print axioms closed_local_audit_produces_original_B
#print axioms strong_actual_serial_blocks_closed_local_audit
#print axioms indexed_completion_yields_original_B
#print axioms prior_free_working_condition_gives_B
end ActualCompletion
