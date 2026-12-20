import BookProofs

set_option warningAsError true

universe u

namespace WaslFasl.PreliminariesFourTransition.General.LamAudit
open WaslFasl.PreliminariesFourTransition.General
variable {V : Type u} {D : V → Prop}
abbrev F (V : Type u) := V → Prop

theorem licensed_trace_to_l
    {G : F V → Prop} {R : (F V → Prop) → F V → Prop} {p : F V}
    (ruleWitness : ∀ S q, R S q → EntailsAll D S q)
    (actual : Derivation G R p) : EntailsAll D G p := by
  intro v dv gv
  induction actual with
  | initial member => exact gv _ member
  | transition rule _ ih => exact ruleWitness _ _ rule v dv ih

def Sequent (V : Type u) := ((F V → Prop) × F V)
def Valid (D : V → Prop) (j : Sequent V) : Prop := EntailsAll D j.1 j.2
def given (j : Sequent V) : Prop := j.1 j.2

inductive ScopedRule (D : V → Prop) :
    (Sequent V → Prop) → Sequent V → Prop where
  | transfer (G : F V → Prop) (S : F V → Prop) (q : F V)
      (licensed : EntailsAll D S q) :
      ScopedRule D (fun j => ∃ r, S r ∧ j = (G,r)) (G,q)
  | introduce (G : F V → Prop) (p q : F V) :
      ScopedRule D (fun j => j = ((fun r => r = p ∨ G r), q))
        (G,(fun v => p v → q v))

theorem scoped_rule_sound {S : Sequent V → Prop} {j : Sequent V}
    (r : ScopedRule D S j) (h : ∀ i, S i → Valid D i) :
    Valid D j := by
  cases r with
  | transfer G S q licensed =>
    exact compose_all (fun a member => h (G,a) ⟨a,member,rfl⟩) licensed
  | introduce G p q =>
    exact discharge_all (h _ rfl)

theorem scoped_trace_to_l {j : Sequent V}
    (actual : Derivation given (ScopedRule D) j) : Valid D j :=
  sound ⟨fun _ member _ _ gv => gv _ member, fun _ _ => scoped_rule_sound⟩ actual

theorem nullary_is_not_a_free_leaf {G : F V → Prop} {q : F V}
    (lic : EntailsAll D (fun _ => False) q) :
    Valid D (G,q) :=
  scoped_rule_sound (.transfer G (fun _ => False) q lic)
    (fun _ ⟨_,no,_⟩ => False.elim no)

theorem unlicensed_transition_does_not_prove_l :
    ¬ EntailsAll (fun _ : Unit => True) (fun _ => False) (fun _ => False) :=
  fun e => e () True.intro (fun _ h => False.elim h)

#print axioms licensed_trace_to_l
#print axioms scoped_rule_sound
#print axioms scoped_trace_to_l
#print axioms nullary_is_not_a_free_leaf
#print axioms unlicensed_transition_does_not_prove_l
end WaslFasl.PreliminariesFourTransition.General.LamAudit

namespace WaslFasl.PreliminariesFourTransition.General.LamAudit
inductive TraceWitness {J : Type u} (G : J → Prop)
    (R : (J → Prop) → J → Prop) : J → Type u where
  | initial {j} : G j → TraceWitness G R j
  | transfer {j S} : R S j → ((a : J) → S a → TraceWitness G R a) → TraceWitness G R j

def initialTag {J : Type u} {G : J → Prop} {R : (J → Prop) → J → Prop}
    {j : J} : TraceWitness G R j → Bool
  | .initial _ => true
  | .transfer _ _ => false

theorem constructive_binder_split {J : Type u} {G : J → Prop}
    {R : (J → Prop) → J → Prop} {j : J} (d : TraceWitness G R j) :
    initialTag d = true ∨ ¬ initialTag d = true := by
  cases d with
  | initial _ => exact Or.inl rfl
  | transfer _ _ => exact Or.inr (fun h => Bool.noConfusion h)

theorem no_outside_tag_case {J : Type u} {G : J → Prop}
    {R : (J → Prop) → J → Prop} {j : J} (d : TraceWitness G R j)
    (s : ¬ initialTag d = true) (n : ¬ (¬ initialTag d = true)) : False :=
  Or.elim (constructive_binder_split d) s n

theorem erase_tag {J : Type u} {G : J → Prop}
    {R : (J → Prop) → J → Prop} {j : J} (d : TraceWitness G R j) : Derivation G R j := by
  induction d with
  | initial q => exact .initial q
  | transfer r _ ih => exact .transition r ih
#print axioms constructive_binder_split
#print axioms no_outside_tag_case
#print axioms erase_tag
end WaslFasl.PreliminariesFourTransition.General.LamAudit

namespace WaslFasl.PreliminariesFourTransition.General.LamAudit
theorem tagged_licensed_proof_gives_l {V : Type u} (D : V → Prop)
    (G : F V → Prop) (R : (F V → Prop) → F V → Prop) (p : F V)
    (localWitness : ∀ S q, R S q → EntailsAll D S q)
    (d : TraceWitness G R p) : EntailsAll D G p :=
  licensed_trace_to_l localWitness (erase_tag d)

theorem tagged_scoped_proof_gives_l {V : Type u} {D : V → Prop} {j : Sequent V}
    (d : TraceWitness given (ScopedRule D) j) : Valid D j :=
  scoped_trace_to_l (erase_tag d)

#print axioms tagged_licensed_proof_gives_l
#print axioms tagged_scoped_proof_gives_l
end WaslFasl.PreliminariesFourTransition.General.LamAudit
