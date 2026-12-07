import BookProofs

namespace WaslFasl.W33FullPremiseRepair

/-- The flow-core needed by W33 is only an actuality occurrence.
No thesis about exclusion of a distinct external cause is included. -/
structure FlowOccurrence (Existence : Type) where
  actuality : Existence

/-- A resource-level appearance essence is a limit/pattern of one particular
flow occurrence.  Universal type identity is kept in a separate field. -/
structure ResourceEssence (Existence Pattern Limit TypeKey : Type) where
  flow : FlowOccurrence Existence
  pattern : Pattern
  limit : Limit
  typeKey : TypeKey

def SameFlow {E P L K : Type}
    (a b : ResourceEssence E P L K) : Prop :=
  a.flow = b.flow

def SameUniversalType {E P L K : Type}
    (a b : ResourceEssence E P L K) : Prop :=
  a.typeKey = b.typeKey

theorem distinct_flows_give_distinct_resource_essences
    {E P L K : Type}
    {a b : ResourceEssence E P L K}
    (differentFlow : a.flow ≠ b.flow) :
    a ≠ b := by
  intro same
  exact differentFlow (congrArg ResourceEssence.flow same)

theorem distinct_actualities_give_distinct_resource_essences
    {E P L K : Type}
    {a b : ResourceEssence E P L K}
    (differentActuality : a.flow.actuality ≠ b.flow.actuality) :
    a ≠ b := by
  intro same
  exact differentActuality
    (congrArg (fun x => x.flow.actuality) same)

/-- Numerical/resource difference does not destroy universal type unity. -/
theorem one_universal_type_can_have_distinct_resource_essences :
    ∃ a b : ResourceEssence Bool Unit Unit Unit,
      a ≠ b ∧ SameUniversalType a b := by
  let a : ResourceEssence Bool Unit Unit Unit :=
    ⟨⟨false⟩, (), (), ()⟩
  let b : ResourceEssence Bool Unit Unit Unit :=
    ⟨⟨true⟩, (), (), ()⟩
  refine ⟨a, b, ?_, rfl⟩
  intro same
  have : false = true :=
    congrArg (fun x => x.flow.actuality) same
  exact Bool.noConfusion this

/-- The numerical correction already required by W33: endless succession can
repeat finitely many type keys. -/
def alternatingType : Nat → Bool
  | 0 => false
  | n + 1 => ! alternatingType n

theorem next_has_different_type (n : Nat) :
    alternatingType (n + 1) ≠ alternatingType n := by
  change (! alternatingType n) ≠ alternatingType n
  cases alternatingType n <;> intro h <;> exact nomatch h

theorem succession_is_endless :
    ∀ n : Nat, ∃ later : Nat, n < later := by
  intro n
  exact ⟨n + 1, Nat.lt_succ_self n⟩

theorem endless_succession_does_not_force_infinitely_many_types :
    ∀ n, alternatingType n = false ∨ alternatingType n = true := by
  intro n
  cases h : alternatingType n with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

/-- If the stronger premise really says that every later stage introduces a
type novel relative to the whole prior prefix then type-nontermination follows
conditionally.  This keeps the type claim tied to the type premise. -/
def NovelAfterEveryPrefix (typeAt : Nat → Nat) : Prop :=
  ∀ n, ∃ later, n < later ∧
    ∀ previous, previous ≤ n → typeAt later ≠ typeAt previous

theorem novel_after_every_prefix_gives_new_type_after_each_prefix
    {typeAt : Nat → Nat}
    (novel : NovelAfterEveryPrefix typeAt) :
    ∀ n, ∃ later, n < later ∧
      typeAt later ≠ typeAt n := by
  intro n
  obtain ⟨later, hlt, fresh⟩ := novel n
  exact ⟨later, hlt, fresh n (Nat.le_refl n)⟩

/-- W33 title in the resource-level sense explicitly fixed by the manuscript:
difference of the flow occurrence yields difference of its resource essence
while type-level unity remains a distinct question. -/
theorem w33_full_title
    {E P L K : Type}
    (a b : ResourceEssence E P L K)
    (differentFlow : a.flow ≠ b.flow) :
    a ≠ b :=
  distinct_flows_give_distinct_resource_essences differentFlow

#print axioms distinct_flows_give_distinct_resource_essences
#print axioms distinct_actualities_give_distinct_resource_essences
#print axioms one_universal_type_can_have_distinct_resource_essences
#print axioms next_has_different_type
#print axioms succession_is_endless
#print axioms endless_succession_does_not_force_infinitely_many_types
#print axioms novel_after_every_prefix_gives_new_type_after_each_prefix
#print axioms w33_full_title

end WaslFasl.W33FullPremiseRepair
