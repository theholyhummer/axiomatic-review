/-
A source-indexed actual-grant receipt lemma, not a model of H and not
a proof that original source networks are well-founded.
G denotes actual granting attribution at the exact original occurrence.
U preserves the operative operand designation of that original application;
U is NOT itself an actually valid N edge under arbitrary withdrawn profiles.
The native exact-source law (N*/2,5,6) supplies required.
-/
universe u v w
variable {Profile : Type u} {Slot : Type v} {View : Type w}

def Sound (admitted : Profile → Prop) (observe : Profile → View)
    (check : View → Slot → Prop) (G : Profile → Slot → Prop) : Prop :=
  ∀ p t, admitted p → check (observe p) t → G p t

def Required (U : Slot → Slot → Prop) (G : Profile → Slot → Prop) : Prop :=
  ∀ p s t, U s t → G p t → G p s

-- N*/2 supplies actual source entitlement, N*/6 supplies exact attribution
-- withdrawal, not a claim that another grant of the content ceases to exist.
theorem original_operand_actual
    {U : Slot → Slot → Prop} {G : Profile → Slot → Prop}
    (required : Required U G) {p : Profile} {s t : Slot}
    (use : U s t) (gt : G p t) : G p s :=
  required p s t use gt

theorem source_attribution_ablation
    {U : Slot → Slot → Prop} {G : Profile → Slot → Prop}
    (required : Required U G) {p : Profile} {s t : Slot}
    (use : U s t) (noSource : ¬ G p s) : ¬ G p t :=
  fun gt => noSource (required p s t use gt)

-- Any sound verifier of this EXACT target receipt checks more than the naked
-- content. In particular it entails the actuality of its original operand.
theorem verified_target_certifies_exact_source
    {U : Slot → Slot → Prop} {G : Profile → Slot → Prop}
    {admitted : Profile → Prop} {observe : Profile → View}
    {check : View → Slot → Prop}
    (required : Required U G) (sound : Sound admitted observe check G)
    {p : Profile} {s t : Slot} (ap : admitted p)
    (use : U s t) (ct : check (observe p) t) : G p s :=
  required p s t use (sound p t ap ct)

-- Strongest new local constraint: an accepted receipt is source-sensitive.
-- If an independently admissible profile has the exact same verifier view,
-- the verified source is actual there too; no global omission assumed.
theorem exact_receipt_transports_source_actuality
    {U : Slot → Slot → Prop} {G : Profile → Slot → Prop}
    {admitted : Profile → Prop} {observe : Profile → View}
    {check : View → Slot → Prop}
    (required : Required U G) (sound : Sound admitted observe check G)
    {p q : Profile} {s t : Slot} (aq : admitted q)
    (use : U s t) (sameView : observe p = observe q)
    (ct : check (observe p) t) : G q s := by
  have cq : check (observe q) t := sameView ▸ ct
  exact required q s t use (sound q t aq cq)

-- Thus an independently admitted exact source-attribution withdrawal with
-- unchanged rank/record/score view defeats any claim that this view suffices.
theorem unchanged_view_cannot_certify_withdrawn_source
    {U : Slot → Slot → Prop} {G : Profile → Slot → Prop}
    {admitted : Profile → Prop} {observe : Profile → View}
    {check : View → Slot → Prop}
    (required : Required U G) (sound : Sound admitted observe check G)
    {p q : Profile} {s t : Slot} (aq : admitted q)
    (use : U s t) (sameView : observe p = observe q)
    (noSource : ¬ G q s) : ¬ check (observe p) t :=
  fun ct => noSource
    (exact_receipt_transports_source_actuality required sound aq use sameView ct)

-- A positive right of an independently established content/alternative slot
-- cannot cure actual absence of the original operand. No inequality of
-- contents, no probability hypothesis, no model or arbitrary H flags.
theorem other_warrant_does_not_restore_original_attribution
    {U : Slot → Slot → Prop} {G Alt : Profile → Slot → Prop}
    (required : Required U G) {p : Profile} {s t : Slot}
    (use : U s t) (noSource : ¬ G p s) (other : Alt p t) :
    Alt p t ∧ ¬ G p t :=
  ⟨other, source_attribution_ablation required use noSource⟩

inductive Path (U : Slot → Slot → Prop) : Slot → Slot → Prop
  | refl (x : Slot) : Path U x x
  | step {a b c : Slot} : Path U a b → U b c → Path U a c

-- Meta-validation of an actual descendant yields grant actuality of EVERY
-- original ancestor along any actual finite source path. This is not an
-- additional grant operation; the derivation goes back in the source graph.
theorem ancestor_actual_via_target_receipt
    {U : Slot → Slot → Prop} {G : Profile → Slot → Prop}
    (required : Required U G) {p : Profile} {s t : Slot}
    (path : Path U s t) : G p t → G p s := by
  induction path with
  | refl => exact fun gt => gt
  | @step b c path edge ih =>
    exact fun gc => ih (required p b c edge gc)

theorem certificate_confirms_actual_ancestors
    {U : Slot → Slot → Prop} {G : Profile → Slot → Prop}
    {admitted : Profile → Prop} {observe : Profile → View}
    {check : View → Slot → Prop}
    (required : Required U G) (sound : Sound admitted observe check G)
    {p : Profile} {s t : Slot} (ap : admitted p)
    (path : Path U s t) (ct : check (observe p) t) : G p s :=
  ancestor_actual_via_target_receipt required path (sound p t ap ct)

-- A root-directed finite path of real original N edges has strict priority.
-- Making a descendant's right an actual operative source for that original
-- ancestor would return to the same occurrence; an outer verification is
-- allowed to infer actuality but is therefore not this reverse grant.
inductive NonemptyPath (N : Slot → Slot → Prop) : Slot → Slot → Prop
  | edge {s t : Slot} : N s t → NonemptyPath N s t
  | step {a b c : Slot} : NonemptyPath N a b → N b c → NonemptyPath N a c

theorem strict_path
    {N Prior : Slot → Slot → Prop}
    (retains : ∀ s t, N s t → Prior s t)
    (trans : ∀ a b c, Prior a b → Prior b c → Prior a c)
    {s t : Slot} (path : NonemptyPath N s t) : Prior s t := by
  induction path with
  | @edge t e => exact retains _ t e
  | @step b c _ e ih => exact trans _ b c ih (retains b c e)

theorem reverse_meta_confirmation_cannot_be_original_grant
    {N Prior : Slot → Slot → Prop}
    (retains : ∀ s t, N s t → Prior s t)
    (trans : ∀ a b c, Prior a b → Prior b c → Prior a c)
    (irrefl : ∀ s, ¬ Prior s s)
    {s t : Slot} (path : NonemptyPath N s t) : ¬ N t s := by
  intro back
  exact irrefl s (trans s t s (strict_path retains trans path) (retains t s back))

#print axioms original_operand_actual
#print axioms source_attribution_ablation
#print axioms verified_target_certifies_exact_source
#print axioms exact_receipt_transports_source_actuality
#print axioms unchanged_view_cannot_certify_withdrawn_source
#print axioms other_warrant_does_not_restore_original_attribution
#print axioms ancestor_actual_via_target_receipt
#print axioms certificate_confirms_actual_ancestors
#print axioms strict_path
#print axioms reverse_meta_confirmation_cannot_be_original_grant
