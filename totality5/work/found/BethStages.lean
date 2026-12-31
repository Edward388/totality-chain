/-
  T106 (b), slice N3c(v). found/BethStages — the beth stages up to ω₁ in the
  classical point.  B α = P(ℕ) ⊕ Σ (β < α), (B β → Prop) (each stage contains
  P(ℕ) and the power sets of all earlier stages), by transfinite recursion along
  ω₁ (found/Omega1); μ = Σ α, B α.
  * ω₁ has no largest element;
  * power sets of earlier stages embed in later ones, stages embed in μ;
  * stage-form strong limit: for every α, B α → Prop is strictly smaller than μ;
  * cofinality: countably many elements of ω₁ are bounded;
  * general strong limit: every ν smaller than μ injects into some stage
    (via Hessenberg, found/Hessenberg), whose power set is smaller than μ.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.CountUnion
import found.Hessenberg

namespace Found

namespace BethS

open CP WO Card NFP W1 CU

variable (K : Classical')

/-- the order of ω₁, inherited from P(ℕ) -/
def Lt (x y : W1 K) : Prop := Lt' K x.val y.val

theorem acc_back (x : PN) (h : Acc (Lt' K) x) : ∀ y : W1 K, y.val = x → Acc (Lt K) y := by
  induction h with
  | intro x _ ih => exact fun y e => .intro _ (fun z hz => ih z.val (e ▸ hz) z rfl)

theorem wfW : WellFounded (Lt K) := ⟨fun y => acc_back K y.val ((wf K PN).apply y.val) y rfl⟩

def B : W1 K → Type :=
  (wfW K).fix (fun α rec => PN ⊕ ((β : {β : W1 K // Lt K β α}) × (rec β.val β.property → Prop)))

theorem B_eq (α : W1 K) : B K α = (PN ⊕ ((β : {β : W1 K // Lt K β α}) × (B K β.val → Prop))) :=
  (wfW K).fix_eq _ α

def mu : Type := (α : W1 K) × B K α

theorem cast_inj {A C : Type} (h : A = C) {x y : A} (e : cast h x = cast h y) : x = y := by
  cases h; exact e

/-- power sets of earlier stages embed in later stages -/
def up (α β : W1 K) (h : Lt K β α) (P : B K β → Prop) : B K α :=
  cast (B_eq K α).symm (.inr ⟨⟨β, h⟩, P⟩)

theorem up_inj (α β : W1 K) (h : Lt K β α) : Inj (up K α β h) := fun P Q e => by
  have e1 := cast_inj _ e
  have e2 : (⟨⟨β, h⟩, P⟩ : (γ : {γ : W1 K // Lt K γ α}) × (B K γ.val → Prop)) = ⟨⟨β, h⟩, Q⟩ :=
    Sum.inr.inj e1
  exact eq_of_heq (Sigma.mk.inj e2).2

theorem stage_inj (α : W1 K) : Inj (fun x : B K α => (⟨α, x⟩ : mu K)) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

theorem sub_eq {x y : W1 K} (e : x.val = y.val) : x = y := by
  cases x with
  | mk a ha => cases y with
    | mk b hb => cases e; rfl

def OSpec (y : W1 K) (x : W1 K) : Option {z : W1 K // Lt' K z.val y.val} → Prop
  | none => x = y
  | some z => z.val = x

include K in
theorem ospec_ex (y : W1 K) (x : {x : W1 K // Le K x.val y.val}) : ∃ o, OSpec K y x.val o :=
  (K.lem (Lt' K x.val.val y.val)).elim (fun h => ⟨some ⟨x.val, h⟩, rfl⟩)
    (fun hn => ⟨none, sub_eq K (le_antisymm K _ _ x.property (dne K _ (fun hn' => hn ⟨x.property, hn'⟩)))⟩)

def onat {A : Type} (f : A → Nat) : Option A → Nat
  | none => 0
  | some a => f a + 1

theorem onat_inj {A : Type} (f : A → Nat) (hf : Inj f) : Inj (onat f) := fun a b e => by
  cases a with
  | none => cases b with
    | none => rfl
    | some _ => exact Nat.noConfusion e
  | some a => cases b with
    | none => exact Nat.noConfusion e
    | some b => exact congrArg some (hf a b (Nat.succ.inj e))

/-- elements up to y form a countable set -/
theorem upto_countable (y : W1 K) : Countable {x : W1 K // Le K x.val y.val} :=
  match seg_countable K y with
  | ⟨f, hf⟩ =>
    let h : {x : W1 K // Le K x.val y.val} → Option {z : W1 K // Lt' K z.val y.val} :=
      fun x => K.ch (OSpec K y x.val) (ospec_ex K y x)
    have hs : ∀ x, OSpec K y x.val (h x) := fun x => K.ch_spec (OSpec K y x.val) (ospec_ex K y x)
    ⟨fun x => onat f (h x), fun a b e => by
      have e' : h a = h b := onat_inj f hf _ _ e
      have sa := hs a
      have sb := hs b
      rw [e'] at sa
      cases hb : h b with
      | none =>
        rw [hb] at sa sb
        have : a.val = b.val := sa.trans sb.symm
        cases a with
        | mk a' _ => cases b with
          | mk b' _ => cases this; rfl
      | some z =>
        rw [hb] at sa sb
        have : a.val = b.val := sa.symm.trans sb
        cases a with
        | mk a' _ => cases b with
          | mk b' _ => cases this; rfl⟩

/-- ω₁ has no largest element -/
theorem no_max (α : W1 K) : ∃ α', Lt K α α' :=
  dne K _ (fun hn => uncountable K (by
    match upto_countable K α with
    | ⟨f, hf⟩ =>
      have hle : ∀ x : W1 K, Le K x.val α.val := fun x => (le_total K x.val α.val).elim id
        (fun hax => dne K _ (fun hn' => hn ⟨x, hax, hn'⟩))
      exact ⟨fun x => f ⟨x, hle x⟩, fun a b e => congrArg Subtype.val (hf _ _ e)⟩))

/-- cofinality: countably many elements of ω₁ are bounded -/
theorem bounded (I : Type) (hI : Countable I) (s : I → W1 K) : ∃ b, ∀ i, Lt K (s i) b :=
  match omega1_regular K I hI (fun i x => Le K x.val (s i).val) (fun i => upto_countable K (s i)) with
  | ⟨x, hx⟩ => ⟨x, fun i => ⟨(le_total K (s i).val x.val).elim id (fun h => (hx i h).elim), hx i⟩⟩

/-- the stage-form strong limit: B α → Prop is strictly smaller than μ -/
theorem strong_stage (α : W1 K) : Smaller (B K α → Prop) (mu K) :=
  match no_max K α with
  | ⟨α', h'⟩ => match no_max K α' with
    | ⟨α'', h''⟩ =>
      ⟨⟨fun P => ⟨α', up K α' α h' P⟩, fun P Q e => up_inj K α' α h' P Q (stage_inj K α' _ _ e)⟩,
       fun ⟨g, hg⟩ =>
        -- B α' → Prop ↪ B α'' ↪ μ ↪ (B α → Prop) ↪ B α' : Cantor
        (cantor (B K α')).2 ⟨fun Q => up K α' α h' (g ⟨α'', up K α'' α' h'' Q⟩),
          fun Q R e => up_inj K α'' α' h'' Q R (stage_inj K α'' _ _ (hg _ _ (up_inj K α' α h' _ _ e)))⟩⟩

def low (α : W1 K) (x : PN) : B K α := cast (B_eq K α).symm (.inl x)

theorem low_inj (α : W1 K) : Inj (low K α) := fun _ _ e => Sum.inl.inj (cast_inj _ e)

def nat_pn (n : Nat) : PN := fun m => m = n

theorem nat_pn_inj : Inj nat_pn := fun a _ e => cast (congrFun e a) rfl

theorem w1_ne : ∃ _ : W1 K, True :=
  match least K (fun _ : PN => True) ⟨fun _ => True, trivial⟩ with
  | ⟨m, _, hl⟩ => ⟨⟨m, ⟨fun _ => 0, fun y _ _ => (y.property.2 (hl y.val trivial)).elim⟩⟩, trivial⟩

include K in
/-- every type smaller than μ injects into some stage -/
theorem below_stage (ν : Type) (hν : ¬ ∃ g : mu K → ν, Inj g) : ∃ α, ∃ f : ν → B K α, Inj f := by
  refine dne K _ (fun hn => hν ?_)
  have hall : ∀ α : W1 K, ∃ g : B K α → ν, Inj g := fun α =>
    (comparable K (α := ν) (β := B K α)).elim (fun hf => (hn ⟨α, hf⟩).elim) id
  let c : (α : W1 K) → B K α → ν := fun α => K.ch (fun g : B K α → ν => Inj g) (hall α)
  have hc : ∀ α, Inj (c α) := fun α => K.ch_spec (fun g : B K α → ν => Inj g) (hall α)
  match w1_ne K with
  | ⟨α0, _⟩ =>
    let w : W1 K → ν := fun x => c α0 (low K α0 x.val)
    have hw : Inj w := fun x y e => Subtype.ext (low_inj K α0 _ _ (hc α0 _ _ e))
    let n : Nat → ν := fun k => c α0 (low K α0 (nat_pn k))
    have hnn : Inj n := fun a b e => nat_pn_inj _ _ (low_inj K α0 _ _ (hc α0 _ _ e))
    match Hess.hessenberg K hnn with
    | ⟨F, hF⟩ =>
      exact ⟨fun p => F (w p.1, c p.1 p.2), fun p q e => by
        have e' := hF _ _ e
        have e1 : w p.1 = w q.1 := congrArg Prod.fst e'
        have e2 : c p.1 p.2 = c q.1 q.2 := congrArg Prod.snd e'
        cases p with
        | mk a x => cases q with
          | mk b y =>
            have hab : a = b := hw _ _ e1
            subst hab
            have hxy : x = y := hc a _ _ e2
            subst hxy
            rfl⟩

/-- the general strong limit: ν < μ gives a stage B α ⊇ ν with P(B α) < μ -/
theorem strong_limit (ν : Type) (hν : ¬ ∃ g : mu K → ν, Inj g) :
    ∃ α, (∃ f : ν → B K α, Inj f) ∧ Smaller (B K α → Prop) (mu K) :=
  match below_stage K ν hν with
  | ⟨α, hf⟩ => ⟨α, hf, strong_stage K α⟩

end BethS

end Found

#print axioms Found.BethS.no_max
#print axioms Found.BethS.bounded
#print axioms Found.BethS.strong_stage
#print axioms Found.BethS.below_stage
#print axioms Found.BethS.strong_limit
#print axioms Found.BethS.acc_back
#print axioms Found.BethS.wfW
#print axioms Found.BethS.B_eq
#print axioms Found.BethS.cast_inj
#print axioms Found.BethS.up_inj
#print axioms Found.BethS.stage_inj
#print axioms Found.BethS.sub_eq
#print axioms Found.BethS.ospec_ex
#print axioms Found.BethS.onat_inj
#print axioms Found.BethS.upto_countable
#print axioms Found.BethS.low_inj
#print axioms Found.BethS.nat_pn_inj
#print axioms Found.BethS.w1_ne
