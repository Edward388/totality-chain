/-
  T106 (b), slice N3d. found/NFParamsO — a value of the NF-model parameters
  inside the classical point, with the orders given explicitly (the
  Zermelo order Lt' of found/Cardinal is arbitrary on each type, so the
  parameter structure takes its orders as data):
  * Λ = ℕ with <, countable without a largest element;
  * κ = ω₁ (found/Omega1) with its inherited order: regular;
  * μ = ℶ_{ω₁} = Σ α, B α (found/BethStages) with the lexicographic order:
    well-founded, κ < μ, cofinality ≥ κ, and a strong limit in the form
    "each initial segment injects into a stage whose power set is smaller
    than μ" (power types compared by Eq-injections need funext otherwise).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Omega1Sub

namespace Found

namespace NFPO

open CP WO Card NFP W1 CU BethS

structure ParamsO where
  Λ : Type
  κ : Type
  μ : Type
  ltΛ : Λ → Λ → Prop
  ltκ : κ → κ → Prop
  ltμ : μ → μ → Prop
  wfΛ : WellFounded ltΛ
  wfκ : WellFounded ltκ
  wfμ : WellFounded ltμ
  linκ : ∀ x y, ltκ x y ∨ x = y ∨ ltκ y x
  noMax : ∀ i : Λ, ∃ j, ltΛ i j
  Λ_small : Smaller Λ κ
  κ_regular : ∀ S : κ → Prop, Smaller {x // S x} κ → ∃ b, ∀ x, S x → ltκ x b
  κ_lt_μ : Smaller κ μ
  μ_strong : ∀ m : μ, ∃ B : Type, (∃ f : {x // ltμ x m} → B, Inj f) ∧ Smaller (B → Prop) μ
  μ_cof : ∀ S : μ → Prop, Smaller {x // S x} κ → ∃ b, ∀ x, S x → ltμ x b

variable (K : Classical')

/-! ## sizes below ω₁ -/

include K in
/-- every uncountable type receives an injection from ω₁ -/
theorem uncount_inj (S : Type) (hS : ¬ Countable S) : ∃ f : W1 K → S, Inj f :=
  match comparable K (α := S) (β := W1 K) with
  | Or.inr h => h
  | Or.inl ⟨f, hf⟩ =>
    let Im : W1 K → Prop := fun y => ∃ s, f s = y
    have hIm : ¬ Countable {y // Im y} := fun ⟨g, hg⟩ =>
      hS ⟨fun s => g ⟨f s, s, rfl⟩, fun a b e => hf _ _ (congrArg Subtype.val (hg _ _ e))⟩
    match W1Sub.omega1_sub K Im hIm with
    | ⟨h, hh⟩ =>
      ⟨fun x => K.ch (fun s => f s = (h x).val) (h x).property, fun x y e => by
        have hx := K.ch_spec (fun s => f s = (h x).val) (h x).property
        have hy := K.ch_spec (fun s => f s = (h y).val) (h y).property
        have e' : K.ch (fun s => f s = (h x).val) (h x).property = K.ch (fun s => f s = (h y).val) (h y).property := e
        rw [e'] at hx
        exact hh _ _ (Subtype.ext (hx.symm.trans hy))⟩

include K in
theorem countable_of_smaller (S : Type) (h : Smaller S (W1 K)) : Countable S :=
  dne K _ (fun hn => h.2 (uncount_inj K S hn))

/-! ## the order of ω₁ -/

theorem lt_trans {a b c : W1 K} (h1 : Lt K a b) (h2 : Lt K b c) : Lt K a c :=
  ⟨le_trans K h1.1 h2.1, fun hca => h1.2 (le_trans K h2.1 hca)⟩

theorem lt_irrefl (a : W1 K) : ¬ Lt K a a := fun h => h.2 h.1

theorem linW (x y : W1 K) : Lt K x y ∨ x = y ∨ Lt K y x :=
  (K.lem (x = y)).elim (fun e => Or.inr (Or.inl e)) (fun ne =>
    (le_total K x.val y.val).elim
      (fun h => Or.inl ⟨h, fun h' => ne (sub_eq K (le_antisymm K _ _ h h'))⟩)
      (fun h => Or.inr (Or.inr ⟨h, fun h' => ne (sub_eq K (le_antisymm K _ _ h' h))⟩)))

/-! ## a countable chain in ω₁ -/

def chainW : Nat → W1 K
  | 0 => K.ch (fun _ => True) (w1_ne K)
  | n + 1 => K.ch (fun a => Lt K (chainW n) a) (no_max K (chainW n))

theorem chain_step (n : Nat) : Lt K (chainW K n) (chainW K (n + 1)) :=
  K.ch_spec (fun a => Lt K (chainW K n) a) (no_max K (chainW K n))

theorem chain_lt (m : Nat) : (k : Nat) → Lt K (chainW K m) (chainW K (m + k + 1))
  | 0 => chain_step K m
  | k + 1 => lt_trans K (chain_lt m k) (chain_step K (m + k + 1))

theorem le_ex : {a b : Nat} → a ≤ b → ∃ r, b = a + r
  | _, _, .refl => ⟨0, rfl⟩
  | _, _, .step h => match le_ex h with
    | ⟨r, e⟩ => ⟨r + 1, by rw [e]; rfl⟩

theorem lt_ex {m n : Nat} (h : m < n) : ∃ k, n = m + k + 1 :=
  match le_ex h with
  | ⟨k, e⟩ => ⟨k, e.trans (Nat.succ_add m k)⟩

theorem chain_inj : Inj (chainW K) := fun m n e => by
  rcases Nat.lt_or_ge m n with h | h
  · obtain ⟨k, hk⟩ := lt_ex h
    have := chain_lt K m k
    rw [← hk, e] at this
    exact (lt_irrefl K _ this).elim
  · rcases Nat.eq_or_lt_of_le h with h' | h'
    · exact h'.symm
    · obtain ⟨k, hk⟩ := lt_ex h'
      have := chain_lt K n k
      rw [← hk, e] at this
      exact (lt_irrefl K _ this).elim

/-! ## the lexicographic order on μ -/

def LexLt (p q : mu K) : Prop :=
  Lt K p.1 q.1 ∨ ∃ e : p.1 = q.1, Lt' K (cast (congrArg (B K) e) p.2) q.2

theorem lex_acc (α : W1 K) (hα : Acc (Lt K) α) : ∀ x : B K α, Acc (LexLt K) ⟨α, x⟩ := by
  induction hα with
  | intro α _ ihα =>
    intro x
    have hx := (wf K (B K α)).apply x
    induction hx with
    | intro x _ ihx =>
      constructor
      intro q hq
      cases q with
      | mk β z =>
        rcases hq with h | ⟨e, h⟩
        · exact ihα β h z
        · have e' : β = α := e
          subst e'
          exact ihx z h

theorem wfLex : WellFounded (LexLt K) := ⟨fun p => lex_acc K p.1 ((wfW K).apply p.1) p.2⟩

def pn0 : PN := fun _ => True

/-! ## the strong limit property for initial segments -/

theorem sing_eq (β β' : W1 K) (y : B K β) (y' : B K β') (e : β = β')
    (hh : HEq (fun z : B K β => z = y) (fun z : B K β' => z = y')) : (⟨β, y⟩ : mu K) = ⟨β', y'⟩ := by
  subst e
  have hP := eq_of_heq hh
  have hy : y = y' := cast (congrFun hP y) rfl
  rw [hy]

theorem up_inj2 (α β β' : W1 K) (h : Lt K β α) (h' : Lt K β' α) (y : B K β) (y' : B K β')
    (e : up K α β h (fun z => z = y) = up K α β' h' (fun z => z = y')) : (⟨β, y⟩ : mu K) = ⟨β', y'⟩ := by
  have e1 := cast_inj _ e
  have e2 : (⟨⟨β, h⟩, fun z => z = y⟩ : (γ : {γ : W1 K // Lt K γ α}) × (B K γ.val → Prop)) = ⟨⟨β', h'⟩, fun z => z = y'⟩ :=
    Sum.inr.inj e1
  have e3 := Sigma.mk.inj e2
  exact sing_eq K β β' y y' (congrArg Subtype.val e3.1) e3.2

theorem seg_below (m : mu K) (α' : W1 K) (hα : Lt K m.1 α') (y : mu K) (hy : LexLt K y m) : Lt K y.1 α' :=
  hy.elim (fun h => lt_trans K h hα) (fun ⟨e, _⟩ => e ▸ hα)

theorem strong (m : mu K) : ∃ C : Type, (∃ f : {x // LexLt K x m} → C, Inj f) ∧ Smaller (C → Prop) (mu K) :=
  match no_max K m.1 with
  | ⟨α', hα⟩ => ⟨B K α',
      ⟨fun y => up K α' y.val.1 (seg_below K m α' hα y.val y.property) (fun z => z = y.val.2),
       fun _ _ e => Subtype.ext (up_inj2 K α' _ _ _ _ _ _ e)⟩,
      strong_stage K α'⟩

/-! ## the parameter value -/

include K in
theorem omega1_regular' (S : W1 K → Prop) (h : Smaller {x // S x} (W1 K)) : ∃ b, ∀ x, S x → Lt K x b :=
  match bounded K {x // S x} (countable_of_smaller K _ h) (fun x => x.val) with
  | ⟨b, hb⟩ => ⟨b, fun x hx => hb ⟨x, hx⟩⟩

theorem kappa_lt_mu : Smaller (W1 K) (mu K) :=
  ⟨⟨fun α => ⟨α, low K α pn0⟩, fun _ _ e => congrArg Sigma.fst e⟩,
   fun ⟨g, hg⟩ => match w1_ne K with
    | ⟨α0, _⟩ => match strong_stage K α0 with
      | ⟨⟨f, hf⟩, _⟩ => (cantor (B K α0)).2 ⟨fun P => low K α0 (g (f P)).val,
          fun _ _ e => hf _ _ (hg _ _ (Subtype.ext (low_inj K α0 _ _ e)))⟩⟩

include K in
theorem mu_cof (S : mu K → Prop) (h : Smaller {x // S x} (W1 K)) : ∃ b, ∀ x, S x → LexLt K x b :=
  match bounded K {x // S x} (countable_of_smaller K _ h) (fun x => x.val.1) with
  | ⟨b, hb⟩ => ⟨⟨b, low K b pn0⟩, fun x hx => Or.inl (hb ⟨x, hx⟩)⟩

/-- the parameters exist in the classical point -/
def params : ParamsO where
  Λ := Nat
  κ := W1 K
  μ := mu K
  ltΛ a b := a < b
  ltκ := Lt K
  ltμ := LexLt K
  wfΛ := Nat.lt_wfRel.wf
  wfκ := wfW K
  wfμ := wfLex K
  linκ := linW K
  noMax i := ⟨i + 1, Nat.lt_succ_self i⟩
  Λ_small := ⟨⟨chainW K, chain_inj K⟩, uncountable K⟩
  κ_regular := omega1_regular' K
  κ_lt_μ := kappa_lt_mu K
  μ_strong := strong K
  μ_cof := mu_cof K

end NFPO

end Found

#print axioms Found.NFPO.uncount_inj
#print axioms Found.NFPO.countable_of_smaller
#print axioms Found.NFPO.linW
#print axioms Found.NFPO.chain_inj
#print axioms Found.NFPO.wfLex
#print axioms Found.NFPO.up_inj2
#print axioms Found.NFPO.strong
#print axioms Found.NFPO.omega1_regular'
#print axioms Found.NFPO.kappa_lt_mu
#print axioms Found.NFPO.mu_cof
#print axioms Found.NFPO.params
#print axioms Found.NFPO.lt_trans
#print axioms Found.NFPO.lt_irrefl
#print axioms Found.NFPO.chain_step
#print axioms Found.NFPO.chain_lt
#print axioms Found.NFPO.le_ex
#print axioms Found.NFPO.lt_ex
#print axioms Found.NFPO.lex_acc
#print axioms Found.NFPO.sing_eq
#print axioms Found.NFPO.seg_below
