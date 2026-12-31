/-
  T124 (b), part 4. found/PAEmbed — embedding Peano arithmetic into Z∞
  (found/Zinf), hence PA is consistent, and every PA-provable sequent has
  cut-free Z∞-derivations of height below ε₀.
  Part A: substitution on terms and formulas, and transport of Z∞
  derivations along items related by a meaning-preserving substitution.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Zinf

namespace Found

namespace PAE

open _root_.Found.Ord _root_.Found.Zinf

def subT (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (subT σ t)
  | .add s t => .add (subT σ s) (subT σ t)
  | .mul s t => .mul (subT σ s) (subT σ t)

def shiftT (t : Tm) : Tm := subT (fun v => .var (v + 1)) t

def upS (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | v + 1 => shiftT (σ v)

def subF (σ : Nat → Tm) : Fm → Fm
  | .eq s t => .eq (subT σ s) (subT σ t)
  | .ne s t => .ne (subT σ s) (subT σ t)
  | .and a b => .and (subF σ a) (subF σ b)
  | .or a b => .or (subF σ a) (subF σ b)
  | .all a => .all (subF (upS σ) a)
  | .ex a => .ex (subF (upS σ) a)

theorem ev_subT (ρ' ρ : Nat → Nat) (σ : Nat → Tm) (h : ∀ v, ev ρ' (σ v) = ρ v) :
    (t : Tm) → ev ρ' (subT σ t) = ev ρ t
  | .var i => h i
  | .zero => rfl
  | .succ t => congrArg (· + 1) (ev_subT ρ' ρ σ h t)
  | .add s t => by show ev ρ' (subT σ s) + ev ρ' (subT σ t) = _; rw [ev_subT ρ' ρ σ h s, ev_subT ρ' ρ σ h t]; rfl
  | .mul s t => by show ev ρ' (subT σ s) * ev ρ' (subT σ t) = _; rw [ev_subT ρ' ρ σ h s, ev_subT ρ' ρ σ h t]; rfl

theorem ev_shift (n : Nat) (ρ : Nat → Nat) (t : Tm) : ev (cons n ρ) (shiftT t) = ev ρ t :=
  ev_subT (cons n ρ) ρ _ (fun _ => rfl) t

theorem ev_upS (ρ' ρ : Nat → Nat) (σ : Nat → Tm) (h : ∀ v, ev ρ' (σ v) = ρ v) (n : Nat) :
    ∀ v, ev (cons n ρ') (upS σ v) = cons n ρ v
  | 0 => rfl
  | v + 1 => (ev_shift n ρ' (σ v)).trans (h v)

theorem trueAt_sub (σ : Nat → Tm) : (A : Fm) → (ρ' ρ : Nat → Nat) → (∀ v, ev ρ' (σ v) = ρ v) →
    (TrueAt (subF σ A) ρ' ↔ TrueAt A ρ)
  | .eq s t, ρ', ρ, h => by
    show ev ρ' (subT σ s) = ev ρ' (subT σ t) ↔ ev ρ s = ev ρ t
    rw [ev_subT ρ' ρ σ h s, ev_subT ρ' ρ σ h t]
  | .ne s t, ρ', ρ, h => by
    show ev ρ' (subT σ s) ≠ ev ρ' (subT σ t) ↔ ev ρ s ≠ ev ρ t
    rw [ev_subT ρ' ρ σ h s, ev_subT ρ' ρ σ h t]
  | .and _ _, _, _, _ => Iff.rfl
  | .or _ _, _, _, _ => Iff.rfl
  | .all _, _, _, _ => Iff.rfl
  | .ex _, _, _, _ => Iff.rfl

theorem subT_var : (t : Tm) → subT Tm.var t = t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => congrArg Tm.succ (subT_var t)
  | .add s t => by show Tm.add _ _ = _; rw [subT_var s, subT_var t]
  | .mul s t => by show Tm.mul _ _ = _; rw [subT_var s, subT_var t]

theorem subT_ext {σ τ : Nat → Tm} (h : ∀ v, σ v = τ v) : (t : Tm) → subT σ t = subT τ t
  | .var i => h i
  | .zero => rfl
  | .succ t => congrArg Tm.succ (subT_ext h t)
  | .add s t => by show Tm.add _ _ = _; rw [subT_ext h s, subT_ext h t]; rfl
  | .mul s t => by show Tm.mul _ _ = _; rw [subT_ext h s, subT_ext h t]; rfl

theorem upS_ext {σ τ : Nat → Tm} (h : ∀ v, σ v = τ v) : ∀ v, upS σ v = upS τ v
  | 0 => rfl
  | v + 1 => congrArg shiftT (h v)

theorem subF_ext : (A : Fm) → {σ τ : Nat → Tm} → (∀ v, σ v = τ v) → subF σ A = subF τ A
  | .eq s t, _, _, h => by show Fm.eq _ _ = _; rw [subT_ext h s, subT_ext h t]; rfl
  | .ne s t, _, _, h => by show Fm.ne _ _ = _; rw [subT_ext h s, subT_ext h t]; rfl
  | .and a b, _, _, h => by show Fm.and _ _ = _; rw [subF_ext a h, subF_ext b h]; rfl
  | .or a b, _, _, h => by show Fm.or _ _ = _; rw [subF_ext a h, subF_ext b h]; rfl
  | .all a, _, _, h => congrArg Fm.all (subF_ext a (upS_ext h))
  | .ex a, _, _, h => congrArg Fm.ex (subF_ext a (upS_ext h))

theorem upS_var : ∀ v, upS Tm.var v = Tm.var v
  | 0 => rfl
  | _ + 1 => rfl

theorem subF_var : (A : Fm) → subF Tm.var A = A
  | .eq s t => by show Fm.eq _ _ = _; rw [subT_var s, subT_var t]
  | .ne s t => by show Fm.ne _ _ = _; rw [subT_var s, subT_var t]
  | .and a b => by show Fm.and _ _ = _; rw [subF_var a, subF_var b]
  | .or a b => by show Fm.or _ _ = _; rw [subF_var a, subF_var b]
  | .all a => congrArg Fm.all ((subF_ext a upS_var).trans (subF_var a))
  | .ex a => congrArg Fm.ex ((subF_ext a upS_var).trans (subF_var a))

/-- two items have the same meaning: same shape, equivalent atoms -/
def Eqv : Fm → (Nat → Nat) → Fm → (Nat → Nat) → Prop
  | .eq s t, ρ, .eq s' t', ρ' => (ev ρ s = ev ρ t ↔ ev ρ' s' = ev ρ' t')
  | .eq _ _, _, .ne _ _, _ => False
  | .eq _ _, _, .and _ _, _ => False
  | .eq _ _, _, .or _ _, _ => False
  | .eq _ _, _, .all _, _ => False
  | .eq _ _, _, .ex _, _ => False
  | .ne _ _, _, .eq _ _, _ => False
  | .ne s t, ρ, .ne s' t', ρ' => (ev ρ s = ev ρ t ↔ ev ρ' s' = ev ρ' t')
  | .ne _ _, _, .and _ _, _ => False
  | .ne _ _, _, .or _ _, _ => False
  | .ne _ _, _, .all _, _ => False
  | .ne _ _, _, .ex _, _ => False
  | .and _ _, _, .eq _ _, _ => False
  | .and _ _, _, .ne _ _, _ => False
  | .and a b, ρ, .and a' b', ρ' => Eqv a ρ a' ρ' ∧ Eqv b ρ b' ρ'
  | .and _ _, _, .or _ _, _ => False
  | .and _ _, _, .all _, _ => False
  | .and _ _, _, .ex _, _ => False
  | .or _ _, _, .eq _ _, _ => False
  | .or _ _, _, .ne _ _, _ => False
  | .or _ _, _, .and _ _, _ => False
  | .or a b, ρ, .or a' b', ρ' => Eqv a ρ a' ρ' ∧ Eqv b ρ b' ρ'
  | .or _ _, _, .all _, _ => False
  | .or _ _, _, .ex _, _ => False
  | .all _, _, .eq _ _, _ => False
  | .all _, _, .ne _ _, _ => False
  | .all _, _, .and _ _, _ => False
  | .all _, _, .or _ _, _ => False
  | .all a, ρ, .all a', ρ' => ∀ n, Eqv a (cons n ρ) a' (cons n ρ')
  | .all _, _, .ex _, _ => False
  | .ex _, _, .eq _ _, _ => False
  | .ex _, _, .ne _ _, _ => False
  | .ex _, _, .and _ _, _ => False
  | .ex _, _, .or _ _, _ => False
  | .ex _, _, .all _, _ => False
  | .ex a, ρ, .ex a', ρ' => ∀ n, Eqv a (cons n ρ) a' (cons n ρ')

theorem eqv_refl : (A : Fm) → (ρ : Nat → Nat) → Eqv A ρ A ρ
  | .eq _ _, _ => Iff.rfl
  | .ne _ _, _ => Iff.rfl
  | .and a b, ρ => ⟨eqv_refl a ρ, eqv_refl b ρ⟩
  | .or a b, ρ => ⟨eqv_refl a ρ, eqv_refl b ρ⟩
  | .all a, ρ => fun n => eqv_refl a (cons n ρ)
  | .ex a, ρ => fun n => eqv_refl a (cons n ρ)

theorem eqv_symm : (A : Fm) → (ρ : Nat → Nat) → (A' : Fm) → (ρ' : Nat → Nat) → Eqv A ρ A' ρ' → Eqv A' ρ' A ρ
  | .eq _ _, _, .eq _ _, _, h => h.symm
  | .ne _ _, _, .ne _ _, _, h => h.symm
  | .and a b, ρ, .and a' b', ρ', h => ⟨eqv_symm a ρ a' ρ' h.1, eqv_symm b ρ b' ρ' h.2⟩
  | .or a b, ρ, .or a' b', ρ', h => ⟨eqv_symm a ρ a' ρ' h.1, eqv_symm b ρ b' ρ' h.2⟩
  | .all a, _, .all a', _, h => fun n => eqv_symm a _ a' _ (h n)
  | .ex a, _, .ex a', _, h => fun n => eqv_symm a _ a' _ (h n)
  | .eq _ _, _, .ne _ _, _, h => h.elim
  | .eq _ _, _, .and _ _, _, h => h.elim
  | .eq _ _, _, .or _ _, _, h => h.elim
  | .eq _ _, _, .all _, _, h => h.elim
  | .eq _ _, _, .ex _, _, h => h.elim
  | .ne _ _, _, .eq _ _, _, h => h.elim
  | .ne _ _, _, .and _ _, _, h => h.elim
  | .ne _ _, _, .or _ _, _, h => h.elim
  | .ne _ _, _, .all _, _, h => h.elim
  | .ne _ _, _, .ex _, _, h => h.elim
  | .and _ _, _, .eq _ _, _, h => h.elim
  | .and _ _, _, .ne _ _, _, h => h.elim
  | .and _ _, _, .or _ _, _, h => h.elim
  | .and _ _, _, .all _, _, h => h.elim
  | .and _ _, _, .ex _, _, h => h.elim
  | .or _ _, _, .eq _ _, _, h => h.elim
  | .or _ _, _, .ne _ _, _, h => h.elim
  | .or _ _, _, .and _ _, _, h => h.elim
  | .or _ _, _, .all _, _, h => h.elim
  | .or _ _, _, .ex _, _, h => h.elim
  | .all _, _, .eq _ _, _, h => h.elim
  | .all _, _, .ne _ _, _, h => h.elim
  | .all _, _, .and _ _, _, h => h.elim
  | .all _, _, .or _ _, _, h => h.elim
  | .all _, _, .ex _, _, h => h.elim
  | .ex _, _, .eq _ _, _, h => h.elim
  | .ex _, _, .ne _ _, _, h => h.elim
  | .ex _, _, .and _ _, _, h => h.elim
  | .ex _, _, .or _ _, _, h => h.elim
  | .ex _, _, .all _, _, h => h.elim

theorem eqv_sub (σ : Nat → Tm) : (A : Fm) → (ρ' ρ : Nat → Nat) → (∀ v, ev ρ' (σ v) = ρ v) →
    Eqv (subF σ A) ρ' A ρ
  | .eq s t, ρ', ρ, h => by
    show ev ρ' (subT σ s) = ev ρ' (subT σ t) ↔ ev ρ s = ev ρ t
    rw [ev_subT ρ' ρ σ h s, ev_subT ρ' ρ σ h t]
  | .ne s t, ρ', ρ, h => by
    show ev ρ' (subT σ s) = ev ρ' (subT σ t) ↔ ev ρ s = ev ρ t
    rw [ev_subT ρ' ρ σ h s, ev_subT ρ' ρ σ h t]
  | .and a b, ρ', ρ, h => ⟨eqv_sub σ a ρ' ρ h, eqv_sub σ b ρ' ρ h⟩
  | .or a b, ρ', ρ, h => ⟨eqv_sub σ a ρ' ρ h, eqv_sub σ b ρ' ρ h⟩
  | .all a, ρ', ρ, h => fun n => eqv_sub (upS σ) a (cons n ρ') (cons n ρ) (ev_upS ρ' ρ σ h n)
  | .ex a, ρ', ρ, h => fun n => eqv_sub (upS σ) a (cons n ρ') (cons n ρ) (ev_upS ρ' ρ σ h n)

theorem eqv_dual : (A : Fm) → (ρ : Nat → Nat) → (A' : Fm) → (ρ' : Nat → Nat) → Eqv A ρ A' ρ' →
    Eqv (dual A) ρ (dual A') ρ'
  | .eq _ _, _, .eq _ _, _, h => h
  | .ne _ _, _, .ne _ _, _, h => h
  | .and a b, ρ, .and a' b', ρ', h => ⟨eqv_dual a ρ a' ρ' h.1, eqv_dual b ρ b' ρ' h.2⟩
  | .or a b, ρ, .or a' b', ρ', h => ⟨eqv_dual a ρ a' ρ' h.1, eqv_dual b ρ b' ρ' h.2⟩
  | .all a, _, .all a', _, h => fun n => eqv_dual a _ a' _ (h n)
  | .ex a, _, .ex a', _, h => fun n => eqv_dual a _ a' _ (h n)
  | .eq _ _, _, .ne _ _, _, h => h.elim
  | .eq _ _, _, .and _ _, _, h => h.elim
  | .eq _ _, _, .or _ _, _, h => h.elim
  | .eq _ _, _, .all _, _, h => h.elim
  | .eq _ _, _, .ex _, _, h => h.elim
  | .ne _ _, _, .eq _ _, _, h => h.elim
  | .ne _ _, _, .and _ _, _, h => h.elim
  | .ne _ _, _, .or _ _, _, h => h.elim
  | .ne _ _, _, .all _, _, h => h.elim
  | .ne _ _, _, .ex _, _, h => h.elim
  | .and _ _, _, .eq _ _, _, h => h.elim
  | .and _ _, _, .ne _ _, _, h => h.elim
  | .and _ _, _, .or _ _, _, h => h.elim
  | .and _ _, _, .all _, _, h => h.elim
  | .and _ _, _, .ex _, _, h => h.elim
  | .or _ _, _, .eq _ _, _, h => h.elim
  | .or _ _, _, .ne _ _, _, h => h.elim
  | .or _ _, _, .and _ _, _, h => h.elim
  | .or _ _, _, .all _, _, h => h.elim
  | .or _ _, _, .ex _, _, h => h.elim
  | .all _, _, .eq _ _, _, h => h.elim
  | .all _, _, .ne _ _, _, h => h.elim
  | .all _, _, .and _ _, _, h => h.elim
  | .all _, _, .or _ _, _, h => h.elim
  | .all _, _, .ex _, _, h => h.elim
  | .ex _, _, .eq _ _, _, h => h.elim
  | .ex _, _, .ne _ _, _, h => h.elim
  | .ex _, _, .and _ _, _, h => h.elim
  | .ex _, _, .or _ _, _, h => h.elim
  | .ex _, _, .all _, _, h => h.elim

theorem eqv_true : (A : Fm) → (ρ : Nat → Nat) → (A' : Fm) → (ρ' : Nat → Nat) → Eqv A ρ A' ρ' →
    TrueAt A ρ → TrueAt A' ρ'
  | .eq _ _, _, .eq _ _, _, h, t => h.mp t
  | .ne _ _, _, .ne _ _, _, h, t => fun e => t (h.mpr e)
  | .and _ _, _, _, _, _, t => t.elim
  | .or _ _, _, _, _, _, t => t.elim
  | .all _, _, _, _, _, t => t.elim
  | .ex _, _, _, _, _, t => t.elim
  | .eq _ _, _, .ne _ _, _, h, _ => h.elim
  | .eq _ _, _, .and _ _, _, h, _ => h.elim
  | .eq _ _, _, .or _ _, _, h, _ => h.elim
  | .eq _ _, _, .all _, _, h, _ => h.elim
  | .eq _ _, _, .ex _, _, h, _ => h.elim
  | .ne _ _, _, .eq _ _, _, h, _ => h.elim
  | .ne _ _, _, .and _ _, _, h, _ => h.elim
  | .ne _ _, _, .or _ _, _, h, _ => h.elim
  | .ne _ _, _, .all _, _, h, _ => h.elim
  | .ne _ _, _, .ex _, _, h, _ => h.elim

def Covers (Γ Γ' : List Item) : Prop := ∀ x, x ∈ Γ → ∃ x', x' ∈ Γ' ∧ Eqv x.1 x.2 x'.1 x'.2

theorem covers_cons {Γ Γ' : List Item} (h : Covers Γ Γ') (x x' : Item) (he : Eqv x.1 x.2 x'.1 x'.2) :
    Covers (x :: Γ) (x' :: Γ') := fun y m =>
  (mem_cons' m).elim (fun e => ⟨x', .head _, by rw [e]; exact he⟩) (fun m' => match h y m' with
    | ⟨y', hy', hr'⟩ => ⟨y', .tail _ hy', hr'⟩)

theorem mem_of_eq {x : Item} {Γ : List Item} (A : Fm) (ρ : Nat → Nat) (hx : x ∈ Γ) (e : x.1 = A) (e2 : x.2 = ρ) :
    (A, ρ) ∈ Γ := by
  have : x = (A, ρ) := by
    cases x with
    | mk f g => cases e; cases e2; rfl
  rw [← this]; exact hx
theorem eqv_and_inv (A B : Fm) (ρ ρ' : Nat → Nat) : (F : Fm) → Eqv (.and A B) ρ F ρ' → ∃ A' B', F = .and A' B' ∧ Eqv A ρ A' ρ' ∧ Eqv B ρ B' ρ'
  | .eq _ _, h => h.elim
  | .ne _ _, h => h.elim
  | .and A' B', h => ⟨A', B', rfl, h.1, h.2⟩
  | .or _ _, h => h.elim
  | .all _, h => h.elim
  | .ex _, h => h.elim

theorem eqv_or_inv (A B : Fm) (ρ ρ' : Nat → Nat) : (F : Fm) → Eqv (.or A B) ρ F ρ' → ∃ A' B', F = .or A' B' ∧ Eqv A ρ A' ρ' ∧ Eqv B ρ B' ρ'
  | .eq _ _, h => h.elim
  | .ne _ _, h => h.elim
  | .and _ _, h => h.elim
  | .or A' B', h => ⟨A', B', rfl, h.1, h.2⟩
  | .all _, h => h.elim
  | .ex _, h => h.elim

theorem eqv_all_inv (A : Fm) (ρ ρ' : Nat → Nat) : (F : Fm) → Eqv (.all A) ρ F ρ' → ∃ A', F = .all A' ∧ ∀ n, Eqv A (cons n ρ) A' (cons n ρ')
  | .eq _ _, h => h.elim
  | .ne _ _, h => h.elim
  | .and _ _, h => h.elim
  | .or _ _, h => h.elim
  | .all A', h => ⟨A', rfl, h⟩
  | .ex _, h => h.elim

theorem eqv_ex_inv (A : Fm) (ρ ρ' : Nat → Nat) : (F : Fm) → Eqv (.ex A) ρ F ρ' → ∃ A', F = .ex A' ∧ ∀ n, Eqv A (cons n ρ) A' (cons n ρ')
  | .eq _ _, h => h.elim
  | .ne _ _, h => h.elim
  | .and _ _, h => h.elim
  | .or _ _, h => h.elim
  | .all _, h => h.elim
  | .ex A', h => ⟨A', rfl, h⟩

/-- transport of Z∞ derivations along items with the same meaning -/
theorem transport {α r Γ} (d : Der α r Γ) : ∀ Γ', Covers Γ Γ' → Der α r Γ' := by
  induction d with
  | ax A ρ m t =>
    intro Γ' h
    match h _ m with
    | ⟨x', hx', he⟩ => exact .ax x'.1 x'.2 hx' (eqv_true A ρ x'.1 x'.2 he t)
  | and A B ρ β γ m _ _ h1 h2 ih1 ih2 =>
    intro Γ' h
    match h _ m with
    | ⟨x', hx', he⟩ => match eqv_and_inv A B ρ x'.2 x'.1 he with
      | ⟨A', B', eF, eA, eB⟩ =>
        exact .and A' B' x'.2 β γ (mem_of_eq _ _ hx' eF rfl)
          (ih1 _ (covers_cons h _ (A', x'.2) eA)) (ih2 _ (covers_cons h _ (B', x'.2) eB)) h1 h2
  | orL A B ρ β m _ h1 ih =>
    intro Γ' h
    match h _ m with
    | ⟨x', hx', he⟩ => match eqv_or_inv A B ρ x'.2 x'.1 he with
      | ⟨A', B', eF, eA, _⟩ =>
        exact .orL A' B' x'.2 β (mem_of_eq _ _ hx' eF rfl) (ih _ (covers_cons h _ (A', x'.2) eA)) h1
  | orR A B ρ β m _ h1 ih =>
    intro Γ' h
    match h _ m with
    | ⟨x', hx', he⟩ => match eqv_or_inv A B ρ x'.2 x'.1 he with
      | ⟨A', B', eF, _, eB⟩ =>
        exact .orR A' B' x'.2 β (mem_of_eq _ _ hx' eF rfl) (ih _ (covers_cons h _ (B', x'.2) eB)) h1
  | all A ρ β m _ h1 ih =>
    intro Γ' h
    match h _ m with
    | ⟨x', hx', he⟩ => match eqv_all_inv A ρ x'.2 x'.1 he with
      | ⟨A', eF, eA⟩ =>
        exact .all A' x'.2 β (mem_of_eq _ _ hx' eF rfl)
          (fun n => ih n _ (covers_cons h _ (A', cons n x'.2) (eA n))) h1
  | ex A ρ n β m _ h1 ih =>
    intro Γ' h
    match h _ m with
    | ⟨x', hx', he⟩ => match eqv_ex_inv A ρ x'.2 x'.1 he with
      | ⟨A', eF, eA⟩ =>
        exact .ex A' x'.2 n β (mem_of_eq _ _ hx' eF rfl) (ih _ (covers_cons h _ (A', cons n x'.2) (eA n))) h1
  | cut C ρ β γ hr _ _ h1 h2 ih1 ih2 =>
    intro Γ' h
    exact .cut C ρ β γ hr (ih1 _ (covers_cons h _ _ (eqv_refl C ρ)))
      (ih2 _ (covers_cons h _ _ (eqv_refl (dual C) ρ))) h1 h2

/-! ## Part B: heights ω·d + n, rank monotonicity -/

def fin : Nat → ON
  | 0 => .zero
  | m + 1 => .oadd .zero m .zero

def one : ON := .oadd .zero 0 .zero

def om : Nat → Nat → ON
  | 0, n => fin n
  | d + 1, n => .oadd one d (fin n)

theorem fin_lt : {m n : Nat} → m < n → Lt (fin m) (fin n)
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _ + 1, h => lt_of_coef (Nat.lt_of_succ_lt_succ h)

theorem om_lt_n {m n : Nat} (h : m < n) : (D : Nat) → Lt (om D m) (om D n)
  | 0 => fin_lt h
  | _ + 1 => lt_of_tail (fin_lt h)

theorem om_lt_succ : (d n : Nat) → Lt (om d n) (om (d + 1) 0)
  | 0, 0 => rfl
  | 0, _ + 1 => lt_of_exp (rfl : cmp ON.zero one = .lt)
  | _ + 1, _ => lt_of_coef (Nat.lt_succ_self _)

theorem om_lt_d {d : Nat} (n : Nat) : {D : Nat} → d < D → Lt (om d n) (om D 0)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | D + 1, h => (Nat.lt_or_ge d D).elim (fun hl => lt_trans _ _ _ (om_lt_d n hl) (om_lt_succ D 0))
      (fun hg => by
        have e : d = D := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
        rw [e]; exact om_lt_succ D n)

theorem raise_om {d D r Γ} (h : d ≤ D) (x : Der (om d 0) r Γ) : Der (om D 0) r Γ :=
  (Nat.lt_or_ge d D).elim (fun hl => raise x (om_lt_d 0 hl))
    (fun hg => by have e : d = D := Nat.le_antisymm h hg; rw [← e]; exact x)

theorem rank_mono {α r Γ} (d : Der α r Γ) : ∀ {r'}, r ≤ r' → Der α r' Γ := by
  induction d with
  | ax A ρ m t => exact fun _ => .ax A ρ m t
  | and A B ρ β γ m _ _ h1 h2 ih1 ih2 => exact fun h => .and A B ρ β γ m (ih1 h) (ih2 h) h1 h2
  | orL A B ρ β m _ h1 ih => exact fun h => .orL A B ρ β m (ih h) h1
  | orR A B ρ β m _ h1 ih => exact fun h => .orR A B ρ β m (ih h) h1
  | all A ρ β m _ h1 ih => exact fun h => .all A ρ β m (fun n => ih n h) h1
  | ex A ρ n β m _ h1 ih => exact fun h => .ex A ρ n β m (ih h) h1
  | cut C ρ β γ hr _ _ h1 h2 ih1 ih2 => exact fun h => .cut C ρ β γ (Nat.lt_of_lt_of_le hr h) (ih1 h) (ih2 h) h1 h2

/-! ## Part C: Peano arithmetic (Tait calculus) and its embedding -/

def shσ (v : Nat) : Tm := .var (v + 1)
def c0 (t : Tm) : Nat → Tm
  | 0 => t
  | v + 1 => .var v
def sσ : Nat → Tm
  | 0 => .succ (.var 0)
  | v + 1 => .var (v + 1)

def sh : List Fm → List Fm
  | [] => []
  | A :: Γ => subF shσ A :: sh Γ

def mapI (ρ : Nat → Nat) : List Fm → List Item
  | [] => []
  | A :: Γ => (A, ρ) :: mapI ρ Γ

theorem mem_mapI (ρ : Nat → Nat) {A : Fm} : (Γ : List Fm) → A ∈ Γ → (A, ρ) ∈ mapI ρ Γ
  | [], m => nomatch m
  | _ :: Γ, m => by
    cases m with
    | head => exact .head _
    | tail _ m' => exact .tail _ (mem_mapI ρ Γ m')

/-- Peano arithmetic: true literal sequents (the quantifier-free axioms), the
  logical rules, cut, and induction -/
inductive PD : List Fm → Prop where
  | ax {Γ} : (∀ ρ : Nat → Nat, ∃ A, A ∈ Γ ∧ TrueAt A ρ) → PD Γ
  | and {Γ A B} : .and A B ∈ Γ → PD (A :: Γ) → PD (B :: Γ) → PD Γ
  | orL {Γ A B} : .or A B ∈ Γ → PD (A :: Γ) → PD Γ
  | orR {Γ A B} : .or A B ∈ Γ → PD (B :: Γ) → PD Γ
  | all {Γ A} : .all A ∈ Γ → PD (A :: sh Γ) → PD Γ
  | ex {Γ A} (t : Tm) : .ex A ∈ Γ → PD (subF (c0 t) A :: Γ) → PD Γ
  | cut {Γ} (C : Fm) : PD (C :: Γ) → PD (dual C :: Γ) → PD Γ
  | ind {Γ A} : .all A ∈ Γ → PD (subF (c0 .zero) A :: Γ) → PD (subF sσ A :: dual A :: sh Γ) → PD Γ

theorem covers_sh (n : Nat) (ρ : Nat → Nat) : (Γ : List Fm) → Covers (mapI (cons n ρ) (sh Γ)) (mapI ρ Γ)
  | [] => fun _ m => nomatch m
  | A :: Γ => covers_cons (covers_sh n ρ Γ) _ (A, ρ) (eqv_sub shσ A (cons n ρ) ρ (fun _ => rfl))

theorem covers_id (Γ : List Item) : Covers Γ Γ := fun x m => ⟨x, m, eqv_refl x.1 x.2⟩

theorem covers_tail {Γ Γ' : List Item} (y : Item) (h : Covers Γ Γ') : Covers Γ (y :: Γ') := fun x m =>
  match h x m with
  | ⟨x', hx', he⟩ => ⟨x', .tail _ hx', he⟩

theorem eqv_inst (t : Tm) (A : Fm) (ρ : Nat → Nat) : Eqv (subF (c0 t) A) ρ A (cons (ev ρ t) ρ) :=
  eqv_sub (c0 t) A ρ (cons (ev ρ t) ρ) (fun v => match v with | 0 => rfl | _ + 1 => rfl)

theorem eqv_succ (A : Fm) (n : Nat) (ρ : Nat → Nat) : Eqv (subF sσ A) (cons n ρ) A (cons (n + 1) ρ) :=
  eqv_sub sσ A (cons n ρ) (cons (n + 1) ρ) (fun v => match v with | 0 => rfl | _ + 1 => rfl)

theorem max_le_l (a b : Nat) : a ≤ a + b := Nat.le_add_right a b
theorem max_le_r (a b : Nat) : b ≤ a + b := Nat.le_add_left b a

/-- the embedding: every PA-derivable sequent has, at every environment, a
  Z∞-derivation of height ω·d and cut rank r (uniformly) -/
theorem embed {Γ : List Fm} (p : PD Γ) : ∃ d r, ∀ ρ, Der (om d 0) r (mapI ρ Γ) := by
  induction p with
  | ax h => exact ⟨0, 0, fun ρ => match h ρ with | ⟨A, m, t⟩ => .ax A ρ (mem_mapI ρ _ m) t⟩
  | @and Γ A B m _ _ ih1 ih2 =>
    match ih1, ih2 with
    | ⟨d1, r1, D1⟩, ⟨d2, r2, D2⟩ =>
      exact ⟨Nat.add d1 d2 + 1, Nat.add r1 r2, fun ρ =>
        .and A B ρ _ _ (mem_mapI ρ _ m) (rank_mono (D1 ρ) (max_le_l _ _)) (rank_mono (D2 ρ) (max_le_r _ _))
          (om_lt_d 0 (Nat.lt_succ_of_le (max_le_l _ _))) (om_lt_d 0 (Nat.lt_succ_of_le (max_le_r _ _)))⟩
  | @orL Γ A B m _ ih =>
    match ih with
    | ⟨d1, r1, D1⟩ => exact ⟨d1 + 1, r1, fun ρ => .orL A B ρ _ (mem_mapI ρ _ m) (D1 ρ) (om_lt_succ d1 0)⟩
  | @orR Γ A B m _ ih =>
    match ih with
    | ⟨d1, r1, D1⟩ => exact ⟨d1 + 1, r1, fun ρ => .orR A B ρ _ (mem_mapI ρ _ m) (D1 ρ) (om_lt_succ d1 0)⟩
  | @all Γ A m _ ih =>
    match ih with
    | ⟨d1, r1, D1⟩ =>
      exact ⟨d1 + 1, r1, fun ρ => .all A ρ (fun _ => om d1 0) (mem_mapI ρ _ m)
        (fun n => transport (D1 (cons n ρ)) _ (covers_cons (covers_sh n ρ Γ) _ _ (eqv_refl A (cons n ρ))))
        (fun _ => om_lt_succ d1 0)⟩
  | @ex Γ A t m _ ih =>
    match ih with
    | ⟨d1, r1, D1⟩ =>
      exact ⟨d1 + 1, r1, fun ρ => .ex A ρ (ev ρ t) _ (mem_mapI ρ _ m)
        (transport (D1 ρ) _ (covers_cons (covers_id _) _ _ (eqv_inst t A ρ))) (om_lt_succ d1 0)⟩
  | @cut Γ C _ _ ih1 ih2 =>
    match ih1, ih2 with
    | ⟨d1, r1, D1⟩, ⟨d2, r2, D2⟩ =>
      exact ⟨Nat.add d1 d2 + 1, Nat.add (Nat.add r1 r2) (rk C + 1), fun ρ =>
        .cut C ρ _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (max_le_r _ _))
          (rank_mono (D1 ρ) (Nat.le_trans (max_le_l _ _) (max_le_l _ _)))
          (rank_mono (D2 ρ) (Nat.le_trans (max_le_r _ _) (max_le_l _ _)))
          (om_lt_d 0 (Nat.lt_succ_of_le (max_le_l _ _))) (om_lt_d 0 (Nat.lt_succ_of_le (max_le_r _ _)))⟩
  | @ind Γ A m _ _ ih0 ihs =>
    match ih0, ihs with
    | ⟨d0, r0, D0⟩, ⟨ds, rs, DS⟩ =>
      refine ⟨Nat.add d0 ds + 1, Nat.add (Nat.add r0 rs) (rk A + 1), fun ρ => ?_⟩
      have hR0 : r0 ≤ Nat.add (Nat.add r0 rs) (rk A + 1) := Nat.le_trans (max_le_l _ _) (max_le_l _ _)
      have hRs : rs ≤ Nat.add (Nat.add r0 rs) (rk A + 1) := Nat.le_trans (max_le_r _ _) (max_le_l _ _)
      have hRA : rk A < Nat.add (Nat.add r0 rs) (rk A + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (max_le_r _ _)
      -- the chain of cuts: A(n) at height ω·D + n
      have chain : ∀ n, Der (om (Nat.add d0 ds) n) (Nat.add (Nat.add r0 rs) (rk A + 1)) ((A, cons n ρ) :: mapI ρ Γ) := by
        intro n
        induction n with
        | zero =>
          exact raise_om (max_le_l _ _)
            (rank_mono (transport (D0 ρ) _ (covers_cons (covers_id _) _ _ (eqv_inst .zero A ρ))) hR0)
        | succ n ihn =>
          have left : Der (om (Nat.add d0 ds) n) _ ((A, cons n ρ) :: (A, cons (n + 1) ρ) :: mapI ρ Γ) :=
            weaken ihn (fun x mx => (mem_cons' mx).elim (fun e => e ▸ .head _) (fun mx' => .tail _ (.tail _ mx')))
          have right : Der (om ds 0) rs ((dual A, cons n ρ) :: (A, cons (n + 1) ρ) :: mapI ρ Γ) :=
            transport (DS (cons n ρ)) _ (fun x mx => (mem_cons' mx).elim
              (fun e => ⟨(A, cons (n + 1) ρ), .tail _ (.head _), by rw [e]; exact eqv_succ A n ρ⟩)
              (fun mx' => (mem_cons' mx').elim
                (fun e => ⟨(dual A, cons n ρ), .head _, by rw [e]; exact eqv_refl _ _⟩)
                (fun mx'' => match covers_sh n ρ Γ x mx'' with
                  | ⟨x', hx', he⟩ => ⟨x', .tail _ (.tail _ hx'), he⟩)))
          have hlt : Lt (om ds 0) (om (Nat.add d0 ds) (n + 1)) :=
            (Nat.lt_or_ge ds (Nat.add d0 ds)).elim
              (fun hl => lt_trans _ _ _ (om_lt_d 0 hl) (om_lt_n (Nat.succ_pos n) _))
              (fun hg => by
                have e : ds = Nat.add d0 ds := Nat.le_antisymm (max_le_r _ _) hg
                rw [← e]; exact om_lt_n (Nat.succ_pos n) ds)
          exact .cut A (cons n ρ) _ _ hRA left (rank_mono right hRs) (om_lt_n (Nat.lt_succ_self n) _) hlt
      exact .all A ρ (fun n => om (Nat.add d0 ds) n) (mem_mapI ρ _ m) chain (fun n => om_lt_succ _ n)

/-- Gentzen: Peano arithmetic is consistent -/
theorem pa_consistent : ¬ PD [.eq .zero (.succ .zero)] := fun p =>
  match embed p with
  | ⟨d, r, D⟩ => consistent (om d 0) r (fun _ => 0) (D (fun _ => 0))

/-- the ordinal bound: every PA-derivable sequent has cut-free Z∞-derivations
  whose heights are the notations tw r (ω·d), below ε₀ -/
theorem pa_cutfree {Γ : List Fm} (p : PD Γ) : ∃ d r, ∀ ρ, Der (tw r (om d 0)) 0 (mapI ρ Γ) :=
  match embed p with
  | ⟨d, r, D⟩ => ⟨d, r, fun ρ => cut_elim r (D ρ)⟩

theorem nf_om : (d n : Nat) → NF (om d n)
  | 0, 0 => trivial
  | 0, _ + 1 => ⟨trivial, trivial, trivial⟩
  | _ + 1, 0 => ⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩
  | _ + 1, _ + 1 => ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial⟩, (rfl : cmp ON.zero one = .lt)⟩

theorem nf_tw : (r : Nat) → (α : ON) → NF α → NF (tw r α)
  | 0, _, h => h
  | r + 1, α, h => nf_tw r (w α) ⟨h, trivial, trivial⟩

end PAE

end Found

#print axioms Found.PAE.transport
#print axioms Found.PAE.embed
#print axioms Found.PAE.pa_consistent
#print axioms Found.PAE.pa_cutfree
#print axioms Found.PAE.nf_tw
#print axioms Found.PAE.ev_subT
#print axioms Found.PAE.ev_shift
#print axioms Found.PAE.ev_upS
#print axioms Found.PAE.trueAt_sub
#print axioms Found.PAE.subT_var
#print axioms Found.PAE.subT_ext
#print axioms Found.PAE.upS_ext
#print axioms Found.PAE.subF_ext
#print axioms Found.PAE.upS_var
#print axioms Found.PAE.subF_var
#print axioms Found.PAE.eqv_refl
#print axioms Found.PAE.eqv_symm
#print axioms Found.PAE.eqv_sub
#print axioms Found.PAE.eqv_dual
#print axioms Found.PAE.eqv_true
#print axioms Found.PAE.covers_cons
#print axioms Found.PAE.mem_of_eq
#print axioms Found.PAE.eqv_and_inv
#print axioms Found.PAE.eqv_or_inv
#print axioms Found.PAE.eqv_all_inv
#print axioms Found.PAE.eqv_ex_inv
#print axioms Found.PAE.fin_lt
#print axioms Found.PAE.om_lt_n
#print axioms Found.PAE.om_lt_succ
#print axioms Found.PAE.om_lt_d
#print axioms Found.PAE.raise_om
#print axioms Found.PAE.rank_mono
#print axioms Found.PAE.mem_mapI
#print axioms Found.PAE.covers_sh
#print axioms Found.PAE.covers_id
#print axioms Found.PAE.covers_tail
#print axioms Found.PAE.eqv_inst
#print axioms Found.PAE.eqv_succ
#print axioms Found.PAE.max_le_l
#print axioms Found.PAE.max_le_r
#print axioms Found.PAE.nf_om
