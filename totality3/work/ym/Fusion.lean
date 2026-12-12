/-
  ym/Fusion — T45, b1q step 2: SU(2) fusion multiplicities are nonnegative (Clebsch–Gordan), so bond moving keeps
  character coefficients nonnegative.

    cg j s t       the Clebsch–Gordan count, by the positive recursion cg(j+1, s+1, t) = cg(j, s, t) + δ_{t, s+j+2},
                   cg(0, s, t) = δ_{st}, cg(j+1, 0, t) = δ_{j+1, t}   (χ_{j+1}χ_{s+1} = χ_jχ_s + χ_{s+j+2})
    cg_rec         cg satisfies the character recurrence in j
    fusion         Σ_i (χ_j)_i P(i, s, t) = cg j s t
    triple         I(χ_j χ_s χ_t) = cg j s t ≥ 0
    coef_prod_nn   p = Σ a_j χ_j, q = Σ b_k χ_k with a, b ≥ 0  ⇒  every character coefficient I(p q χ_n) ≥ 0
  So the bond-moving half of the Migdal recursion (p ↦ p^m) preserves positive type in every dimension.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.MigdalStrong

namespace Fusion

open YMChain SU2Haar SU2Char

/-- Clebsch–Gordan count. -/
def cg : Nat → Nat → Nat → Nat
  | 0, s, t => dl s t
  | j + 1, 0, t => dl (j + 1) t
  | j + 1, s + 1, t => cg j s t + dl (s + j + 2) t

/-- **The character recurrence for cg.** -/
theorem cg_rec (j : Nat) : ∀ s t, (cg (j + 2) 0 t + cg j 0 t = cg (j + 1) 1 t) ∧
    cg (j + 2) (s + 1) t + cg j (s + 1) t = cg (j + 1) s t + cg (j + 1) (s + 2) t := by
  intro s t
  constructor
  · show dl (j + 2) t + cg j 0 t = cg j 0 t + dl (0 + j + 2) t
    have e : 0 + j + 2 = j + 2 := by lib_nat
    rw [e]
    cases j with
    | zero => exact Nat.add_comm _ _
    | succ j => exact Nat.add_comm _ _
  · show (cg (j + 1) s t + dl (s + (j + 1) + 2) t) + cg j (s + 1) t = cg (j + 1) s t + (cg j (s + 1) t + dl (s + 1 + j + 2) t)
    have e : s + (j + 1) + 2 = s + 1 + j + 2 := by lib_nat
    rw [e]; lib_nat

/-- **cg vanishes beyond the top of the Clebsch–Gordan range:** cg j s t = 0 for t > j + s. -/
theorem cg_top : ∀ j s t, j + s < t → cg j s t = 0
  | 0, s, t, h => SU2Char.dl_lt s t (by rw [Nat.zero_add] at h; exact h)
  | j + 1, 0, t, h => SU2Char.dl_lt (j + 1) t h
  | j + 1, s + 1, t, h => by
    show cg j s t + dl (s + j + 2) t = 0
    have e : j + 1 + (s + 1) = j + s + 2 := by lib_nat
    rw [e] at h
    have h1 : j + s < t := Nat.lt_trans (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) h
    have e2 : s + j + 2 = j + s + 2 := by lib_nat
    rw [cg_top j s t h1, e2, SU2Char.dl_lt _ t h]

theorem dl_le_one : ∀ s t, dl s t ≤ 1
  | 0, 0 => Nat.le_refl 1
  | 0, _ + 1 => Nat.zero_le 1
  | _ + 1, 0 => Nat.zero_le 1
  | s + 1, t + 1 => dl_le_one s t

theorem dl_ne : ∀ s t, s ≠ t → dl s t = 0
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | s + 1, t + 1, h => dl_ne s t (fun e => h (by rw [e]))

/-- **Multiplicity at most one.** -/
theorem cg_le_one : ∀ j s t, cg j s t ≤ 1
  | 0, s, t => dl_le_one s t
  | j + 1, 0, t => dl_le_one (j + 1) t
  | j + 1, s + 1, t => by
    show cg j s t + dl (s + j + 2) t ≤ 1
    by_cases e : s + j + 2 = t
    · have h : j + s < t := by
        rw [← e]
        have e3 : s + j + 2 = j + s + 1 + 1 := by lib_nat
        rw [e3]; exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
      rw [cg_top j s t h, Nat.zero_add]; exact dl_le_one _ _
    · rw [dl_ne _ _ e, Nat.add_zero]; exact cg_le_one j s t

variable {R : Type} (K : DetChain.CRing R)

theorem dot_succ (f : Nat → R) : ∀ (m : Nat) (p : List R), dot K (m + 1) p f = dot K m p (fun i => f (i + 1))
  | _, [] => rfl
  | m, c :: p => by
    show K.add (K.mul c (f (m + 1))) (dot K (m + 1 + 1) p f) = K.add (K.mul c (f (m + 1))) (dot K (m + 1) p _)
    rw [dot_succ f (m + 1) p]

/-- `N j s t = Σ_i (χ_j)_i P(i, s, t)` -/
def N (j s t : Nat) : R := dot K 0 (chiC K j) (fun i => cN K (P i s t))

theorem N_rec (j s t : Nat) :
    (K.add (N K (j + 2) 0 t) (N K j 0 t) = N K (j + 1) 1 t) ∧
    K.add (N K (j + 2) (s + 1) t) (N K j (s + 1) t) = K.add (N K (j + 1) s t) (N K (j + 1) (s + 2) t) := by
  have base : ∀ s', N K (j + 2) s' t = K.add (dot K 0 (chiC K (j + 1)) (fun i => cN K (P (i + 1) s' t)))
      (K.mul (K.neg K.one) (N K j s' t)) := by
    intro s'
    show dot K 0 (addL K (K.zero :: chiC K (j + 1)) (smulL K (K.neg K.one) (chiC K j))) _ = _
    rw [dot_addL, dot_shift, dot_smulL, dot_succ]
    rfl
  constructor
  · rw [base 0]
    have e : dot K 0 (chiC K (j + 1)) (fun i => cN K (P (i + 1) 0 t)) = N K (j + 1) 1 t := rfl
    rw [e]; lib_ring
  · rw [base (s + 1)]
    have e : dot K 0 (chiC K (j + 1)) (fun i => cN K (P (i + 1) (s + 1) t))
        = K.add (N K (j + 1) s t) (N K (j + 1) (s + 2) t) := by
      show dot K 0 (chiC K (j + 1)) (fun i => cN K (P i s t + P i (s + 2) t)) = _
      rw [dot_ext K _ _ (fun i => cN_add K _ _) 0 _, dot_fadd]
      rfl
    rw [e]; lib_ring

/-- **Fusion:** Σ_i (χ_j)_i P(i, s, t) = cg j s t. -/
theorem fusion : ∀ j s t, N K j s t = cN K (cg j s t)
  | 0, s, t => by
    show K.add (K.mul K.one (cN K (P 0 s t))) K.zero = _
    rw [DetChain.add_zero', K.one_mul]; rfl
  | 1, s, t => by
    show K.add (K.mul K.zero _) (K.add (K.mul K.one (cN K (P 1 s t))) K.zero) = cN K (cg 1 s t)
    rw [K.mul_comm K.zero, DetChain.mul_zero, K.zero_add, DetChain.add_zero', K.one_mul]
    cases s with
    | zero => rfl
    | succ s =>
      show cN K (dl s t + dl (s + 2) t) = cN K (dl s t + dl (s + 0 + 2) t)
      rfl
  | j + 2, s, t => by
    cases s with
    | zero =>
      have r := (N_rec K j 0 t).1
      have c := (cg_rec j 0 t).1
      rw [fusion (j + 1) 1 t, fusion j 0 t] at r
      -- N(j+2,0,t) = cg(j+1,1,t) − cg(j,0,t)
      have : N K (j + 2) 0 t = K.add (cN K (cg (j + 1) 1 t)) (K.neg (cN K (cg j 0 t))) := by
        rw [← r]; lib_ring
      rw [this, ← c, cN_add]; lib_ring
    | succ s =>
      have r := (N_rec K j s t).2
      have c := (cg_rec j s t).2
      rw [fusion (j + 1) s t, fusion (j + 1) (s + 2) t, fusion j (s + 1) t] at r
      have : N K (j + 2) (s + 1) t = K.add (K.add (cN K (cg (j + 1) s t)) (cN K (cg (j + 1) (s + 2) t)))
          (K.neg (cN K (cg j (s + 1) t))) := by
        rw [← r]; lib_ring
      rw [this, ← cN_add, ← c, cN_add]; lib_ring

/-- **I(χ_j χ_s χ_t) = cg j s t.** -/
theorem triple (j s t : Nat) :
    I K (mulL K (mulL K (chiC K j) (chiC K s)) (chiC K t)) = cN K (cg j s t) := by
  rw [I_mul_dot, dot_mulL]
  rw [dot_ext K _ (fun i => cN K (P i s t)) (fun i => by
    rw [dot_ext K _ (fun l => cN K (P l t 0)) (fun l => by rw [walk_chi K 0 t l, P_symm]) i (chiC K s),
      walk_chi K t s i, P_symm]) 0 (chiC K j)]
  exact fusion K j s t

/-- **Positive type is preserved by products.** -/
theorem coef_prod_nn (O : ORing K) (h1 : O.le K.zero K.one) (a b : List R)
    (ha : ∀ x, memL x a → O.le K.zero x) (hb : ∀ x, memL x b → O.le K.zero x) (n : Nat) :
    O.le K.zero (I K (mulL K (mulL K (comboK K 0 a) (comboK K 0 b)) (chiC K n))) := by
  rw [I_mul_dot, dot_mulL, dot_combo]
  -- Σ_j a_j Σ_i (χ_j)_i dot i (q χ_n) μ0; inner: Σ_k b_k N(j?..) — use: dot i (mulL B χ_n) μ0 = Σ_k b_k P(i, ...)
  have inner : ∀ i, dot K i (comboK K 0 b) (fun l => dot K l (chiC K n) (fun j => cN K (P j 0 0)))
      = dot K 0 b (fun k => cN K (P i k n)) := by
    intro i
    rw [dot_combo]
    -- dot 0 b (fun k => dot i (chiC k) (fun l => dot l (chiC n) μ0))
    refine dot_ext K _ _ (fun k => ?_) 0 b
    rw [dot_ext K _ (fun l => cN K (P l n 0)) (fun l => by rw [walk_chi K 0 n l, P_symm]) i (chiC K k),
      walk_chi K n k i, P_symm]
  have step : ∀ j, dot K 0 (chiC K j) (fun i => dot K i (comboK K 0 b) (fun l => dot K l (chiC K n) (fun j => cN K (P j 0 0))))
      = dot K 0 b (fun k => cN K (cg j k n)) := by
    intro j
    rw [dot_ext K _ _ inner 0 (chiC K j), dot_swap]
    exact dot_ext K _ _ (fun k => fusion K j k n) 0 b
  rw [dot_ext K _ _ step 0 a]
  -- double sum of nonnegatives
  have nn : ∀ (m : Nat) (l : List R) (f : Nat → R), (∀ x, memL x l → O.le K.zero x) → (∀ i, O.le K.zero (f i)) →
      O.le K.zero (dot K m l f) := by
    intro m l f hl hf
    induction l generalizing m with
    | nil => exact O.le_refl _
    | cons c l ih =>
      have := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (hl c (Or.inl rfl)) (hf m)) (ih (m + 1) (fun x hx => hl x (Or.inr hx)))
      rw [K.zero_add] at this; exact this
  exact nn 0 a _ ha (fun j => nn 0 b _ hb (fun k => SU2CharExp.cN_nn K O h1 _))

end Fusion

#print axioms Fusion.cg_rec
#print axioms Fusion.fusion
#print axioms Fusion.triple
#print axioms Fusion.coef_prod_nn
#print axioms Fusion.cg_top
#print axioms Fusion.cg_le_one
