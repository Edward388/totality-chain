/-
  lib/LDLDef.lean — T46 shared library: definiteness from an LDLᵀ certificate (agent3 T45C-g1, strict positivity of
  Gram forms). Over an ordered commutative ring: if M = L D Lᵀ with every D_k nonzero and nonnegative, and L is
  lower triangular (L_ik = 0 for i < k) with L_kk² ≠ 0, then cᵀ M c = 0 forces c_k = 0 for every k < n.
    ns_zero_parts     a sum of nonnegative terms that is 0 has every term 0
    pos_sq_zero       0 ≤ D, D ≠ 0, D·y² = 0 ⇒ y = 0
    tri_back          Σ_(i<n) c_i L_ik = 0 for all k < n, L lower triangular with L_kk² ≠ 0 ⇒ c_k = 0 (k < n)
    qf_definite       cᵀ M c = 0 ⇒ ∀ k < n, c_k = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LDLForm

namespace LibLDLDef
open DetChain LibRing YMChain LibLDLForm

variable {R : Type} (K : CRing R) (O : ORing K)

theorem le_zero_eq (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (h : K.add a b = K.zero) : b = K.zero := by
  have h1 : O.le b K.zero := by
    have := O.add_le_add _ _ _ _ ha (O.le_refl b)
    have e1 : K.add K.zero b = b := by lib_ring
    rw [e1, h] at this; exact this
  exact O.le_antisymm _ _ h1 hb

theorem ns_zero_parts (f : Nat → R) : ∀ m, (∀ k, k < m → O.le K.zero (f k)) → ns K f m = K.zero →
    ∀ k, k < m → f k = K.zero
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, hf, h0, k, hk => by
    have hs := ns_nonneg K O f m (fun j hj => hf j (Nat.lt_succ_of_lt hj))
    have hm : f m = K.zero := le_zero_eq K O _ _ hs (hf m (Nat.lt_succ_self m)) h0
    have hrest : ns K f m = K.zero := by
      have e : K.add (ns K f m) (f m) = K.zero := h0
      rw [hm] at e
      have e2 : K.add (ns K f m) K.zero = ns K f m := by lib_ring
      rw [e2] at e; exact e
    cases Nat.lt_or_ge k m with
    | inl hlt => exact ns_zero_parts f m (fun j hj => hf j (Nat.lt_succ_of_lt hj)) hrest k hlt
    | inr hge =>
      have : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
      rw [this]; exact hm

variable (hdec : ∀ x : R, x = K.zero ∨ x ≠ K.zero)

include O hdec in
theorem sq_zero (y : R) (h : K.mul y y = K.zero) : y = K.zero := by
  cases hdec y with
  | inl e => exact e
  | inr ne =>
    cases O.le_total K.zero y with
    | inl hy => exact absurd (O.pos_mul_eq_zero _ _ hy ne h) ne
    | inr hy =>
      have h' : O.le K.zero (K.neg y) := by
        have := O.add_le_add _ _ _ _ hy (O.le_refl (K.neg y))
        have e1 : K.add K.zero (K.neg y) = K.neg y := by lib_ring
        have e2 : K.add y (K.neg y) = K.zero := by lib_ring
        rw [e1, e2] at this; exact this
      have ne' : K.neg y ≠ K.zero := fun e => ne (by
        have : y = K.neg (K.neg y) := by lib_ring
        rw [this, e]; lib_ring)
      have h2 : K.mul (K.neg y) (K.neg y) = K.zero := by
        have : K.mul (K.neg y) (K.neg y) = K.mul y y := by lib_ring
        rw [this, h]
      exact absurd (O.pos_mul_eq_zero _ _ h' ne' h2) ne'

include O hdec in
theorem pos_sq_zero (D y : R) (hD : O.le K.zero D) (hD0 : D ≠ K.zero) (h : K.mul D (K.mul y y) = K.zero) : y = K.zero :=
  sq_zero K O hdec y (O.pos_mul_eq_zero _ _ hD hD0 h)

theorem ns_single (f : Nat → R) (k : Nat) : ∀ m, k < m → (∀ i, i < m → i ≠ k → f i = K.zero) → ns K f m = f k
  | 0, hk, _ => absurd hk (Nat.not_lt_zero k)
  | m + 1, hk, h => by
    show K.add (ns K f m) (f m) = f k
    cases Nat.lt_or_ge k m with
    | inl hlt =>
      have hm : f m = K.zero := h m (Nat.lt_succ_self m) (fun e => absurd (e ▸ hlt) (Nat.lt_irrefl m))
      rw [ns_single f k m hlt (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne), hm]; lib_ring
    | inr hge =>
      have hkm : k = m := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
      have z : ns K f m = K.zero := by
        have g : ∀ m', m' ≤ m → ns K f m' = K.zero := by
          intro m' hm'
          induction m' with
          | zero => rfl
          | succ m' ih =>
            show K.add (ns K f m') (f m') = K.zero
            rw [ih (Nat.le_of_succ_le hm'), h m' (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m') hm'))
              (fun e => by rw [e, hkm] at hm'; exact Nat.not_succ_le_self m hm')]
            lib_ring
        exact g m (Nat.le_refl m)
      rw [z, hkm]; lib_ring

include O in
/-- **back substitution**: a lower-triangular system with invertible-square diagonal has only the zero solution. -/
theorem tri_back (n : Nat) (L : Nat → Nat → R) (c : Nat → R) (hlow : ∀ i k, i < k → k < n → L i k = K.zero)
    (hdiag : ∀ k, k < n → K.mul (L k k) (L k k) ≠ K.zero)
    (hy : ∀ k, k < n → ns K (fun i => K.mul (c i) (L i k)) n = K.zero) : ∀ k, k < n → c k = K.zero := by
  have main : ∀ t k, k < n → n ≤ k + t → c k = K.zero := by
    intro t
    induction t with
    | zero => intro k hk h; exact absurd (Nat.lt_of_lt_of_le hk h) (Nat.lt_irrefl k)
    | succ t ih =>
      intro k hk h
      have e := hy k hk
      rw [ns_single K _ k n hk (fun i hi hne => by
        cases Nat.lt_or_ge i k with
        | inl hlt => show K.mul (c i) (L i k) = K.zero; rw [hlow i k hlt hk]; lib_ring
        | inr hge =>
          have hgt : k < i := Nat.lt_of_le_of_ne hge (fun e => hne e.symm)
          have : c i = K.zero := ih i hi (Nat.le_trans h (by
            show k + (t + 1) ≤ i + t
            rw [Nat.add_comm t 1, ← Nat.add_assoc]; exact Nat.add_le_add_right hgt t))
          show K.mul (c i) (L i k) = K.zero; rw [this]; lib_ring)] at e
      have e2 : K.mul (K.mul (L k k) (L k k)) (c k) = K.zero := by
        have : K.mul (K.mul (L k k) (L k k)) (c k) = K.mul (L k k) (K.mul (c k) (L k k)) := by lib_ring
        rw [this, e]; lib_ring
      exact O.pos_mul_eq_zero _ _ (sq_nn K O _) (hdiag k hk) e2
  intro k hk
  exact main n k hk (Nat.le_add_left n k)

include O hdec in
/-- **an LDLᵀ certificate with positive pivots and triangular L makes the form definite.** -/
theorem qf_definite (n : Nat) (M L : Nat → Nat → R) (D : Nat → R)
    (hM : ∀ i j, i < n → j < n → M i j = ns K (fun k => K.mul (L i k) (K.mul (D k) (L j k))) n)
    (hD : ∀ k, k < n → O.le K.zero (D k)) (hD0 : ∀ k, k < n → D k ≠ K.zero)
    (hlow : ∀ i k, i < k → k < n → L i k = K.zero) (hdiag : ∀ k, k < n → K.mul (L k k) (L k k) ≠ K.zero)
    (c : Nat → R) (h0 : qf K n M c = K.zero) : ∀ k, k < n → c k = K.zero := by
  rw [qf_ldl K n M L D hM c] at h0
  have parts := ns_zero_parts K O _ n (fun k hk => O.mul_nonneg _ _ (hD k hk) (sq_nn K O _)) h0
  exact tri_back K O n L c hlow hdiag (fun k hk => pos_sq_zero K O hdec (D k) _ (hD k hk) (hD0 k hk) (parts k hk))

end LibLDLDef

#print axioms LibLDLDef.le_zero_eq
#print axioms LibLDLDef.ns_zero_parts
#print axioms LibLDLDef.sq_zero
#print axioms LibLDLDef.pos_sq_zero
#print axioms LibLDLDef.ns_single
#print axioms LibLDLDef.tri_back
#print axioms LibLDLDef.qf_definite
