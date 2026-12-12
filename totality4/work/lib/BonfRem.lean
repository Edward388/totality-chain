/-
  lib/BonfRem.lean — T46 shared library (G1977, for agent3 T45 G56e-4b4c): size of the alternating binomial
  truncation error.  For 0 ≤ x ≤ 1 and every order k, with st (−x) n k = Σ_{i ≤ k} (−1)^i C(n,i) x^i:

    k even:  0 ≤ st(−x) n k − (1 − x)^n ≤ C(n, k+1)·x^{k+1}
    k odd :  0 ≤ (1 − x)^n − st(−x) n k ≤ C(n, k+1)·x^{k+1}

  (lib/Bonferroni and agent3 ym/BonfK give the signs; this file adds the size, which is the next term.)
  Proof: F n k = (−1)^{k+1}·((1−x)^n − st(−x) n k) satisfies F (n+1) (k+1) = F n (k+1) + x·F n k
  (LibBinomRem.rem_pascal at t = −x) and F (n+1) 0 = F n 0 + x(1−x)^n, so 0 ≤ F n k ≤ C(n,k+1) x^{k+1} by induction.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BinomRem

namespace LibBonfRem
open DetChain LibRing YMChain LibBinom LibBinomTruncK LibBinomRem

variable {R : Type} (K : CRing R)

def sg : Nat → R
  | 0 => K.one
  | k + 1 => K.neg (sg k)

/-- Signed error (−1)^{k+1}((1−x)^n − Σ_{i≤k} (−1)^i C(n,i) x^i). -/
def F (x : R) (n k : Nat) : R := K.mul (sg K (k + 1)) (rem K (K.neg x) n k)

theorem F_pascal (x : R) (n k : Nat) : F K x (n + 1) (k + 1) = K.add (F K x n (k + 1)) (K.mul x (F K x n k)) := by
  unfold F
  rw [rem_pascal K (K.neg x) n k]
  show K.mul (K.neg (sg K (k + 1))) _ = K.add (K.mul (K.neg (sg K (k + 1))) _) _
  lib_ring

theorem F_zero (x : R) (n : Nat) :
    F K x (n + 1) 0 = K.add (F K x n 0) (K.mul x (pw K (K.add K.one (K.neg x)) n)) := by
  unfold F
  rw [rem_zero K (K.neg x) n]
  show K.mul (K.neg K.one) _ = K.add (K.mul (K.neg K.one) _) _
  lib_ring

theorem F_n0 (x : R) (k : Nat) : F K x 0 k = K.zero := by
  unfold F rem
  rw [st_zero_n K (K.neg x) k]
  show K.mul _ (K.add K.one (K.neg K.one)) = K.zero
  lib_ring

theorem sg_even : ∀ j, sg K (2 * j) = K.one
  | 0 => rfl
  | j + 1 => by
    show K.neg (K.neg (sg K (2 * j))) = K.one
    rw [sg_even j]; lib_ring

theorem sg_odd (j : Nat) : sg K (2 * j + 1) = K.neg K.one := by
  show K.neg (sg K (2 * j)) = _
  rw [sg_even K j]

section Ord
variable (O : ORing K)

theorem pw_le_one (h1 : O.le K.zero K.one) (a : R) (ha0 : O.le K.zero a) (ha1 : O.le a K.one) :
    ∀ n, O.le (pw K a n) K.one
  | 0 => O.le_refl _
  | n + 1 => by
    have h := O.mul_le_mul_right _ _ _ (pw_le_one h1 a ha0 ha1 n) ha0
    have e : K.mul K.one a = a := by lib_ring
    rw [e] at h
    exact O.le_trans _ _ _ h ha1

/-- **Signed error bound.** 0 ≤ x ≤ 1 ⇒ 0 ≤ F x n k ≤ C(n,k+1)·x^{k+1}. -/
theorem F_bounds (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : ∀ n k,
    O.le K.zero (F K x n k) ∧ O.le (F K x n k) (K.mul (castN K (C n (k + 1))) (pw K x (k + 1)))
  | 0, k => by
    rw [F_n0 K x k, show C 0 (k + 1) = 0 from rfl]
    have e : K.mul (castN K 0) (pw K x (k + 1)) = K.zero := by show K.mul K.zero _ = K.zero; lib_ring
    rw [e]; exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, 0 => by
    have ih := F_bounds h1 x hx0 hx1 n 0
    have hy0 : O.le K.zero (K.add K.one (K.neg x)) := by
      have h := O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg x))
      have e : K.add x (K.neg x) = K.zero := by lib_ring
      rw [e] at h; exact h
    have hy1 : O.le (K.add K.one (K.neg x)) K.one := by
      have h := O.add_le_add _ _ _ _ (O.le_refl K.one) (O.add_le_add _ _ _ _ hx0 (O.le_refl (K.neg x)))
      have e1 : K.add K.one (K.add K.zero (K.neg x)) = K.add K.one (K.neg x) := by lib_ring
      have e2 : K.add K.one (K.add x (K.neg x)) = K.one := by lib_ring
      rw [e1, e2] at h; exact h
    have hP0 := LibChebPow.pw_nonneg K O _ hy0 n
    have hP1 := pw_le_one K O h1 _ hy0 hy1 n
    rw [F_zero K x n]
    refine ⟨LibBinomTruncK.add_nn K O _ _ ih.1 (O.mul_nonneg _ _ hx0 hP0), ?_⟩
    have a := O.add_le_add _ _ _ _ ih.2 (O.mul_le_mul_right _ _ _ hP1 hx0)
    have e : K.add (K.mul (castN K (C n 1)) (pw K x 1)) (K.mul K.one x)
        = K.mul (castN K (C (n + 1) 1)) (pw K x 1) := by
      rw [C_one n, C_one (n + 1)]
      show _ = K.mul (K.add K.one (castN K n)) (K.mul K.one x)
      show K.add (K.mul (castN K n) (K.mul K.one x)) _ = _
      lib_ring
    have e2 : K.mul (pw K (K.add K.one (K.neg x)) n) x = K.mul x (pw K (K.add K.one (K.neg x)) n) := K.mul_comm _ _
    rw [e, e2] at a; exact a
  | n + 1, k + 1 => by
    have i1 := F_bounds h1 x hx0 hx1 n (k + 1)
    have i0 := F_bounds h1 x hx0 hx1 n k
    rw [F_pascal K x n k]
    refine ⟨LibBinomTruncK.add_nn K O _ _ i1.1 (O.mul_nonneg _ _ hx0 i0.1), ?_⟩
    have a := O.add_le_add _ _ _ _ i1.2 (O.mul_le_mul_right _ _ _ i0.2 hx0)
    have e : K.add (K.mul (castN K (C n (k + 2))) (pw K x (k + 2))) (K.mul (K.mul (castN K (C n (k + 1))) (pw K x (k + 1))) x)
        = K.mul (castN K (C (n + 1) (k + 2))) (pw K x (k + 2)) := by
      rw [show C (n + 1) (k + 2) = C n (k + 1) + C n (k + 2) from rfl, castN_add K (C n (k + 1)) (C n (k + 2))]
      show K.add (K.mul _ (K.mul (pw K x (k + 1)) x)) _ = K.mul _ (K.mul (pw K x (k + 1)) x)
      lib_ring
    have e2 : K.mul (F K x n k) x = K.mul x (F K x n k) := K.mul_comm _ _
    rw [e, e2] at a; exact a

/-- **Even order.** 0 ≤ Σ_{i≤2j} (−1)^i C(n,i) x^i − (1−x)^n ≤ C(n,2j+1) x^{2j+1}. -/
theorem even_bounds (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (n j : Nat) :
    O.le K.zero (sub K (st K (K.neg x) n (2 * j)) (pw K (K.add K.one (K.neg x)) n)) ∧
    O.le (sub K (st K (K.neg x) n (2 * j)) (pw K (K.add K.one (K.neg x)) n))
      (K.mul (castN K (C n (2 * j + 1))) (pw K x (2 * j + 1))) := by
  have h := F_bounds K O h1 x hx0 hx1 n (2 * j)
  have e : F K x n (2 * j) = sub K (st K (K.neg x) n (2 * j)) (pw K (K.add K.one (K.neg x)) n) := by
    unfold F rem; rw [sg_odd K j]; unfold sub; lib_ring
  rw [e] at h; exact h

/-- **Odd order.** 0 ≤ (1−x)^n − Σ_{i≤2j+1} (−1)^i C(n,i) x^i ≤ C(n,2j+2) x^{2j+2}. -/
theorem odd_bounds (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (n j : Nat) :
    O.le K.zero (rem K (K.neg x) n (2 * j + 1)) ∧
    O.le (rem K (K.neg x) n (2 * j + 1)) (K.mul (castN K (C n (2 * j + 2))) (pw K x (2 * j + 2))) := by
  have h := F_bounds K O h1 x hx0 hx1 n (2 * j + 1)
  have e : F K x n (2 * j + 1) = rem K (K.neg x) n (2 * j + 1) := by
    unfold F; rw [show 2 * j + 1 + 1 = 2 * (j + 1) from rfl, sg_even K (j + 1)]; lib_ring
  rw [e] at h; exact h

end Ord

end LibBonfRem

#print axioms LibBonfRem.F_pascal
#print axioms LibBonfRem.F_zero
#print axioms LibBonfRem.F_n0
#print axioms LibBonfRem.sg_even
#print axioms LibBonfRem.sg_odd
#print axioms LibBonfRem.pw_le_one
#print axioms LibBonfRem.F_bounds
#print axioms LibBonfRem.even_bounds
#print axioms LibBonfRem.odd_bounds
