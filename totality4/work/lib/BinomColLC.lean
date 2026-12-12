/-
  lib/BinomColLC.lean — T46 shared library (G1013): binomial columns are log-concave in n.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, images of binomial coefficients:
    col_step       y1 = x0 + x1, x1 y0 ≤ x0 y1 ⇒ x1 (y0 + y1) ≤ y1²
    col_lc_zero    C(n,0) C(n+2,0) ≤ C(n+1,0)²
    col_lc         C(n,k) C(n+2,k) ≤ C(n+1,k)²         (from LibBinomTP2)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BinomTP2

namespace LibBinomColLC
open DetChain LibRing YMChain LibBinomTP2

variable {R : Type} (K : CRing R) (O : ORing K)

theorem col_step (x0 x1 y0 y1 : R) (hy : y1 = K.add x0 x1) (h : O.le (K.mul x1 y0) (K.mul x0 y1)) :
    O.le (K.mul x1 (K.add y0 y1)) (K.mul y1 y1) := by
  have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.mul x1 y1))
  have e : K.add (K.mul x0 y1) (K.mul x1 y1) = K.mul (K.add x0 x1) y1 := by lib_ring
  rw [← hy] at e
  rw [show K.mul x1 (K.add y0 y1) = K.add (K.mul x1 y0) (K.mul x1 y1) by lib_ring, ← e]
  exact h2

include O in
theorem col_lc_zero (n : Nat) :
    O.le (K.mul (castN K (LibBinom.C n 0)) (castN K (LibBinom.C (n + 2) 0)))
      (K.mul (castN K (LibBinom.C (n + 1) 0)) (castN K (LibBinom.C (n + 1) 0))) := by
  rw [LibBinom.C_zero_right, LibBinom.C_zero_right, LibBinom.C_zero_right]
  exact O.le_refl _

theorem col_lc (h10 : K.one ≠ K.zero) (n k : Nat) :
    O.le (K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C (n + 2) k)))
      (K.mul (castN K (LibBinom.C (n + 1) k)) (castN K (LibBinom.C (n + 1) k))) := by
  cases k with
  | zero => exact col_lc_zero K O n
  | succ k =>
    have hy : castN K (LibBinom.C (n + 1) (k + 1)) = K.add (castN K (LibBinom.C n k)) (castN K (LibBinom.C n (k + 1))) := by
      show castN K (LibBinom.C n k + LibBinom.C n (k + 1)) = _
      rw [LibBinom.castN_add]
    have tp : O.le (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C (n + 1) k)))
        (K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C (n + 1) (k + 1)))) := by
      cases k with
      | zero => exact binom_tp2_zero K O n
      | succ j => exact binom_tp2 K O h10 n j
    show O.le (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C (n + 1) k + LibBinom.C (n + 1) (k + 1))))
      (K.mul (castN K (LibBinom.C (n + 1) (k + 1))) (castN K (LibBinom.C (n + 1) (k + 1))))
    rw [LibBinom.castN_add]
    exact col_step K O _ _ _ _ hy tp

end LibBinomColLC

#print axioms LibBinomColLC.col_step
#print axioms LibBinomColLC.col_lc_zero
#print axioms LibBinomColLC.col_lc
