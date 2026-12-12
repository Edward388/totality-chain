/-
  lib/AntiDiagLC.lean — T46 shared library: antidiagonal products of a nonnegative log-concave sequence.

  A_k ≥ 0 with A_k A_(k+2) ≤ A_(k+1)², g(i, j) = A_i A_j (antidiagonal i + j = n):
    ad_vert   (A_i A_j)(A_i A_(j+2)) ≤ (A_i A_(j+1))²                 (same i, sums n, n+2 against n+1)
    ad_diag   (A_i A_(j+2))(A_(i+2) A_j) ≤ (A_(i+1) A_(j+1))²         (shifted i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCSpread
import lib.PascalLC

namespace LibAntiDiagLC
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

theorem ad_vert (A : Nat → R) (hpos : ∀ k, O.le K.zero (A k)) (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (i j : Nat) :
    O.le (K.mul (K.mul (A i) (A j)) (K.mul (A i) (A (j + 2)))) (K.mul (K.mul (A i) (A (j + 1))) (K.mul (A i) (A (j + 1)))) := by
  have h := O.mul_le_mul_right _ _ _ (hlc j) (O.mul_nonneg _ _ (hpos i) (hpos i))
  exact congr_le K O (by lib_ring) (by lib_ring) h

theorem ad_diag (A : Nat → R) (hpos : ∀ k, O.le K.zero (A k)) (hlc : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1))))
    (i j : Nat) :
    O.le (K.mul (K.mul (A i) (A (j + 2))) (K.mul (A (i + 2)) (A j)))
      (K.mul (K.mul (A (i + 1)) (A (j + 1))) (K.mul (A (i + 1)) (A (j + 1)))) := by
  have h := LibLCSpread.mul_le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ (hpos i) (hpos (i + 2))) (hlc i)
    (O.mul_nonneg _ _ (hpos j) (hpos (j + 2))) (hlc j)
  exact congr_le K O (by lib_ring) (by lib_ring) h

end LibAntiDiagLC

#print axioms LibAntiDiagLC.ad_vert
#print axioms LibAntiDiagLC.ad_diag
