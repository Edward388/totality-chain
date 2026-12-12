/-
  lib/NarayanaLC.lean — T46 shared library (G1363): Narayana numbers are log-concave.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0. n · N(n, k+1) = C(n,k) C(n,k+1) (Narayana numbers up to the factor n):
    nar n k       C(n,k) C(n,k+1)  (image in the ring)
    nar_nonneg    nar n k ≥ 0
    nar_lc        nar n k · nar n (k+2) ≤ nar n (k+1)²
  (Pointwise product of two binomial rows, LibLCBinom.binom_lc, LibLCSpread.mul_le_mul2.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCBinom
import lib.LCSpread
import lib.PascalLC

namespace LibNarayanaLC
open DetChain LibRing YMChain LibLCBinom LibLCSpread LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def nar (n k : Nat) : R := K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C n (k + 1)))

theorem nar_nonneg (n k : Nat) : O.le K.zero (nar K n k) :=
  O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (LibLCHeat.castN_nonneg K O _)

/-- **Narayana numbers are log-concave.** -/
theorem nar_lc (h10 : K.one ≠ K.zero) (n k : Nat) :
    O.le (K.mul (nar K n k) (nar K n (k + 2))) (K.mul (nar K n (k + 1)) (nar K n (k + 1))) := by
  have c := fun j => LibLCHeat.castN_nonneg K O (LibBinom.C n j)
  have h := mul_le_mul2 K O _ _ _ _ (O.mul_nonneg _ _ (c k) (c (k + 2))) (binom_lc K O h10 n k)
    (O.mul_nonneg _ _ (c (k + 1)) (c (k + 1 + 2))) (binom_lc K O h10 n (k + 1))
  rw [show k + 1 + 2 = k + 2 + 1 by lib_nat, show k + 1 + 1 = k + 2 by lib_nat] at h
  unfold nar
  rw [show k + 1 + 1 = k + 2 by lib_nat]
  exact congr_le K O (by lib_ring) (by lib_ring) h

end LibNarayanaLC

#print axioms LibNarayanaLC.nar_nonneg
#print axioms LibNarayanaLC.nar_lc
