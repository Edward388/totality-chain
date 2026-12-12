/-
  lib/BinomTP2.lean — T46 shared library (G1012): the binomial matrix is TP2 on adjacent rows.

  Ordered commutative ring (YMChain.ORing) with 1 ≠ 0, images of binomial coefficients:
    binom_tp2_zero   (no 1 ≠ 0 needed) C(n,1) C(n+1,0) ≤ C(n,0) C(n+1,1)
    binom_tp2        C(n,k+2) C(n+1,k+1) ≤ C(n,k+1) C(n+1,k+2)
  (RHS − LHS = C(n,k+1)² − C(n,k) C(n,k+2) ≥ 0 by LCBinom.binom_lc.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LCBinom

namespace LibBinomTP2
open DetChain LibRing YMChain LibLCHeat LibLCBinom

variable {R : Type} (K : CRing R) (O : ORing K)

include O in
theorem binom_tp2_zero (n : Nat) :
    O.le (K.mul (castN K (LibBinom.C n 1)) (castN K (LibBinom.C (n + 1) 0)))
      (K.mul (castN K (LibBinom.C n 0)) (castN K (LibBinom.C (n + 1) 1))) := by
  have h0 := O.add_le_add _ _ _ _ (zero_le_one K O) (O.le_refl (castN K (LibBinom.C n 1)))
  rw [show LibBinom.C (n + 1) 1 = LibBinom.C n 0 + LibBinom.C n 1 from rfl, LibBinom.castN_add,
    LibBinom.C_zero_right, LibBinom.C_zero_right]
  rw [show K.add K.zero (castN K (LibBinom.C n 1)) = K.mul (castN K (LibBinom.C n 1)) (castN K 1) by
      show K.add K.zero (castN K (LibBinom.C n 1)) = K.mul (castN K (LibBinom.C n 1)) (K.add K.one K.zero); lib_ring,
    show K.add K.one (castN K (LibBinom.C n 1)) = K.mul (castN K 1) (K.add (castN K 1) (castN K (LibBinom.C n 1))) by
      show K.add K.one (castN K (LibBinom.C n 1)) = K.mul (K.add K.one K.zero) (K.add (K.add K.one K.zero) (castN K (LibBinom.C n 1))); lib_ring] at h0
  exact h0

theorem binom_tp2 (h10 : K.one ≠ K.zero) (n k : Nat) :
    O.le (K.mul (castN K (LibBinom.C n (k + 2))) (castN K (LibBinom.C (n + 1) (k + 1))))
      (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C (n + 1) (k + 2)))) := by
  have h := O.add_le_add _ _ _ _ (binom_lc K O h10 n k)
    (O.le_refl (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C n (k + 2)))))
  rw [show LibBinom.C (n + 1) (k + 1) = LibBinom.C n k + LibBinom.C n (k + 1) from rfl,
    show LibBinom.C (n + 1) (k + 2) = LibBinom.C n (k + 1) + LibBinom.C n (k + 2) from rfl,
    LibBinom.castN_add, LibBinom.castN_add]
  rw [show K.add (K.mul (castN K (LibBinom.C n k)) (castN K (LibBinom.C n (k + 2))))
        (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C n (k + 2))))
      = K.mul (castN K (LibBinom.C n (k + 2))) (K.add (castN K (LibBinom.C n k)) (castN K (LibBinom.C n (k + 1)))) by lib_ring,
    show K.add (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C n (k + 1))))
        (K.mul (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C n (k + 2))))
      = K.mul (castN K (LibBinom.C n (k + 1))) (K.add (castN K (LibBinom.C n (k + 1))) (castN K (LibBinom.C n (k + 2)))) by lib_ring] at h
  exact h

end LibBinomTP2

#print axioms LibBinomTP2.binom_tp2_zero
#print axioms LibBinomTP2.binom_tp2
