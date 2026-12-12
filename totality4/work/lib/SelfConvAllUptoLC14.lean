/-
  lib/SelfConvAllUptoLC14.lean — T46 shared library (G1429): every weight r = m+1, n ≤ 14, binomial-normalized form.

    upto_lc   C(n+2m+2, 2m+1)² S_n S_(n+2) ≤ C(n+2m+1, 2m+1) C(n+2m+3, 2m+1) S_(n+1)²   (S = Sw m A, n ≤ 14)
  i.e. S_n / C(n+2r−1, 2r−1) is log-concave there. From LibSelfConvAllUpto14.upto and LibBinomLCForm.lc_binom (k = 2m+1).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SelfConvAllUpto14
import lib.BinomLCForm

namespace LibSelfConvAllUptoLC14
open DetChain LibRing YMChain LibSelfConvRw4

variable {R : Type} (K : CRing R) (O : ORing K)

theorem upto_lc (h10 : K.one ≠ K.zero) (m n : Nat) (hn : n ≤ 14) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k))
    (hi : LibDPFin.Inner K O A) :
    O.le (K.mul (K.mul (castN K (LibBinom.C (m + m + 1 + n + 1) (m + m + 1))) (castN K (LibBinom.C (m + m + 1 + n + 1) (m + m + 1))))
        (K.mul (Sw K m A n) (Sw K m A (n + 2))))
      (K.mul (K.mul (castN K (LibBinom.C (m + m + 1 + n) (m + m + 1))) (castN K (LibBinom.C (m + m + 1 + n + 2) (m + m + 1))))
        (K.mul (Sw K m A (n + 1)) (Sw K m A (n + 1)))) := by
  have h := LibSelfConvAllUpto14.upto K O h10 m n hn A h0 hi
  rw [LibRingZ.castN_mul' K, LibRingZ.castN_mul' K, show m + m + n + 2 = m + m + 1 + n + 1 by lib_nat,
    show m + m + n + 3 = m + m + 1 + n + 2 by lib_nat] at h
  exact LibBinomLCForm.lc_binom K O h10 (Sw K m A) (m + m) n h

end LibSelfConvAllUptoLC14

#print axioms LibSelfConvAllUptoLC14.upto_lc
