/-
  lib/G61R2LC.lean — T46 shared library (G1429): G61 r = 2 in binomial-normalized form.

    g61_r2_lc   C(n+4,3)² S_n S_(n+2) ≤ C(n+3,3) C(n+5,3) S_(n+1)²   (S = X ⋆ X, X_k = (k+1) A_k; S_n / C(n+3,3) log-concave)
  From LibG61R2Main.g61_r2 and LibBinomLCForm.lc_binom (k = 3). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R2Main
import lib.BinomLCForm

namespace LibG61R2LC
open DetChain LibRing YMChain LibG61R2Main

variable {R : Type} (K : CRing R)

theorem g61_r2_lc (O : ORing K) (h10 : K.one ≠ K.zero) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (n : Nat) :
    O.le (K.mul (K.mul (castN K (LibBinom.C (2 + 1 + n + 1) 3)) (castN K (LibBinom.C (2 + 1 + n + 1) 3))) (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (castN K (LibBinom.C (2 + 1 + n) 3)) (castN K (LibBinom.C (2 + 1 + n + 2) 3))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) := by
  have h := g61_r2 K O h10 A h0 hi n
  rw [show n + 4 = 2 + 1 + n + 1 by lib_nat, show n + 5 = 2 + 1 + n + 2 by lib_nat] at h
  exact LibBinomLCForm.lc_binom K O h10 (S K A) 2 n h

end LibG61R2LC

#print axioms LibG61R2LC.g61_r2_lc
