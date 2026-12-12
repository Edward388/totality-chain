/-
  lib/G61R2Cor.lean — T46 shared library (G1374k): corollaries of G61R2Main.

    g61_r2_pos     A > 0 with A_k A_(k+2) ≤ A_(k+1)²  ⇒  (n+2)(n+4) S_n S_(n+2) ≤ (n+1)(n+5) S_(n+1)²
    g61_r2_binom   same hypotheses (Inner form) ⇒ C(n+4,3)² S_n S_(n+2) ≤ C(n+3,3) C(n+5,3) S_(n+1)²   (36 × these, division free)
  (S = X ⋆ X, X_k = (k+1) A_k: S_n / C(n+3,3) is log-concave.) Lean 4 core only, proofs by hand, no axioms.
-/
import lib.G61R2Main

namespace LibG61R2Cor
open DetChain LibRing YMChain LibPascalLC LibG61R2Main

variable {R : Type} (K : CRing R) (O : ORing K)

theorem g61_r2_pos (h10 : K.one ≠ K.zero) (A : Nat → R) (ha : ∀ k, Pos K O (A k))
    (hla : ∀ k, O.le (K.mul (A k) (A (k + 2))) (K.mul (A (k + 1)) (A (k + 1)))) (n : Nat) :
    O.le (K.mul (K.mul (castN K (n + 2)) (castN K (n + 4))) (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (castN K (n + 1)) (castN K (n + 5))) (K.mul (S K A (n + 1)) (S K A (n + 1)))) :=
  g61_r2 K O h10 A (fun k => (ha k).1) (fun x t w => LibLCSpread.lc_inner K O A ha hla x t w) n

/-- 36 · C(n+3,3) C(n+5,3) = (n+1)(n+2)(n+3)²(n+4)(n+5), 36 · C(n+4,3)² = (n+2)²(n+3)²(n+4)²: multiply g61_r2 by (n+2)(n+3)²(n+4) ≥ 0. -/
theorem g61_r2_binom (h10 : K.one ≠ K.zero) (A : Nat → R) (h0 : ∀ k, O.le K.zero (A k)) (hi : LibDPFin.Inner K O A) (n : Nat) :
    O.le (K.mul (K.mul (K.mul (K.mul (castN K (n + 2)) (castN K (n + 3))) (castN K (n + 4))) (K.mul (K.mul (castN K (n + 2)) (castN K (n + 3))) (castN K (n + 4))))
        (K.mul (S K A n) (S K A (n + 2))))
      (K.mul (K.mul (K.mul (K.mul (castN K (n + 1)) (castN K (n + 2))) (castN K (n + 3))) (K.mul (K.mul (castN K (n + 3)) (castN K (n + 4))) (castN K (n + 5))))
        (K.mul (S K A (n + 1)) (S K A (n + 1)))) := by
  have h := g61_r2 K O h10 A h0 hi n
  have c := LibLCHeat.castN_nonneg K O
  have m := O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c (n + 2)) (O.mul_nonneg _ _ (c (n + 3)) (c (n + 3)))) (c (n + 4)))
  exact congr_le K O (by lib_ring) (by lib_ring) m

end LibG61R2Cor

#print axioms LibG61R2Cor.g61_r2_pos
#print axioms LibG61R2Cor.g61_r2_binom
