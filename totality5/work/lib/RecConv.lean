/-
  lib/RecConv.lean — T46 shared library, cycle 818 (G778): converse of the GL_n recursion (a sequence satisfying the recursion = Dirichlet coefficients).

    rec_conv   b₀ = 1, for all 1 ≤ k ≤ N, Σ_{i+j=k} (−1)^i c_i(M) b_j = 0  ⇒  b_k = [X^k] det(I − X·ιM)⁻¹  (k ≤ N)
  Lean 4 core only, no axioms.
-/
import lib.EllSym2Global

namespace LibRecConv
open DetChain LibRing LibNewton LibCvAlg LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

/-- **Satisfying the recursion ⇒ Dirichlet coefficients.** -/
theorem rec_conv (N n : Nat) (M : Nat → Nat → R) (b : Nat → R) (h0 : b 0 = K.one)
    (hk : ∀ k, 1 ≤ k → k ≤ N → cv K (fun j => K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) b k = K.zero) :
    ∀ k, k ≤ N → b k = coeff K N (tinv K N (Dm K N n M)) k :=
  rec_unique K N n M b (fun k hkN => by
    cases k with
    | zero =>
      show K.mul (K.mul K.one (LibCharPolyC.c K 0 n M)) (b 0) = K.one
      rw [LibCharPolyC.c0, h0]; lib_ring
    | succ k => exact hk (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hkN)

end LibRecConv

#print axioms LibRecConv.rec_conv
