/-
  lib/HeckeGLn.lean — T46 shared library, cycle 816 (G774): general GL_n Hecke recursion (any n×n, any commutative ring).

    gln_rec   n + d ≥ 1, n + d ≤ N:  Σ_{j ≤ n} (−1)^j c_j(M) · a_{n+d−j} = 0      (a_k = [X^k] det(I − X·ιM)⁻¹)
  (sum form via DirConvPow.cv_as_sum; terms with j > n have c_j = 0.)
  Lean 4 core only, no axioms.
-/
import lib.HeckeGL34
import lib.DirConvPow

namespace LibHeckeGLn
open DetChain LibRing LibSum LibNewton LibTPoly LibTPInv LibTPDirichlet

variable {R : Type} (K : CRing R)

/-- **GL_n Hecke recursion.** -/
theorem gln_rec (N n d : Nat) (hpos : 1 ≤ n + d) (hN : n + d ≤ N) (M : Nat → Nat → R) :
    sum (toSemi K) (fun j => K.mul (K.mul (LibDet.sg K j) (LibCharPolyC.c K j n M)) (coeff K N (tinv K N (Dm K N n M)) (n + d - j)))
      (rng (n + 1)) = K.zero := by
  have h := hecke_rec K N n (n + d) hN M
  rw [LibDirConvPow.cv_as_sum, show n + d + 1 = (n + 1) + d from (Nat.succ_add n d).symm, sum_rng_add] at h
  have htail : sum (toSemi K) (fun j => K.mul (K.mul (LibDet.sg K (n + 1 + j)) (LibCharPolyC.c K (n + 1 + j) n M))
      (coeff K N (tinv K N (Dm K N n M)) (n + d - (n + 1 + j)))) (rng d) = K.zero := by
    rw [sum_ext (toSemi K) _ (fun _ => K.zero) (fun j => by
      show K.mul (K.mul _ (LibCharPolyC.c K (n + 1 + j) n M)) _ = K.zero
      rw [LibCoefMult.c_vanish K n M (n + 1 + j) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right (n + 1) j))]
      generalize LibDet.sg K (n + 1 + j) = s; generalize coeff K N (tinv K N (Dm K N n M)) (n + d - (n + 1 + j)) = v; lib_ring)]
    exact sum_zero (toSemi K) _
  rw [htail] at h
  have hd : LibCvAlg.dl K K.one (n + d) = K.zero := by
    cases hnd : n + d with
    | zero => rw [hnd] at hpos; exact absurd hpos (by decide)
    | succ m => rfl
  rw [hd] at h
  exact (DetChain.add_zero' K _).symm.trans h

end LibHeckeGLn

#print axioms LibHeckeGLn.gln_rec
