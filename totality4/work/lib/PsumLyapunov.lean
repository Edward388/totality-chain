/-
  lib/PsumLyapunov.lean — T46 shared library: Lyapunov-type inequality for power sums (nonnegative entries).

    psum_lyapunov   x_i ≥ 0:  p_(i+1)^(k+1) ≤ p_i^k · p_(i+k+1)
                    (i = 0 is the power-mean inequality p_1^(k+1) ≤ n^k p_(k+1))
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PsumRatio
import lib.PsumBasic

namespace LibPsumLyapunov
open DetChain LibRing LibNewton YMChain LibPascalLC LibChebPow LibPsumBasic

variable {R : Type} (K : CRing R) (O : ORing K)

theorem psum_lyapunov (l : List R) (hx : ∀ x, List.Mem x l → O.le K.zero x) (i : Nat) : ∀ k,
    O.le (pw K (psum K l (i + 1)) (k + 1)) (K.mul (pw K (psum K l i) k) (psum K l (i + k + 1)))
  | 0 => by
    show O.le (K.mul K.one (psum K l (i + 1))) (K.mul K.one (psum K l (i + 0 + 1)))
    exact O.le_refl _
  | k + 1 => by
    have ih := psum_lyapunov l hx i k
    have h1 := O.mul_le_mul_right _ _ _ ih (psum_nn K O (i + 1) l hx)
    have r : O.le (K.mul (psum K l (i + 1)) (psum K l (i + k + 1))) (K.mul (psum K l i) (psum K l (i + k + 1 + 1))) :=
      LibPsumRatio.psum_ratio K O i (k + 1) l hx
    have h2 := O.mul_le_mul_right _ _ _ r (pw_nonneg K O _ (psum_nn K O i l hx) k)
    show O.le (K.mul (pw K (psum K l (i + 1)) (k + 1)) (psum K l (i + 1)))
      (K.mul (K.mul (pw K (psum K l i) k) (psum K l i)) (psum K l (i + k + 1 + 1)))
    have a1 : O.le (K.mul (pw K (psum K l (i + 1)) (k + 1)) (psum K l (i + 1)))
        (K.mul (pw K (psum K l i) k) (K.mul (psum K l (i + 1)) (psum K l (i + k + 1)))) :=
      congr_le K O rfl (by lib_ring) h1
    have a2 : O.le (K.mul (pw K (psum K l i) k) (K.mul (psum K l (i + 1)) (psum K l (i + k + 1))))
        (K.mul (K.mul (pw K (psum K l i) k) (psum K l i)) (psum K l (i + k + 1 + 1))) :=
      congr_le K O (by lib_ring) (by lib_ring) h2
    exact O.le_trans _ _ _ a1 a2

end LibPsumLyapunov

#print axioms LibPsumLyapunov.psum_lyapunov
