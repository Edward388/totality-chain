/-
  lib/PowDiff.lean — T46 shared library: the difference of powers (commutative ring; bounds in an ordered field).
    gd x y k                Σ_{i<k} x^i y^{k−1−i}, by gd (k+1) = x^k + y gd k
    pow_diff                x^k − y^k = (x − y) gd x y k
    pow_le_one              |x| ≤ 1 ⇒ |x^k| ≤ 1
    gd_bound                |x|, |y| ≤ 1 ⇒ |gd x y k| ≤ k
    pow_diff_bound          |x|, |y| ≤ 1, |x − y| ≤ d ⇒ |x^k − y^k| ≤ k d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpBound

namespace LibPowDiff
open DetChain LibRing LibCS LibGron LibCauchy LibExpBound

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def gd (x y : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (LibGeomCauchy.pw K x k) (K.mul y (gd x y k))

theorem pow_diff (x y : R) : ∀ k,
    sub K (LibGeomCauchy.pw K x k) (LibGeomCauchy.pw K y k) = K.mul (sub K x y) (gd K x y k)
  | 0 => by show sub K K.one K.one = K.mul (sub K x y) K.zero; unfold sub; lib_ring
  | k + 1 => by
    have ih := pow_diff x y k
    show sub K (K.mul (LibGeomCauchy.pw K x k) x) (K.mul (LibGeomCauchy.pw K y k) y)
      = K.mul (sub K x y) (K.add (LibGeomCauchy.pw K x k) (K.mul y (gd K x y k)))
    unfold sub at ih ⊢
    lib_lc K [ih] [y]

include F h10 in
theorem pow_le_one {x : R} (hx : Close K P K.one x K.zero) : ∀ k, Close K P K.one (LibGeomCauchy.pw K x k) K.zero
  | 0 => close_one_one K P
  | k + 1 => by
    have c := close_mul K P F h10 (pow_le_one hx k) hx
    rw [show K.mul K.one K.one = K.one by lib_ring] at c
    exact c

include F h10 in
theorem gd_bound {x y : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero) :
    ∀ k, Close K P (castN K k) (gd K x y k) K.zero
  | 0 => close_refl K P P.nn_zero K.zero
  | k + 1 => by
    have c := close_add K P (pow_le_one K P F h10 hx k) (close_mul K P F h10 hy (gd_bound hx hy k))
    rw [show K.mul K.one (castN K k) = castN K k by lib_ring, show K.add K.zero K.zero = K.zero by lib_ring] at c
    exact c

include F h10 in
/-- **|x^k − y^k| ≤ k |x − y|** on the unit interval. -/
theorem pow_diff_bound {x y d : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (k : Nat) :
    Close K P (K.mul d (castN K k)) (LibGeomCauchy.pw K x k) (LibGeomCauchy.pw K y k) := by
  apply close_of_sub K P
  rw [pow_diff K x y k]
  exact close_mul K P F h10 (close_sub K P hd) (gd_bound K P F h10 hx hy k)

end LibPowDiff

#print axioms LibPowDiff.pow_diff
#print axioms LibPowDiff.pow_le_one
#print axioms LibPowDiff.gd_bound
#print axioms LibPowDiff.pow_diff_bound
