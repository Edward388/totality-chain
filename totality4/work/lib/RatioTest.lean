/-
  lib/RatioTest.lean — T46 shared library: the ratio test with ratio 1/2 (Archimedean ordered field).
    ratio_bound             |a_0| ≤ D and (|a_k| ≤ c ⇒ |a_{k+1}| ≤ c h) ⇒ |a_k| ≤ D h^k
    ratio_cauchy            moreover 2h = 1 ⇒ the partial sums Σ_{k<n} a_k are Cauchy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MTest

namespace LibRatioTest
open DetChain LibRing LibCS LibGron LibCauchy LibSConvPoly

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem ratio_bound (a : Nat → R) (D h : R) (h0 : Close K P D (a 0) K.zero)
    (hr : ∀ k c, Close K P c (a k) K.zero → Close K P (K.mul c h) (a (k + 1)) K.zero) :
    ∀ k, Close K P (K.mul D (LibGeomCauchy.pw K h k)) (a k) K.zero
  | 0 => by
    show Close K P (K.mul D K.one) (a 0) K.zero
    rw [show K.mul D K.one = D by lib_ring]; exact h0
  | k + 1 => by
    have t := hr k _ (ratio_bound a D h h0 hr k)
    show Close K P (K.mul D (K.mul (LibGeomCauchy.pw K h k) h)) (a (k + 1)) K.zero
    rw [show K.mul D (K.mul (LibGeomCauchy.pw K h k) h) = K.mul (K.mul D (LibGeomCauchy.pw K h k)) h by lib_ring]
    exact t

include F in
/-- **Ratio test** (ratio 1/2): the partial sums are Cauchy. -/
theorem ratio_cauchy (arch : ∀ x, ∃ n, le K P x (castN K n)) (a : Nat → R) (D h : R) (hD : P.nn D) (hh : P.nn h)
    (hh2 : K.mul h (two K) = K.one) (h0 : Close K P D (a 0) K.zero)
    (hr : ∀ k c, Close K P c (a k) K.zero → Close K P (K.mul c h) (a (k + 1)) K.zero) : Cauchy K P (fsum K a) :=
  LibGeomCauchy.geom_cauchy K P F arch (fsum K a) D h hD hh hh2 (fun i => by
    apply close_of_sub K P
    show Close K P _ (sub K (K.add (fsum K a i) (a i)) (fsum K a i)) K.zero
    rw [show sub K (K.add (fsum K a i) (a i)) (fsum K a i) = a i by unfold sub; lib_ring]
    exact ratio_bound K P a D h h0 hr i)

end LibRatioTest

#print axioms LibRatioTest.ratio_bound
#print axioms LibRatioTest.ratio_cauchy
