/-
  lib/PtDivDemo.lean — T46 shared library: division by a monic polynomial, worked example in the polynomial
  ring Pt K of lib/PolyCRing: x^n − 1 divided by x − 1.
    geoT n               1 + x + … + x^(n−1)
    geo_mul              (x − 1)(1 + x + … + x^(n−1)) = x^n − 1
    cf_linT_one, cf_linT_above       x − 1 is monic of degree 1
    geo_div              1 ≠ 0: every division of x^n − 1 by x − 1 has quotient geoT n and remainder 0
    demo_geo3            over Int, geoT 3 = 1 + x + x²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtIdentity

namespace LibPtDivDemo
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtPow LibPtFactor
  LibPtRootBound LibPtDivMonic LibPtDivUnique LibPtSmallLen

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- 1 + x + … + x^(n−1). -/
def geoT : Nat → Pt K
  | 0 => (polyR K).zero
  | n + 1 => (polyR K).add (polyR K).one ((polyR K).mul (Xp K) (geoT n))

/-- **(x − 1)(1 + x + … + x^(n−1)) = x^n − 1.** -/
theorem geo_mul : ∀ n : Nat,
    (polyR K).mul (linT K K.one) (geoT K n) = (polyR K).add (powT K (Xp K) n) ((polyR K).neg (polyR K).one)
  | 0 => by show (polyR K).mul (linT K K.one) (polyR K).zero = (polyR K).add (polyR K).one _; lib_ring
  | n + 1 => by
    show (polyR K).mul (linT K K.one) ((polyR K).add (polyR K).one ((polyR K).mul (Xp K) (geoT K n)))
      = (polyR K).add ((polyR K).mul (powT K (Xp K) n) (Xp K)) ((polyR K).neg (polyR K).one)
    have ih := geo_mul n
    have t : (polyR K).mul (linT K K.one) ((polyR K).add (polyR K).one ((polyR K).mul (Xp K) (geoT K n)))
        = (polyR K).add (linT K K.one) ((polyR K).mul (Xp K) ((polyR K).mul (linT K K.one) (geoT K n))) := by lib_ring
    rw [t, ih, show linT K K.one = (polyR K).add (Xp K) ((polyR K).neg (Cp K K.one)) from rfl, Cp_one]
    lib_ring

theorem cf_linT_one : cf K (linT K K.one).1 1 = K.one := by
  rw [cf_linT]; show K.add K.one (K.mul (K.neg K.one) K.zero) = K.one; lib_ring

theorem cf_linT_above (j : Nat) (hj : 1 < j) : cf K (linT K K.one).1 j = K.zero := by
  cases j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ j =>
    cases j with
    | zero => exact absurd hj (Nat.lt_irrefl _)
    | succ j => rw [cf_linT]; show K.add K.zero (K.mul (K.neg K.one) K.zero) = K.zero; lib_ring

/-- **Quotient and remainder of x^n − 1 by x − 1.** -/
theorem geo_div (h10 : K.one ≠ K.zero) (n : Nat) (q r : Pt K) (hr : Small K 1 r)
    (e : (polyR K).add (powT K (Xp K) n) ((polyR K).neg (polyR K).one)
      = (polyR K).add ((polyR K).mul q (linT K K.one)) r) :
    q = geoT K n ∧ r = (polyR K).zero := by
  have e2 : (polyR K).add ((polyR K).mul q (linT K K.one)) r
      = (polyR K).add ((polyR K).mul (geoT K n) (linT K K.one)) (polyR K).zero := by
    rw [← e, ← geo_mul]; lib_ring
  exact div_unique K h10 (linT K K.one) 1 (cf_linT_one K) (cf_linT_above K) q r (geoT K n) (polyR K).zero
    hr (small_zero K 1) e2

theorem demo_geo3 : (geoT LibInt.intR 3).1 = [1, 1, 1] := by decide

end LibPtDivDemo

#print axioms LibPtDivDemo.geo_mul
#print axioms LibPtDivDemo.cf_linT_one
#print axioms LibPtDivDemo.cf_linT_above
#print axioms LibPtDivDemo.geo_div
#print axioms LibPtDivDemo.demo_geo3
