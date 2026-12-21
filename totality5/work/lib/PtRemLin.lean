/-
  lib/PtRemLin.lean — T46 shared library: the remainder of f on division by x − a is the constant f(a), in
  the polynomial ring Pt K of lib/PolyCRing (any commutative ring with 1 ≠ 0 and decidable equality):
    linT_top, linT_above     x − a is monic of degree 1
    small_C                  constants have degree < 1
    rem_lin                  f = q (x − a) + r, deg r < 1  ⇒  r = f(a) and q = quoT a f
    rem_lin_eval             in particular r(0) = f(a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDivUnit

namespace LibPtRemLin
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtFactor
  LibPtRootBound LibPtDivMonic LibPtDivUnique

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem linT_top (a : R) : cf K (linT K a).1 1 = K.one := by
  rw [cf_linT]; show K.add K.one (K.mul (K.neg K.one) K.zero) = K.one; lib_ring

theorem linT_above (a : R) (j : Nat) (hj : 1 < j) : cf K (linT K a).1 j = K.zero := by
  cases j with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ j =>
    cases j with
    | zero => exact absurd hj (Nat.lt_irrefl _)
    | succ j => rw [cf_linT]; show K.add K.zero (K.mul (K.neg K.one) K.zero) = K.zero; lib_ring

theorem small_C (c : R) : Small K 1 (Cp K c) := fun j hj => by
  rw [cf_CT]
  cases j with
  | zero => exact absurd hj (Nat.not_succ_le_zero 0)
  | succ j => rfl

/-- **Remainder theorem.** -/
theorem rem_lin (h10 : K.one ≠ K.zero) (a : R) (f q r : Pt K) (hr : Small K 1 r)
    (e : f = (polyR K).add ((polyR K).mul q (linT K a)) r) : q = quoT K a f.1 ∧ r = Cp K (evP K a f) := by
  have e2 : (polyR K).add ((polyR K).mul q (linT K a)) r
      = (polyR K).add ((polyR K).mul (quoT K a f.1) (linT K a)) (Cp K (evP K a f)) := by
    rw [← e]; exact (div_linT K a f).trans (by lib_ring)
  exact div_unique K h10 (linT K a) 1 (linT_top K a) (linT_above K a) _ _ _ _ hr (small_C K _) e2

theorem rem_lin_eval (h10 : K.one ≠ K.zero) (a : R) (f q r : Pt K) (hr : Small K 1 r)
    (e : f = (polyR K).add ((polyR K).mul q (linT K a)) r) : evP K K.zero r = evP K a f := by
  rw [(rem_lin K h10 a f q r hr e).2, evP_C]

end LibPtRemLin

#print axioms LibPtRemLin.linT_top
#print axioms LibPtRemLin.linT_above
#print axioms LibPtRemLin.small_C
#print axioms LibPtRemLin.rem_lin
#print axioms LibPtRemLin.rem_lin_eval
