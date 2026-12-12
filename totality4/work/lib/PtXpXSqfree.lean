/-
  lib/PtXpXSqfree.lean — T46 shared library: x^p − x is square-free in characteristic p.
    derT_xpx        (x^p − x)' = −1
    xpx_cert        0 · f + (−1) · f' = 1     (a Bezout certificate with the derivative)
    xpx_simple      every root a of x^p − x is simple: f'(a) ≠ 0
    xpx_no_square   x^p − x has no factor (x − a)^2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFpFix

namespace LibPtXpXSqfree
open DetChain LibRing LibPoly LibPolyCRing LibPolyEv LibPtDer LibPtFactor LibPtXpX

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hc : castN K (k + 1) = K.zero)

include hc in
theorem derT_xpx : derT K (xpx K (k + 1)) = (polyR K).neg (polyR K).one := by
  show derT K ((polyR K).add _ _) = _
  rw [derT_add, derT_neg, LibPtFrobDer.derT_pwX K k hc, derT_X]; lib_ring

include hc in
/-- **Square-free certificate:** 0 · f + (−1) · f' = 1 for f = x^p − x. -/
theorem xpx_cert : (polyR K).add ((polyR K).mul (polyR K).zero (xpx K (k + 1)))
    ((polyR K).mul ((polyR K).neg (polyR K).one) (derT K (xpx K (k + 1)))) = (polyR K).one := by
  rw [derT_xpx K k hc]; generalize xpx K (k + 1) = f; lib_ring

include hc in
theorem xpx_simple (h10 : K.one ≠ K.zero) (a : R) (h : evP K a (xpx K (k + 1)) = K.zero) :
    evP K a (derT K (xpx K (k + 1))) ≠ K.zero :=
  LibPtSqfree.simple_root K h10 _ _ _ (xpx_cert K k hc) a h

include hc in
/-- **x^p − x has no repeated linear factor.** -/
theorem xpx_no_square (h10 : K.one ≠ K.zero) (a : R) (g : Pt K)
    (h : xpx K (k + 1) = (polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g) : False :=
  LibPtSqfree.no_double_factor K h10 _ _ _ (xpx_cert K k hc) a g h

end LibPtXpXSqfree

#print axioms LibPtXpXSqfree.derT_xpx
#print axioms LibPtXpXSqfree.xpx_cert
#print axioms LibPtXpXSqfree.xpx_simple
#print axioms LibPtXpXSqfree.xpx_no_square
