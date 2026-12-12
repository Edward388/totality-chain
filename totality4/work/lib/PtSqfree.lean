/-
  lib/PtSqfree.lean — T46 shared library: the square-free test in the polynomial ring Pt K of
  lib/PolyCRing (any commutative ring with 1 ≠ 0 and decidable equality): if f and f' are coprime
  (u f + v f' = 1) then
    simple_root          f(a) = 0  ⇒  f'(a) ≠ 0
    no_double_factor     f is not (x − a)² g
    double_not_coprime   (x − a)² g and its derivative are never coprime
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtCoprime
import lib.PtDoubleRoot

namespace LibPtSqfree
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtDer LibPtFactor
  LibPtDoubleRoot LibPtCoprime

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- **Roots of a square-free polynomial are simple.** -/
theorem simple_root (h10 : K.one ≠ K.zero) (u v f : Pt K)
    (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v (derT K f)) = (polyR K).one) (a : R)
    (hf : evP K a f = K.zero) : evP K a (derT K f) ≠ K.zero :=
  fun hd => no_common_root K h10 u v f (derT K f) e a hf hd

theorem double_not_coprime (h10 : K.one ≠ K.zero) (a : R) (g u v : Pt K)
    (e : (polyR K).add ((polyR K).mul u ((polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g))
      ((polyR K).mul v (derT K ((polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g))) = (polyR K).one) : False :=
  have h := double_root_vanish K a g
  no_common_root K h10 u v _ _ e a h.1 h.2

/-- **A square-free polynomial has no repeated linear factor.** -/
theorem no_double_factor (h10 : K.one ≠ K.zero) (u v f : Pt K)
    (e : (polyR K).add ((polyR K).mul u f) ((polyR K).mul v (derT K f)) = (polyR K).one) (a : R) (g : Pt K)
    (hfg : f = (polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g) : False := by
  rw [hfg] at e
  exact double_not_coprime K h10 a g u v e

end LibPtSqfree

#print axioms LibPtSqfree.simple_root
#print axioms LibPtSqfree.double_not_coprime
#print axioms LibPtSqfree.no_double_factor
