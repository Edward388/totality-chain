/-
  lib/PtDoubleRoot.lean — T46 shared library: double roots in the polynomial ring Pt K of lib/PolyCRing,
  over any commutative ring with decidable equality:
    derT_linT            (x − a)' = 1
    double_root_vanish   f = (x − a)² g  ⇒  f(a) = 0 and f'(a) = 0
    double_root_factor   f(a) = 0 and f'(a) = 0  ⇒  f = (x − a)² h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFactor

namespace LibPtDoubleRoot
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtComp LibPtDer LibPtPow LibPtFactor

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem derT_linT (a : R) : derT K (linT K a) = (polyR K).one := by
  show derT K ((polyR K).add (Xp K) ((polyR K).neg (Cp K a))) = _
  rw [derT_add, derT_X, derT_neg, derT_C]
  lib_ring

/-- **A double root is a root of the derivative.** -/
theorem double_root_vanish (a : R) (g : Pt K) :
    evP K a ((polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g) = K.zero ∧
    evP K a (derT K ((polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g)) = K.zero := by
  have hd : derT K ((polyR K).mul ((polyR K).mul (linT K a) (linT K a)) g)
      = (polyR K).mul (linT K a) ((polyR K).add ((polyR K).mul ((polyR K).add (polyR K).one (polyR K).one) g)
          ((polyR K).mul (linT K a) (derT K g))) := by
    rw [derT_mul, derT_mul, derT_linT]; lib_ring
  refine ⟨?_, ?_⟩
  · rw [evP_mul, evP_mul, evP_linT]; lib_ring
  · rw [hd, evP_mul, evP_linT]; lib_ring

/-- **Root of f and of f' gives the factor (x − a)².** -/
theorem double_root_factor (a : R) (f : Pt K) (h1 : evP K a f = K.zero) (h2 : evP K a (derT K f) = K.zero) :
    ∃ h : Pt K, f = (polyR K).mul ((polyR K).mul (linT K a) (linT K a)) h := by
  cases factor_thm K a f h1 with
  | intro g hg =>
    rw [hg, derT_mul, derT_linT, evP_add, evP_mul, evP_mul, evP_one, evP_linT] at h2
    have hg0 : evP K a g = K.zero := by
      refine Eq.trans ?_ h2; lib_ring
    cases factor_thm K a g hg0 with
    | intro h hh =>
      exact ⟨h, by rw [hg, hh]; lib_ring⟩

end LibPtDoubleRoot

#print axioms LibPtDoubleRoot.derT_linT
#print axioms LibPtDoubleRoot.double_root_vanish
#print axioms LibPtDoubleRoot.double_root_factor
