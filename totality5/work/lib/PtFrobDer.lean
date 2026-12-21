/-
  lib/PtFrobDer.lean — T46 shared library: derivatives of p-th powers vanish in characteristic p.
    derT_frob       (f^p)' = 0
    derT_pwX        (x^p)' = 0
    derT_comp_pwX   (g(x^p))' = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrobRoot

namespace LibPtFrobDer
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtComp LibPtMap LibPtMapComp LibPtPow LibPtFrob LibPtFrobRoot LibPtDer

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hc : castN K (k + 1) = K.zero)

include hc in
/-- **(f^p)' = 0** in characteristic p. -/
theorem derT_frob (f : Pt K) : derT K (pw (polyR K) f (k + 1)) = (polyR K).zero := by
  rw [pw_powT, derT_pow, hc, Cp_zero]
  generalize (polyR K).mul (powT K f k) (derT K f) = u; lib_ring

include hc in
theorem derT_pwX : derT K (pw (polyR K) (Xp K) (k + 1)) = (polyR K).zero := derT_frob K k hc (Xp K)

include hc in
/-- (g(x^p))' = 0. -/
theorem derT_comp_pwX (g : Pt K) : derT K (compT K (pw (polyR K) (Xp K) (k + 1)) g) = (polyR K).zero := by
  rw [derT_comp, derT_pwX K k hc]
  generalize compT K (pw (polyR K) (Xp K) (k + 1)) (derT K g) = u; lib_ring

end LibPtFrobDer

#print axioms LibPtFrobDer.derT_frob
#print axioms LibPtFrobDer.derT_pwX
#print axioms LibPtFrobDer.derT_comp_pwX
