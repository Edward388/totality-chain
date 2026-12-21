/-
  lib/PtFusionDemo.lean — T46 shared library: SU(2) fusion examples in the character ring (the polynomial
  ring Pt K of lib/PolyCRing, U_n the character of V_n):
    fus_11               U_1² = U_0 + U_2
    fus_111              U_1³ = 2 U_1 + U_3
    fus_22               U_2² = U_0 + U_2 + U_4
    dim_fus              dimensions of a fusion: evaluating U_a U_(a+d) = Σ U_(d+2k) at 1
    dim_11               2 · 2 = 1 + 3, read off from fus_11 at x = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtUCassini

namespace LibPtFusionDemo
open DetChain LibRing LibPoly LibSylvRes LibResCoprime LibPolyNorm LibPolyCRing LibPolyEv LibPtCheb LibPtCG
  LibPtUVal

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem fus_11 : (polyR K).mul (Ut K 1) (Ut K 1) = (polyR K).add (Ut K 0) (Ut K 2) := by
  have h : (polyR K).mul (Ut K 1) (Ut K 1) = (polyR K).add (Ut K 2) (Ut K 0) := fusion_half K 0
  rw [h]; lib_ring

theorem fus_111 : (polyR K).mul (Ut K 1) ((polyR K).mul (Ut K 1) (Ut K 1))
    = (polyR K).add ((polyR K).add (Ut K 1) (Ut K 1)) (Ut K 3) := by
  rw [fus_11]
  have h : (polyR K).mul (Ut K 1) (Ut K 2) = (polyR K).add (Ut K 3) (Ut K 1) := fusion_half K 1
  have t : (polyR K).mul (Ut K 1) ((polyR K).add (Ut K 0) (Ut K 2))
      = (polyR K).add ((polyR K).mul (Ut K 1) (Ut K 0)) ((polyR K).mul (Ut K 1) (Ut K 2)) := by lib_ring
  rw [t, h, show Ut K 0 = (polyR K).one from rfl]; lib_ring

theorem fus_22 : (polyR K).mul (Ut K 2) (Ut K 2) = (polyR K).add (Ut K 0) ((polyR K).add (Ut K 2) (Ut K 4)) := by
  rw [cg_T K 2 0]
  show (polyR K).add (Ut K 0) ((polyR K).add (Ut K 2) ((polyR K).add (Ut K 4) (polyR K).zero)) = _
  lib_ring

/-- **Dimension count of a fusion rule.** -/
theorem dim_fus (a d : Nat) :
    K.mul (castN K (a + 1)) (castN K (a + d + 1)) = evP K K.one (usumT K d (a + 1)) := by
  rw [← cg_T, evP_mul, u_at_one, u_at_one]

theorem dim_11 : K.mul (castN K 2) (castN K 2) = K.add (castN K 1) (castN K 3) := by
  have h := congrArg (evP K K.one) (fus_11 K)
  rw [evP_mul, evP_add, u_at_one, u_at_one, u_at_one] at h
  exact h

end LibPtFusionDemo

#print axioms LibPtFusionDemo.fus_11
#print axioms LibPtFusionDemo.fus_111
#print axioms LibPtFusionDemo.fus_22
#print axioms LibPtFusionDemo.dim_fus
#print axioms LibPtFusionDemo.dim_11
