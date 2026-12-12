/-
  ym/ZCenter — T45C-g5 step 6b: the quadratic form of the Cauchy–Schwarz step with the constant observable 1, for
  F on the plane and lower links and θ the torus time reflection of LatSides.lat_rp:
      Z_N((xF + y) · θ(xF + y)) = x² Z_N(F · θF) + xy (Z_N(F) + Z_N(F)) + y² Z_N(1),
  using Z_N(θF) = Z_N(F) (ThetaAgree.zng_reflL).  With x = Z_N(1), y = −Z_N(F) this is the centring
  F ↦ Z(1)F − Z(F) without division: Z_N(1) · (Z_N(1) Z_N(F · θF) − Z_N(F)²).
    peq_right_one, peq_left_one, peq_one_one   the constant observable is fixed by the substitution
    zng_cen                                    the identity above
  Lean 4 core only, no axioms.
-/
import ym.QForm
import ym.ThetaAgree

namespace ZCenter

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem HaarGenP ThetaDep QForm

theorem peq_right_one (s : Nat → MP) (A : MP) : PEq (mpMul A (subst s (mpC oneQ))) A := fun ρ => by
  rw [evP_mul, evP_subst, evP_C]
  generalize evP ρ A = a
  q_ring

theorem peq_left_one (s : Nat → MP) (A : MP) : PEq (mpMul (mpC oneQ) (subst s A)) (subst s A) := fun ρ => by
  rw [evP_mul, evP_C]
  generalize evP ρ (subst s A) = a
  q_ring

theorem peq_one_one (s : Nat → MP) : PEq (mpMul (mpC oneQ) (subst s (mpC oneQ))) (mpC oneQ) := fun ρ => by
  rw [evP_mul, evP_subst]
  repeat rw [evP_C]
  all_goals q_ring

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
/-- **the quadratic form with the constant observable** -/
theorem zng_cen (hgrp : IsGroup G) (hOX : ∀ f, f ∈ G.all → OnlyX G.N f) (H : Nat) (hB : 0 < 2 * G.N * G.N)
    (β : Q) (F : MP) (hF : VarsIn (LatVars.PL G.N H) F) (x y : Q) (N : Nat) :
    ZNG G h H β (mpMul (lin2 x y F (mpC oneQ))
        (subst (sθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H)) (lin2 x y F (mpC oneQ)))) N =
      ratR.add (ratR.add (ratR.mul (ratR.mul x x)
          (ZNG G h H β (mpMul F (subst (sθ G.N (TorusRefl.mirrorPairs H) (MirrorBs.bsT H)) F)) N))
        (ratR.mul (ratR.mul x y) (ratR.add (ZNG G h H β F N) (ZNG G h H β F N))))
        (ratR.mul (ratR.mul y y) (ZNG G h H β (mpC oneQ) N)) := by
  rw [zng_quad G h hh H β x y F (mpC oneQ) _ N,
    PlaqShift.zng_peq G h hh H β _ _ (peq_right_one _ F) N,
    PlaqShift.zng_peq G h hh H β _ _ (peq_left_one _ F) N,
    PlaqShift.zng_peq G h hh H β _ _ (peq_one_one _) N,
    ThetaAgree.zng_reflL G h hh hgrp hOX H hB β F hF N]

end

end ZCenter

#print axioms ZCenter.peq_right_one
#print axioms ZCenter.peq_left_one
#print axioms ZCenter.peq_one_one
#print axioms ZCenter.zng_cen
