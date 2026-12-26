/-
  lang/Tors3Group — LGL Shimura step, piece E10 (3-torsion in the group law). Over a field datum, for P = (x_1, y_1)
  on y^2 = x^3 + a_2 x^2 + a_4 x + a_6 with 2y_1 ≠ 0 (lang/Tors3Psi):
      ψ_3(x_1) = 0  ⇒  (P + P) + P = O                                                    (tors3)
      P + P = −P    ⇒  ψ_3(x_1) = 0                                                       (psi3_of_dbl)
  so the affine 3-torsion points with 2y_1 ≠ 0 are exactly the points over the roots of ψ_3.
    fx, tors3, psi3_of_dbl
  Lean 4 core plus lang/Tors3Psi; proofs by hand (lib_ring), no axioms.
-/
import lang.Tors3Psi

namespace Tors3Group

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup Tors3Psi

section
variable {R : Type} (K : CRing R)

/-- the x-coordinate, with a default value at O. -/
def fx (d : R) : Pt R → R
  | Pt.O => d
  | Pt.A x _ => x

/-- **ψ_3(x_1) = 0 ⇒ 3P = O.** -/
theorem tors3 (F : FD K) (a2 a4 a6 x1 y1 : R) (hy : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (hyz : F.isz (K.add y1 y1) = false) (hp : psi3 K a2 a4 a6 x1 = K.zero) :
    padd K F a2 a4 (padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1)) (Pt.A x1 y1) = Pt.O := by
  rw [dbl_neg K F a2 a4 a6 x1 y1 hy hyz hp]
  have h := add_neg K F a2 a4 (pneg K (Pt.A x1 y1))
  rw [neg_neg] at h
  exact h

/-- **2P = −P ⇒ ψ_3(x_1) = 0.** -/
theorem psi3_of_dbl (F : FD K) (a2 a4 a6 x1 y1 : R) (hy : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (hyz : F.isz (K.add y1 y1) = false)
    (h : padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1) = Pt.A x1 (K.neg y1)) : psi3 K a2 a4 a6 x1 = K.zero := by
  have hi := F.hi (K.add y1 y1) hyz
  have hm : K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (K.add y1 y1) = dg K a2 a4 x1 := by
    unfold tslope
    calc K.mul (K.mul (dg K a2 a4 x1) (F.inv (K.add y1 y1))) (K.add y1 y1)
        = K.mul (dg K a2 a4 x1) (K.mul (F.inv (K.add y1 y1)) (K.add y1 y1)) := by lib_ring
      _ = dg K a2 a4 x1 := by
        rw [hi]
        lib_ring
  have hxx : F.isz (K.add x1 (K.neg x1)) = true := isz_of_zero K F _ (by lib_ring)
  change addA K F a2 a4 x1 y1 x1 y1 = Pt.A x1 (K.neg y1) at h
  unfold addA at h
  rw [hxx, hyz] at h
  change tanP K a2 a4 x1 y1 (F.inv (K.add y1 y1)) = Pt.A x1 (K.neg y1) at h
  have hx : (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) = x1 := congrArg (fx x1) h
  exact psi3_of_x K a2 a4 a6 x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) hm hy hx

end

end Tors3Group

#print axioms Tors3Group.fx
#print axioms Tors3Group.tors3
#print axioms Tors3Group.psi3_of_dbl
