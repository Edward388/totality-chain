/-
  lang/Tors3Psi — LGL Shimura step, piece E10 (level 3: the 3-torsion points are the inflection points). For
  y^2 = g(x) = x^3 + a_2 x^2 + a_4 x + a_6 let
      ψ_3(x) = 3 x^4 + 4 a_2 x^3 + 6 a_4 x^2 + 12 a_6 x + 4 a_2 a_6 − a_4^2                    (psi3)
  (the 3-division polynomial). For P = (x_1, y_1) on the curve and a tangent slope m with m · 2y_1 = g'(x_1),
      (x(2P) − x_1) · 4 y_1^2 = −ψ_3(x_1)                                                  (psi3_tan)
  so x(2P) = x_1 forces ψ_3(x_1) = 0 (psi3_of_x), and conversely, over a field datum with 2y_1 ≠ 0,
  ψ_3(x_1) = 0 gives 2P = −P for the group law lang/ChordGroup.padd (dbl_neg), i.e. 3P = O.
    psi3, psi3_tan, psi3_of_x, dbl_neg
  Lean 4 core plus lang/ChordGroup; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup

namespace Tors3Psi

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup

section
variable {R : Type} (K : CRing R)

/-- the 3-division polynomial. -/
def psi3 (a2 a4 a6 x : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul x x) (K.mul x x))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a2 (K.mul x (K.mul x x))))) (K.mul (K.add (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.mul a4 (K.mul x x)))) (K.mul (K.add (K.add (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (K.add (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one))) (K.mul a6 x))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul a2 a6))) (K.neg (K.mul a4 a4))

/-- **(x(2P) − x_1) · 4 y_1^2 = −ψ_3(x_1).** -/
theorem psi3_tan (a2 a4 a6 x1 y1 m : R) (hm : K.mul m (K.add y1 y1) = dg K a2 a4 x1)
    (hy : K.mul y1 y1 = gc K a2 a4 a6 x1) :
    K.mul (K.add (x3t K (pp K a2 m) x1) (K.neg x1)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y1 y1)) = K.neg (psi3 K a2 a4 a6 x1) := by
  have k : K.mul (K.add (x3t K (pp K a2 m) x1) (K.neg x1)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y1 y1))
      = K.add (K.mul (K.mul m (K.add y1 y1)) (K.mul m (K.add y1 y1)))
          (K.neg (K.mul (K.add a2 (K.add x1 (K.add x1 x1))) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y1 y1)))) := by
    unfold x3t pp
    lib_ring
  rw [k, hm, hy]
  unfold dg gc psi3
  lib_ring

/-- x(2P) = x_1 ⇒ ψ_3(x_1) = 0. -/
theorem psi3_of_x (a2 a4 a6 x1 y1 m : R) (hm : K.mul m (K.add y1 y1) = dg K a2 a4 x1)
    (hy : K.mul y1 y1 = gc K a2 a4 a6 x1) (hx : (x3t K (pp K a2 m) x1) = x1) : psi3 K a2 a4 a6 x1 = K.zero := by
  have p := psi3_tan K a2 a4 a6 x1 y1 m hm hy
  rw [hx] at p
  calc psi3 K a2 a4 a6 x1 = K.neg (K.neg (psi3 K a2 a4 a6 x1)) := by lib_ring
    _ = K.neg (K.mul (K.add x1 (K.neg x1)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y1 y1))) := by rw [p]
    _ = K.zero := by lib_ring

/-- **ψ_3(x_1) = 0 and 2y_1 ≠ 0 ⇒ 2P = −P.** -/
theorem dbl_neg (F : FD K) (a2 a4 a6 x1 y1 : R) (hy : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (hyz : F.isz (K.add y1 y1) = false) (hp : psi3 K a2 a4 a6 x1 = K.zero) :
    padd K F a2 a4 (Pt.A x1 y1) (Pt.A x1 y1) = Pt.A x1 (K.neg y1) := by
  have hi := F.hi (K.add y1 y1) hyz
  have hm : K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) (K.add y1 y1) = dg K a2 a4 x1 := by
    unfold tslope
    calc K.mul (K.mul (dg K a2 a4 x1) (F.inv (K.add y1 y1))) (K.add y1 y1)
        = K.mul (dg K a2 a4 x1) (K.mul (F.inv (K.add y1 y1)) (K.add y1 y1)) := by lib_ring
      _ = dg K a2 a4 x1 := by
        rw [hi]
        lib_ring
  have p := psi3_tan K a2 a4 a6 x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) hm hy
  rw [hp] at p
  have k : K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg x1)
      = K.mul (K.mul (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg x1)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y1 y1))) (K.mul (F.inv (K.add y1 y1)) (F.inv (K.add y1 y1))) := by
    calc K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg x1)
        = K.mul (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg x1))
            (K.mul (K.mul (F.inv (K.add y1 y1)) (K.add y1 y1)) (K.mul (F.inv (K.add y1 y1)) (K.add y1 y1))) := by
          rw [hi]
          lib_ring
      _ = K.mul (K.mul (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg x1)) (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul y1 y1))) (K.mul (F.inv (K.add y1 y1)) (F.inv (K.add y1 y1))) := by lib_ring
  rw [p] at k
  have hx3 : (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) = x1 := by
    calc (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) = K.add (K.add (x3t K (pp K a2 (tslope K a2 a4 x1 (F.inv (K.add y1 y1)))) x1) (K.neg x1)) x1 := by lib_ring
      _ = K.add (K.mul (K.neg K.zero) (K.mul (F.inv (K.add y1 y1)) (F.inv (K.add y1 y1)))) x1 := by rw [k]
      _ = x1 := by lib_ring
  have hxx : F.isz (K.add x1 (K.neg x1)) = true := isz_of_zero K F _ (by lib_ring)
  show addA K F a2 a4 x1 y1 x1 y1 = Pt.A x1 (K.neg y1)
  unfold addA
  rw [hxx, hyz]
  show tanP K a2 a4 x1 y1 (F.inv (K.add y1 y1)) = Pt.A x1 (K.neg y1)
  unfold tanP
  rw [hx3]
  have e : K.neg (K.add (K.mul (tslope K a2 a4 x1 (F.inv (K.add y1 y1))) x1) (cs K x1 y1 (tslope K a2 a4 x1 (F.inv (K.add y1 y1))))) = K.neg y1 := by
    unfold cs
    lib_ring
  rw [e]

end

end Tors3Psi

#print axioms Tors3Psi.psi3
#print axioms Tors3Psi.psi3_tan
#print axioms Tors3Psi.psi3_of_x
#print axioms Tors3Psi.dbl_neg
