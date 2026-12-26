/-
  bsd/DiscK.lean — BSD goal T39F-E1c-4 -13 (the discriminant in K): the discriminant of E (stmt/bsdf/Curve.disc,
  an integer) maps to the polynomial Delta of bsd/Tors9 in the coefficients of E in K = Q[t]/(g), so a curve with
  nonzero discriminant has deltaK /= 0 (1 /= 0 in K). This removes the hypothesis on deltaK from
  bsd/Tors9K.maps_tors.
    hom_sub      kofIntK (a - b) = kofIntK a - kofIntK b
    disc_eq      kofIntK (disc E) = deltaK E
    delta_nz     disc E /= 0 gives deltaK E /= 0
    maps_tors'   the two-torsion branch with disc E /= 0
  Lean 4 core plus bsd/Tors9K. Proofs by hand.
-/
import bsd.Tors9K

namespace DiscK
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing KCRing DetChain KEval LibRing KInt KIExpr

section
variable (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ)

local notation "KR" => kRing g n hg hg1

theorem hom_sub (a b : Int) :
    kofIntK g n hg hg1 (a - b) = CRing.add KR (kofIntK g n hg hg1 a) (CRing.neg KR (kofIntK g n hg hg1 b)) := by
  rw [← kofIntK_neg g n hg hg1 b]
  exact kofIntK_add g n hg hg1 a (-b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- **The discriminant maps to Delta.** -/
theorem disc_eq (E : WCurve) : kofIntK g n hg hg1 (disc E) = Tors9K.deltaK g n hg hg1 E := by
  unfold disc b2 b4 b6 b8
  repeat (first
    | rw [hom_sub g n hg hg1]
    | rw [kofIntK_add g n hg hg1]
    | rw [kofIntK_neg g n hg hg1]
    | rw [kofIntK_mul g n hg hg1])
  rw [kofIntK_castZ g n hg hg1 2, kofIntK_castZ g n hg hg1 4, kofIntK_castZ g n hg hg1 8,
    kofIntK_castZ g n hg hg1 9, kofIntK_castZ g n hg hg1 27]
  unfold Tors9K.deltaK Tors9.deltaT
  generalize kofIntK g n hg hg1 E.a1 = b0
  generalize kofIntK g n hg hg1 E.a2 = b1
  generalize kofIntK g n hg hg1 E.a3 = b2
  generalize kofIntK g n hg hg1 E.a4 = b3
  generalize kofIntK g n hg hg1 E.a6 = b4
  lib_ring

include hg hg1 in
/-- **A curve with nonzero discriminant has deltaK /= 0.** -/
theorem delta_nz (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) : (Tors9K.deltaK g n hg hg1 E).1 ≠ [] := by
  rw [← disc_eq g n hg hg1 E]
  exact Tors9K.int_nz g n hg hg1 hone (disc E) hd

/-- **The cover sends (P, P) to O when s = 0 and disc E /= 0.** -/
theorem maps_tors' (hnf : NF g) (hone : kone g ≠ []) (E : WCurve) (hd : disc E ≠ 0) (x y : Kt g)
    (h : evalK g (eqE E) [x.1, y.1, kone g] = []) (hs : (Diag9K.sK g n hg hg1 E x y).1 = []) :
    MapsTo g (MapsAtO.cov E) (MapsDiag.dxs g x y) (OK g) :=
  Tors9K.maps_tors g n hg hg1 hnf hone E x y h hs (delta_nz g n hg hg1 hone E hd)

end

end DiscK

#print axioms DiscK.hom_sub
#print axioms DiscK.disc_eq
#print axioms DiscK.delta_nz
#print axioms DiscK.maps_tors'
