/-
  lang/LegendreNormal — LGL Shimura step, piece E10 (Legendre normal form of a curve with full level-2 structure). For
  the curve E : y^2 = (x − e_1)(x − e_2)(x − e_3) (a_2 = −(e_1 + e_2 + e_3), a_4 = e_1e_2 + e_1e_3 + e_2e_3,
  a_6 = −e_1e_2e_3) with e_2 − e_1 = s^2 and s t = 1, the map
      (x, y) ↦ ((x − e_1) t^2, y t^3)
  sends E to the Legendre curve y^2 = x (x − 1)(x − λ) with λ = (e_3 − e_1) t^2 (on_leg), and sends the 2-torsion
  points (e_1, 0), (e_2, 0), (e_3, 0) to T_0 = (0, 0), T_1 = (1, 0), T_λ = (λ, 0) of lang/LegendreLevel2
  (map_e1, map_e2, map_e3).
    lam, gcE, gcL, xm1, xml, on_leg, map_e1, map_e2, map_e3
  Lean 4 core plus lang/ChordThird; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordThird

namespace LegendreNormal

open DetChain LibRing ChordThird

section
variable {R : Type} (K : CRing R)

/-- λ = (e_3 − e_1) t^2. -/
def lam (e1 e3 t : R) : R := K.mul (K.add e3 (K.neg e1)) (K.mul t t)

theorem gcE (e1 e2 e3 x : R) : gc K (K.neg (K.add (K.add e1 e2) e3)) (K.add (K.add (K.mul e1 e2) (K.mul e1 e3)) (K.mul e2 e3)) (K.neg (K.mul (K.mul e1 e2) e3)) x
    = K.mul (K.mul (K.add x (K.neg e1)) (K.add x (K.neg e2))) (K.add x (K.neg e3)) := by
  unfold gc
  lib_ring

theorem gcL (l X : R) : gc K (K.neg (K.add K.one l)) l K.zero X
    = K.mul (K.mul X (K.add X (K.neg K.one))) (K.add X (K.neg l)) := by
  unfold gc
  lib_ring

/-- X − 1 = (x − e_2) t^2 when e_2 = e_1 + s^2, s t = 1. -/
theorem xm1 (e1 e2 s t x : R) (he2 : e2 = K.add e1 (K.mul s s)) (hst : K.mul s t = K.one) :
    K.add (K.mul (K.add x (K.neg e1)) (K.mul t t)) (K.neg K.one) = K.mul (K.add x (K.neg e2)) (K.mul t t) := by
  have k : K.add (K.mul (K.add x (K.neg e1)) (K.mul t t)) (K.neg K.one)
      = K.add (K.mul (K.add x (K.neg e2)) (K.mul t t))
          (K.mul (K.add (K.mul s t) (K.neg K.one)) (K.add (K.mul s t) K.one)) := by
    rw [he2]
    lib_ring
  rw [k, hst]
  lib_ring

/-- X − λ = (x − e_3) t^2. -/
theorem xml (e1 e3 t x : R) :
    K.add (K.mul (K.add x (K.neg e1)) (K.mul t t)) (K.neg (lam K e1 e3 t)) = K.mul (K.add x (K.neg e3)) (K.mul t t) := by
  unfold lam
  lib_ring

/-- **the map sends E to the Legendre curve.** -/
theorem on_leg (e1 e2 e3 s t x y : R) (he2 : e2 = K.add e1 (K.mul s s)) (hst : K.mul s t = K.one)
    (h : K.mul y y = gc K (K.neg (K.add (K.add e1 e2) e3)) (K.add (K.add (K.mul e1 e2) (K.mul e1 e3)) (K.mul e2 e3)) (K.neg (K.mul (K.mul e1 e2) e3)) x) :
    K.mul (K.mul y (K.mul t (K.mul t t))) (K.mul y (K.mul t (K.mul t t)))
      = gc K (K.neg (K.add K.one (lam K e1 e3 t))) (lam K e1 e3 t) K.zero (K.mul (K.add x (K.neg e1)) (K.mul t t)) := by
  rw [gcL, xm1 K e1 e2 s t x he2 hst, xml]
  rw [gcE] at h
  have e : K.mul (K.mul y (K.mul t (K.mul t t))) (K.mul y (K.mul t (K.mul t t)))
      = K.mul (K.mul y y) (K.mul (K.mul t (K.mul t t)) (K.mul t (K.mul t t))) := by lib_ring
  rw [e, h]
  lib_ring

theorem map_e1 (e1 t : R) : K.mul (K.add e1 (K.neg e1)) (K.mul t t) = K.zero := by lib_ring

theorem map_e2 (e1 e2 s t : R) (he2 : e2 = K.add e1 (K.mul s s)) (hst : K.mul s t = K.one) :
    K.mul (K.add e2 (K.neg e1)) (K.mul t t) = K.one := by
  have k : K.mul (K.add e2 (K.neg e1)) (K.mul t t) = K.mul (K.mul s t) (K.mul s t) := by
    rw [he2]
    lib_ring
  rw [k, hst]
  lib_ring

theorem map_e3 (e1 e3 t : R) : K.mul (K.add e3 (K.neg e1)) (K.mul t t) = (lam K e1 e3 t) := rfl

end

end LegendreNormal

#print axioms LegendreNormal.lam
#print axioms LegendreNormal.gcE
#print axioms LegendreNormal.gcL
#print axioms LegendreNormal.xm1
#print axioms LegendreNormal.xml
#print axioms LegendreNormal.on_leg
#print axioms LegendreNormal.map_e1
#print axioms LegendreNormal.map_e2
#print axioms LegendreNormal.map_e3
