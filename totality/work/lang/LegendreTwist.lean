/-
  lang/LegendreTwist — LGL Shimura step, piece E10 (Legendre form up to a quadratic twist, no square root needed). For
  E : y^2 = (x − e_1)(x − e_2)(x − e_3) (as in lang/LegendreNormal) with c = e_2 − e_1 and c t = 1, the map
      (x, y) ↦ (X, Y) = ((x − e_1) t, y t^2)
  sends E to the quadratic twist c Y^2 = X (X − 1)(X − λ) of the Legendre curve, λ = (e_3 − e_1) t (on_twist), with
  (e_1, 0), (e_2, 0), (e_3, 0) ↦ (0, 0), (1, 0), (λ, 0) (tw_e1, tw_e2, tw_e3). When c = s^2 this is
  lang/LegendreNormal; in general the λ-line parametrises curves with level-2 structure up to this twist.
    lamT, xm1t, xmlt, on_twist, tw_e1, tw_e2, tw_e3
  Lean 4 core plus lang/LegendreNormal; proofs by hand (lib_ring), no axioms.
-/
import lang.LegendreNormal

namespace LegendreTwist

open DetChain LibRing ChordThird LegendreNormal

section
variable {R : Type} (K : CRing R)

/-- λ = (e_3 − e_1) t. -/
def lamT (e1 e3 t : R) : R := K.mul (K.add e3 (K.neg e1)) t

theorem xm1t (e1 e2 t x : R) (hct : K.mul (K.add e2 (K.neg e1)) t = K.one) :
    K.add (K.mul (K.add x (K.neg e1)) t) (K.neg K.one) = K.mul (K.add x (K.neg e2)) t := by
  have k : K.add (K.mul (K.add x (K.neg e1)) t) (K.neg K.one)
      = K.add (K.mul (K.add x (K.neg e2)) t) (K.add (K.mul (K.add e2 (K.neg e1)) t) (K.neg K.one)) := by lib_ring
  rw [k, hct]
  lib_ring

theorem xmlt (e1 e3 t x : R) :
    K.add (K.mul (K.add x (K.neg e1)) t) (K.neg (lamT K e1 e3 t)) = K.mul (K.add x (K.neg e3)) t := by
  unfold lamT
  lib_ring

/-- **c Y^2 = X (X − 1)(X − λ).** -/
theorem on_twist (e1 e2 e3 t x y : R) (hct : K.mul (K.add e2 (K.neg e1)) t = K.one)
    (h : K.mul y y = gc K (K.neg (K.add (K.add e1 e2) e3)) (K.add (K.add (K.mul e1 e2) (K.mul e1 e3)) (K.mul e2 e3)) (K.neg (K.mul (K.mul e1 e2) e3)) x) :
    K.mul (K.add e2 (K.neg e1)) (K.mul (K.mul y (K.mul t t)) (K.mul y (K.mul t t)))
      = gc K (K.neg (K.add K.one (lamT K e1 e3 t))) (lamT K e1 e3 t) K.zero (K.mul (K.add x (K.neg e1)) t) := by
  rw [gcL, xm1t K e1 e2 t x hct, xmlt]
  rw [gcE] at h
  have e : K.mul (K.add e2 (K.neg e1)) (K.mul (K.mul y (K.mul t t)) (K.mul y (K.mul t t)))
      = K.mul (K.mul (K.mul y y) (K.mul t (K.mul t t))) (K.mul (K.add e2 (K.neg e1)) t) := by lib_ring
  rw [e, hct, h]
  lib_ring

theorem tw_e1 (e1 t : R) : K.mul (K.add e1 (K.neg e1)) t = K.zero := by lib_ring

theorem tw_e2 (e1 e2 t : R) (hct : K.mul (K.add e2 (K.neg e1)) t = K.one) :
    K.mul (K.add e2 (K.neg e1)) t = K.one := hct

theorem tw_e3 (e1 e3 t : R) : K.mul (K.add e3 (K.neg e1)) t = (lamT K e1 e3 t) := rfl

end

end LegendreTwist

#print axioms LegendreTwist.lamT
#print axioms LegendreTwist.xm1t
#print axioms LegendreTwist.xmlt
#print axioms LegendreTwist.on_twist
#print axioms LegendreTwist.tw_e1
#print axioms LegendreTwist.tw_e2
#print axioms LegendreTwist.tw_e3
