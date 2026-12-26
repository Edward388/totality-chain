/-
  lang/DivPolyY — LGL Shimura step, piece E10 (toward assoc_all, step C2 (c): the tripled point in full). For P = (x, y)
  on the curve with e · 2y = 1, u ψ_3 = 1 and d the chord inverse for P, 2P (lang/DivPolyT), the chord slope is
      s = u (2y)^3 − g'(x) e                                                                         (trip_slope)
  and the tripled point 3P = P + 2P has
      y(3P) = s · (x − x(3P)) − y = s (2y)^2 q_4 u^2 − y                                             (trip_y)
  with x(3P) from lang/DivPolyT.trip_x.
    trip_slope, trip_y
  Lean 4 core plus lang/DivPolyT; proofs by hand (lib_ring), no axioms.
-/
import lang.DivPolyT

namespace DivPolyY

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint TangentCancel DivPolyN DivPolyT

section
variable {R : Type} (K : CRing R)

/-- **the slope of the chord through P and 2P.** -/
theorem trip_slope (a2 a4 a6 x y e u d : R) (h1 : K.mul y y = gc K a2 a4 a6 x) (he : K.mul e (K.add y y) = K.one)
    (hu : K.mul u (psi3 K a2 a4 a6 x) = K.one)
    (hd : K.mul d (K.add x (K.neg (x3t K (pp K a2 (tslope K a2 a4 x e)) x))) = K.one) :
    slope K y (yD K a2 x y (tslope K a2 a4 x e)) d = K.add (K.mul u (K.mul (K.add y y) (K.mul (K.add y y) (K.add y y)))) (K.neg (K.mul (dg K a2 a4 x) e)) := by
  have hx := dbl_x K a2 a4 a6 x y e h1 he
  rw [yD_eq K a2 x y (tslope K a2 a4 x e)]
  generalize hxD : x3t K (pp K a2 (tslope K a2 a4 x e)) x = xD at hx hd ⊢
  have hdd := chord_d K d u e y x xD (psi3 K a2 a4 a6 x) hx hd hu he
  rw [hdd, hx]
  have k : slope K y (K.add (K.mul (tslope K a2 a4 x e) (K.add x (K.neg (K.add x (K.neg (K.mul (psi3 K a2 a4 a6 x) (K.mul e e))))))) (K.neg y))
      (K.mul u (K.mul (K.add y y) (K.add y y)))
      = K.add (K.mul u (K.mul (K.add y y) (K.mul (K.add y y) (K.add y y)))) (K.neg (K.mul (K.mul (dg K a2 a4 x) e)
          (K.mul (K.mul u (psi3 K a2 a4 a6 x)) (K.mul (K.mul e (K.add y y)) (K.mul e (K.add y y)))))) := by
    unfold slope tslope
    lib_ring
  rw [k, hu, he]
  lib_ring

/-- **y(3P) = s (2y)^2 q_4 u^2 − y.** -/
theorem trip_y (a2 a4 a6 x y e u d : R) (h1 : K.mul y y = gc K a2 a4 a6 x) (he : K.mul e (K.add y y) = K.one)
    (hu : K.mul u (psi3 K a2 a4 a6 x) = K.one)
    (hd : K.mul d (K.add x (K.neg (x3t K (pp K a2 (tslope K a2 a4 x e)) x))) = K.one) :
    ySum K a2 x y (x3t K (pp K a2 (tslope K a2 a4 x e)) x) (yD K a2 x y (tslope K a2 a4 x e)) d
      = K.add (K.mul (K.add (K.mul u (K.mul (K.add y y) (K.mul (K.add y y) (K.add y y)))) (K.neg (K.mul (dg K a2 a4 x) e))) (K.mul (K.mul (K.add y y) (K.add y y)) (K.mul (q4 K a2 a4 a6 x) (K.mul u u)))) (K.neg y) := by
  have hX := trip_x K a2 a4 a6 x y e u d h1 he hu hd
  have hS := trip_slope K a2 a4 a6 x y e u d h1 he hu hd
  unfold ySum
  rw [hX, hS]
  unfold cs
  lib_ring

end

end DivPolyY

#print axioms DivPolyY.trip_slope
#print axioms DivPolyY.trip_y
