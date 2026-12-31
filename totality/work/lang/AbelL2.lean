/-
  lang/AbelL2 — LGL Shimura step, piece E5 (curve case: the Riemann–Roch space L(2O) has no y). A function
  φ = a_0 + a_1 x + b_0 y on y^2 = f(x) = x^3 + a_2 x^2 + a_4 x + a_6 has norm
      N(φ) = φ(x, y) φ(x, −y) = −b_0^2 x^3 + (a_1^2 − b_0^2 a_2) x^2 + (2 a_0 a_1 − b_0^2 a_4) x + a_0^2 − b_0^2 a_6   (norm_lin)
  and its pole order at O is the x-degree of N(φ) (x has a pole of order 2, y of order 3). So a pole of order at
  most 2 forces b_0^2 = 0, and over a field datum b_0 = 0 (sq_zero, l2_no_y): L(2O) = span(1, x), the first case of
  the dimension count ℓ(nO) = n behind E ≅ Pic^0(E).
    norm_lin, sq_zero, l2_no_y
  Lean 4 core plus lang/ChordGroup; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup

namespace AbelL2

open DetChain LibRing ChordThird ChordPoint ChordGroup

section
variable {R : Type} (K : CRing R)

/-- **the norm of a_0 + a_1 x + b_0 y.** -/
theorem norm_lin (a0 a1 b0 a2 a4 a6 x y : R) (hy : K.mul y y = gc K a2 a4 a6 x) :
    K.mul (K.add (K.add a0 (K.mul a1 x)) (K.mul b0 y)) (K.add (K.add a0 (K.mul a1 x)) (K.neg (K.mul b0 y))) = K.add (K.add (K.add (K.neg (K.mul (K.mul b0 b0) (K.mul x (K.mul x x))))
        (K.mul (K.add (K.mul a1 a1) (K.neg (K.mul (K.mul b0 b0) a2))) (K.mul x x)))
        (K.mul (K.add (K.add (K.mul a0 a1) (K.mul a0 a1)) (K.neg (K.mul (K.mul b0 b0) a4))) x))
        (K.add (K.mul a0 a0) (K.neg (K.mul (K.mul b0 b0) a6))) := by
  have e : K.mul (K.add (K.add a0 (K.mul a1 x)) (K.mul b0 y)) (K.add (K.add a0 (K.mul a1 x)) (K.neg (K.mul b0 y)))
      = K.add (K.mul (K.add a0 (K.mul a1 x)) (K.add a0 (K.mul a1 x))) (K.neg (K.mul (K.mul b0 b0) (K.mul y y))) := by
    lib_ring
  rw [e, hy]
  unfold gc
  lib_ring

/-- over a field datum, b^2 = 0 forces b = 0. -/
theorem sq_zero (F : FD K) (b : R) (h : K.mul b b = K.zero) : b = K.zero := by
  cases hb : F.isz b with
  | true => exact F.hz b hb
  | false =>
    have hi := F.hi b hb
    calc b = K.mul (K.mul (F.inv b) b) b := by
          rw [hi]
          lib_ring
      _ = K.mul (F.inv b) (K.mul b b) := by lib_ring
      _ = K.zero := by
          rw [h]
          lib_ring

/-- **L(2O) has no y: a vanishing x^3-coefficient of the norm forces b_0 = 0.** -/
theorem l2_no_y (F : FD K) (b0 : R) (h : K.neg (K.mul b0 b0) = K.zero) : b0 = K.zero := by
  apply sq_zero K F b0
  calc K.mul b0 b0 = K.neg (K.neg (K.mul b0 b0)) := by lib_ring
    _ = K.zero := by
        rw [h]
        lib_ring

end

end AbelL2

#print axioms AbelL2.norm_lin
#print axioms AbelL2.sq_zero
#print axioms AbelL2.l2_no_y
