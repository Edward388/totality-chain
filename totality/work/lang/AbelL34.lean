/-
  lang/AbelL34 — LGL Shimura step, piece E5 (curve case: the Riemann–Roch spaces L(3O) and L(4O)). A function
  φ = A(x) + B(x) y with A = a_0 + a_1 x + c x^2, B = b_0 + b_1 x on y^2 = f(x) = x^3 + a_2 x^2 + a_4 x + a_6 has norm
      N(φ) = A^2 − B^2 f = −b_1^2 x^5 + (c^2 − 2 b_0 b_1 − b_1^2 a_2) x^4 + (2 a_1 c − b_0^2 − 2 b_0 b_1 a_2 − b_1^2 a_4) x^3
             + (a_1^2 + 2 a_0 c − b_0^2 a_2 − 2 b_0 b_1 a_4 − b_1^2 a_6) x^2 + (2 a_0 a_1 − b_0^2 a_4 − 2 b_0 b_1 a_6) x
             + a_0^2 − b_0^2 a_6                                                                (norm_quad)
  and its pole order at O is the x-degree of N(φ). So over a field datum: a pole of order at most 4 forces b_1 = 0
  (l4_no_xy: L(4O) = span(1, x, y, x^2)), and a pole of order at most 3 forces b_1 = 0 and then c = 0
  (l3_span: L(3O) = span(1, x, y)) — with lang/AbelL1, lang/AbelL2 the dimension count ℓ(nO) = n for n ≤ 4.
    norm_quad, l4_no_xy, l3_span
  Lean 4 core plus lang/AbelL2; proofs by hand (lib_ring), no axioms.
-/
import lang.AbelL2

namespace AbelL34

open DetChain LibRing ChordThird ChordPoint ChordGroup AbelL2

section
variable {R : Type} (K : CRing R)

/-- **the norm of (a_0 + a_1 x + c x^2) + (b_0 + b_1 x) y.** -/
theorem norm_quad (a0 a1 c b0 b1 a2 a4 a6 x y : R) (hy : K.mul y y = gc K a2 a4 a6 x) :
    K.mul (K.add (K.add (K.add a0 (K.mul a1 x)) (K.mul c (K.mul x x))) (K.mul (K.add b0 (K.mul b1 x)) y))
      (K.add (K.add (K.add a0 (K.mul a1 x)) (K.mul c (K.mul x x))) (K.neg (K.mul (K.add b0 (K.mul b1 x)) y)))
    = K.add (K.add (K.add (K.add (K.add
        (K.neg (K.mul (K.mul b1 b1) (K.mul (K.mul x x) (K.mul x (K.mul x x)))))
        (K.mul (K.add (K.add (K.mul c c) (K.neg (K.add (K.mul b0 b1) (K.mul b0 b1)))) (K.neg (K.mul (K.mul b1 b1) a2)))
          (K.mul (K.mul x x) (K.mul x x))))
        (K.mul (K.add (K.add (K.add (K.add (K.mul a1 c) (K.mul a1 c)) (K.neg (K.mul b0 b0)))
          (K.neg (K.mul (K.add (K.mul b0 b1) (K.mul b0 b1)) a2))) (K.neg (K.mul (K.mul b1 b1) a4))) (K.mul x (K.mul x x))))
        (K.mul (K.add (K.add (K.add (K.add (K.mul a1 a1) (K.add (K.mul a0 c) (K.mul a0 c))) (K.neg (K.mul (K.mul b0 b0) a2)))
          (K.neg (K.mul (K.add (K.mul b0 b1) (K.mul b0 b1)) a4))) (K.neg (K.mul (K.mul b1 b1) a6))) (K.mul x x)))
        (K.mul (K.add (K.add (K.add (K.mul a0 a1) (K.mul a0 a1)) (K.neg (K.mul (K.mul b0 b0) a4)))
          (K.neg (K.mul (K.add (K.mul b0 b1) (K.mul b0 b1)) a6))) x))
        (K.add (K.mul a0 a0) (K.neg (K.mul (K.mul b0 b0) a6))) := by
  have e : K.mul (K.add (K.add (K.add a0 (K.mul a1 x)) (K.mul c (K.mul x x))) (K.mul (K.add b0 (K.mul b1 x)) y))
      (K.add (K.add (K.add a0 (K.mul a1 x)) (K.mul c (K.mul x x))) (K.neg (K.mul (K.add b0 (K.mul b1 x)) y)))
      = K.add (K.mul (K.add (K.add a0 (K.mul a1 x)) (K.mul c (K.mul x x))) (K.add (K.add a0 (K.mul a1 x)) (K.mul c (K.mul x x))))
        (K.neg (K.mul (K.mul (K.add b0 (K.mul b1 x)) (K.add b0 (K.mul b1 x))) (K.mul y y))) := by
    lib_ring
  rw [e, hy]
  unfold gc
  lib_ring

/-- **L(4O) has no x y: a vanishing x^5-coefficient forces b_1 = 0.** -/
theorem l4_no_xy (F : FD K) (b1 : R) (h : K.neg (K.mul b1 b1) = K.zero) : b1 = K.zero :=
  l2_no_y K F b1 h

theorem sub0 (c b0 a2 : R) : K.add (K.add (K.mul c c) (K.neg (K.add (K.mul b0 K.zero) (K.mul b0 K.zero))))
    (K.neg (K.mul (K.mul K.zero K.zero) a2)) = K.mul c c := by lib_ring

/-- **L(3O) = span(1, x, y): vanishing x^5- and x^4-coefficients force b_1 = 0 and c = 0.** -/
theorem l3_span (F : FD K) (c b0 b1 a2 : R) (h5 : K.neg (K.mul b1 b1) = K.zero)
    (h4 : K.add (K.add (K.mul c c) (K.neg (K.add (K.mul b0 b1) (K.mul b0 b1)))) (K.neg (K.mul (K.mul b1 b1) a2)) = K.zero) :
    b1 = K.zero ∧ c = K.zero := by
  have hb : b1 = K.zero := l2_no_y K F b1 h5
  refine ⟨hb, ?_⟩
  apply sq_zero K F c
  rw [hb, sub0 K c b0 a2] at h4
  exact h4

end

end AbelL34

#print axioms AbelL34.norm_quad
#print axioms AbelL34.l4_no_xy
#print axioms AbelL34.sub0
#print axioms AbelL34.l3_span
