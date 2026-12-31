/-
  lang/AbelL5 — LGL Shimura step, piece E5 (curve case: the Riemann–Roch space L(5O)). A function φ = A(x) + B(x) y with
  A = u_0 + u_1 x + u_2 x^2 + u_3 x^3, B = b_0 + b_1 x on y^2 = f(x) = x^3 + p x^2 + r x + s has norm
      N(φ) = A^2 − B^2 f = Σ_(k ≤ 6) n_k x^k,   n_6 = u_3^2,  n_5 = 2 u_2 u_3 − b_1^2, …                (norm_cubic)
  and its pole order at O is the x-degree of N(φ) (x: pole 2, y: pole 3). So a pole of order at most 5 forces u_3^2 = 0,
  and over a field datum u_3 = 0 (l5_span): L(5O) = span(1, x, y, x^2, x y), continuing ℓ(nO) = n
  (lang/AbelL2, lang/AbelL34) to n = 5.
    norm_cubic, l5_span
  Lean 4 core plus lang/AbelL2; proofs by hand (lib_ring), no axioms.
-/
import lang.AbelL2

namespace AbelL5

open DetChain LibRing ChordThird ChordPoint ChordGroup AbelL2

section
variable {R : Type} (K : CRing R)

/-- **the norm of (u_0 + u_1 x + u_2 x^2 + u_3 x^3) + (b_0 + b_1 x) y, coefficient by coefficient.** -/
theorem norm_cubic (u0 u1 u2 u3 b0 b1 p r s x y : R) (hy : K.mul y y = gc K p r s x) :
    K.mul (K.add (K.add (K.add (K.add u0 (K.mul u1 x)) (K.mul u2 (K.mul x x))) (K.mul u3 (K.mul x (K.mul x x)))) (K.mul (K.add b0 (K.mul b1 x)) y)) (K.add (K.add (K.add (K.add u0 (K.mul u1 x)) (K.mul u2 (K.mul x x))) (K.mul u3 (K.mul x (K.mul x x)))) (K.neg (K.mul (K.add b0 (K.mul b1 x)) y)))
    = (K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul u0 u0) (K.neg (K.mul (K.mul b0 b0) s))) (K.mul (K.add (K.add (K.mul u0 u1) (K.mul u0 u1)) (K.neg (K.add (K.mul (K.mul b0 b0) r) (K.mul (K.add (K.mul b0 b1) (K.mul b0 b1)) s)))) x)) (K.mul (K.add (K.add (K.mul u1 u1) (K.add (K.mul u0 u2) (K.mul u0 u2))) (K.neg (K.add (K.add (K.mul (K.mul b0 b0) p) (K.mul (K.add (K.mul b0 b1) (K.mul b0 b1)) r)) (K.mul (K.mul b1 b1) s)))) (K.mul x x))) (K.mul (K.add (K.add (K.add (K.mul u0 u3) (K.mul u0 u3)) (K.add (K.mul u1 u2) (K.mul u1 u2))) (K.neg (K.add (K.add (K.mul b0 b0) (K.mul (K.add (K.mul b0 b1) (K.mul b0 b1)) p)) (K.mul (K.mul b1 b1) r)))) (K.mul x (K.mul x x)))) (K.mul (K.add (K.add (K.mul u2 u2) (K.add (K.mul u1 u3) (K.mul u1 u3))) (K.neg (K.add (K.add (K.mul b0 b1) (K.mul b0 b1)) (K.mul (K.mul b1 b1) p)))) (K.mul x (K.mul x (K.mul x x))))) (K.mul (K.add (K.add (K.mul u2 u3) (K.mul u2 u3)) (K.neg (K.mul b1 b1))) (K.mul x (K.mul x (K.mul x (K.mul x x)))))) (K.mul (K.mul u3 u3) (K.mul x (K.mul x (K.mul x (K.mul x (K.mul x x))))))) := by
  have e : K.mul (K.add (K.add (K.add (K.add u0 (K.mul u1 x)) (K.mul u2 (K.mul x x))) (K.mul u3 (K.mul x (K.mul x x)))) (K.mul (K.add b0 (K.mul b1 x)) y)) (K.add (K.add (K.add (K.add u0 (K.mul u1 x)) (K.mul u2 (K.mul x x))) (K.mul u3 (K.mul x (K.mul x x)))) (K.neg (K.mul (K.add b0 (K.mul b1 x)) y)))
      = K.add (K.mul (K.add (K.add (K.add u0 (K.mul u1 x)) (K.mul u2 (K.mul x x))) (K.mul u3 (K.mul x (K.mul x x)))) (K.add (K.add (K.add u0 (K.mul u1 x)) (K.mul u2 (K.mul x x))) (K.mul u3 (K.mul x (K.mul x x))))) (K.neg (K.mul (K.mul (K.add b0 (K.mul b1 x)) (K.add b0 (K.mul b1 x))) (K.mul y y))) := by
    lib_ring
  rw [e, hy]
  unfold gc
  lib_ring

/-- **L(5O) has no x^3: a vanishing x^6-coefficient of the norm forces u_3 = 0.** -/
theorem l5_span (F : FD K) (u3 : R) (h : K.mul u3 u3 = K.zero) : u3 = K.zero :=
  sq_zero K F u3 h

end

end AbelL5

#print axioms AbelL5.norm_cubic
#print axioms AbelL5.l5_span
