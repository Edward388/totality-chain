/-
  lang/ChordKummer — LGL Shimura step, piece E10 (the x-coordinates of P + Q and P − Q depend only on x(P), x(Q): the
  Kummer formulas, first step of the x-only route to associativity). For P = (x_1, y_1), Q = (x_2, y_2) on
  y^2 = f(x) = x^3 + a_2 x^2 + a_4 x + a_6 with d (x_1 − x_2) = 1, let x_S = x(P + Q) and x_D = x(P − Q) be the chord
  x-coordinates of lang/ChordPoint for Q and −Q = (x_2, −y_2). Then the y-coordinates cancel:
      x_S + x_D = 2 d^2 C,  C = (x_1 + x_2)(x_1 x_2 + a_4) + 2 a_2 x_1 x_2 + 2 a_6                   (kum_sum)
      x_S x_D   = d^2 B,    B = (x_1 x_2 − a_4)^2 − 4 a_6 (x_1 + x_2 + a_2)                           (kum_prod)
  Proof: expand in y_1^2, y_2^2 (sum_y, prod_y), substitute the curve equations, and absorb d (x_1 − x_2) = 1 through an
  explicit multiple of (u − 1), u = d (x_1 − x_2) (sum_key, prod_key).
    kC, kB, sum_y, prod_y, sum_key, prod_key, kum_sum, kum_prod
  Lean 4 core plus lang/ChordPoint; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordPoint

namespace ChordKummer

open DetChain LibRing ChordThird ChordPoint

section
variable {R : Type} (K : CRing R)

/-- C = (x_1 + x_2)(x_1 x_2 + a_4) + 2 a_2 x_1 x_2 + 2 a_6. -/
def kC (a2 a4 a6 x1 x2 : R) : R :=
  K.add (K.add (K.mul (K.add x1 x2) (K.add (K.mul x1 x2) a4)) (K.mul (K.add K.one K.one) (K.mul a2 (K.mul x1 x2)))) (K.mul (K.add K.one K.one) a6)

/-- B = (x_1 x_2 − a_4)^2 − 4 a_6 (x_1 + x_2 + a_2). -/
def kB (a2 a4 a6 x1 x2 : R) : R :=
  K.add (K.mul (K.add (K.mul x1 x2) (K.neg a4)) (K.add (K.mul x1 x2) (K.neg a4)))
    (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add K.one K.one)) (K.mul a6 (K.add (K.add x1 x2) a2))))

theorem sum_y (a2 x1 y1 x2 y2 d : R) :
    K.add (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2)
      = K.add (K.mul (K.mul (K.add K.one K.one) (K.mul d d)) (K.add (K.mul y1 y1) (K.mul y2 y2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add a2 x1) x2))) := by
  unfold x3 pp slope
  lib_ring

theorem prod_y (a2 x1 y1 x2 y2 d : R) :
    K.mul (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2)
      = K.add (K.add (K.mul (K.mul (K.mul d d) (K.mul d d))
            (K.mul (K.add (K.mul y1 y1) (K.neg (K.mul y2 y2))) (K.add (K.mul y1 y1) (K.neg (K.mul y2 y2)))))
          (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.add a2 x1) x2)) (K.mul (K.mul d d) (K.add (K.mul y1 y1) (K.mul y2 y2))))))
        (K.mul (K.add (K.add a2 x1) x2) (K.add (K.add a2 x1) x2)) := by
  unfold x3 pp slope
  lib_ring

theorem sum_key (a2 a4 a6 x1 x2 d : R) :
    K.add (K.mul (K.mul (K.add K.one K.one) (K.mul d d)) (K.add (fW K a2 a4 a6 x1) (fW K a2 a4 a6 x2))) (K.neg (K.mul (K.add K.one K.one) (K.add (K.add a2 x1) x2)))
      = K.add (K.mul (K.add K.one K.one) (K.mul (K.mul d d) (kC K a2 a4 a6 x1 x2)))
          (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) (K.neg K.one)) (K.mul (K.mul (K.add K.one K.one) (K.add (K.add a2 x1) x2)) (K.add (K.mul d (K.add x1 (K.neg x2))) K.one))) := by
  unfold fW gc kC
  lib_ring

theorem prod_key (a2 a4 a6 x1 x2 d : R) :
    K.add (K.add (K.mul (K.mul (K.mul d d) (K.mul d d))
          (K.mul (K.add (fW K a2 a4 a6 x1) (K.neg (fW K a2 a4 a6 x2))) (K.add (fW K a2 a4 a6 x1) (K.neg (fW K a2 a4 a6 x2)))))
        (K.neg (K.mul (K.mul (K.add K.one K.one) (K.add (K.add a2 x1) x2)) (K.mul (K.mul d d) (K.add (fW K a2 a4 a6 x1) (fW K a2 a4 a6 x2))))))
      (K.mul (K.add (K.add a2 x1) x2) (K.add (K.add a2 x1) x2))
      = K.add (K.mul (K.mul d d) (kB K a2 a4 a6 x1 x2))
          (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) (K.neg K.one))
            (K.mul (K.add (K.mul d (K.add x1 (K.neg x2))) K.one) (K.add (K.mul (K.mul d d) (K.mul (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul a2 (K.add x1 x2))) a4) (K.add (K.add (K.add (K.add (K.mul x1 x1) (K.mul x1 x2)) (K.mul x2 x2)) (K.mul a2 (K.add x1 x2))) a4))) (K.neg (K.mul (K.add (K.add a2 x1) x2) (K.add (K.add a2 x1) x2)))))) := by
  unfold fW gc kB
  lib_ring

/-- **x(P + Q) + x(P − Q) = 2 d^2 C.** -/
theorem kum_sum (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.add (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) = K.mul (K.add K.one K.one) (K.mul (K.mul d d) (kC K a2 a4 a6 x1 x2)) := by
  rw [sum_y K a2 x1 y1 x2 y2 d, h1, h2, sum_key K a2 a4 a6 x1 x2 d, hd]
  lib_ring

/-- **x(P + Q) · x(P − Q) = d^2 B.** -/
theorem kum_prod (a2 a4 a6 x1 y1 x2 y2 d : R) (h1 : K.mul y1 y1 = fW K a2 a4 a6 x1) (h2 : K.mul y2 y2 = fW K a2 a4 a6 x2)
    (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    K.mul (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (x3 K (pp K a2 (slope K y1 (K.neg y2) d)) x1 x2) = K.mul (K.mul d d) (kB K a2 a4 a6 x1 x2) := by
  rw [prod_y K a2 x1 y1 x2 y2 d, h1, h2, prod_key K a2 a4 a6 x1 x2 d, hd]
  lib_ring

end

end ChordKummer

#print axioms ChordKummer.kC
#print axioms ChordKummer.kB
#print axioms ChordKummer.sum_y
#print axioms ChordKummer.prod_y
#print axioms ChordKummer.sum_key
#print axioms ChordKummer.prod_key
#print axioms ChordKummer.kum_sum
#print axioms ChordKummer.kum_prod
