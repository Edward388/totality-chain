/-
  bsd/HalfCheck5.lean — T39 cycle 199: the halves of cycle 196 double back to the found points.

  Lean 4 core plus lib/RingTac, rfl. On y² = x³ − n²x, the tangent slope λ = (3x² − n²)/(2y) gives
  x(2Q) = λ² − 2x, and
      dbl_x     (3x² − n²)² − 8x·y² = (x² + n²)²     (every commutative ring, from y² = x³ − n²x)
  so x(2Q) = (x² + n²)² / (4y²). With Q = (a_Q/b_Q², c_Q/b_Q³) and P = (a_P/b_P²) this is the integer identity
      (a_Q² + n² b_Q⁴)² · b_P² = a_P · 4 c_Q² b_Q²                                          (dbl_ok)
  checked for n = 806, 957, 966: P = 2Q, so the generators have ĥ(Q) = ĥ(P)/4 and #Ш_an = 1 (BSD_LOG cycle 196).
-/
import lib.RingTac

namespace HalfCheck5
open DetChain LibRing

variable {R : Type} (K : CRing R)

/-- **Doubling on the congruent curve, x-coordinate.** -/
theorem dbl_x (x y n : R) (h : K.mul y y = sub K (K.mul x (K.mul x x)) (K.mul (K.mul n n) x)) :
    sub K (K.mul (sub K (K.mul (K.add K.one (K.add K.one K.one)) (K.mul x x)) (K.mul n n))
               (sub K (K.mul (K.add K.one (K.add K.one K.one)) (K.mul x x)) (K.mul n n)))
          (K.mul (K.add (K.add K.one K.one) (K.add (K.add K.one K.one) (K.add (K.add K.one K.one) (K.add K.one K.one))))
            (K.mul x (K.mul y y)))
      = K.mul (K.add (K.mul x x) (K.mul n n)) (K.add (K.mul x x) (K.mul n n)) := by
  rw [h]; lib_ring

def rows : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(806, 1651225, 42, 3038, 1, 161448), (966, 284089, 10, 11109, 1, 1166445), (957, 734449, 20, 27753, 2, 4579245)]

theorem dbl_ok : rows.all (fun (n, aP, bP, aQ, bQ, cQ) =>
    Nat.beq ((aQ * aQ + n * n * (bQ * bQ * bQ * bQ)) * (aQ * aQ + n * n * (bQ * bQ * bQ * bQ)) * (bP * bP))
      (aP * (4 * (cQ * cQ) * (bQ * bQ)))) = true := rfl

end HalfCheck5

#print axioms HalfCheck5.dbl_x
#print axioms HalfCheck5.dbl_ok
