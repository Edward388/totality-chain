/-
  hodge/Cyc14Alg.lean — T41 (goal G867a, step 1): the ring part of "a prime divisor of Φ₁₄(x) is 1 mod 14".
  In any commutative ring, with Φ₁₄(x) = 1 − x + x² − x³ + x⁴ − x⁵ + x⁶:
    seven_neg   Φ₁₄(x) = 0 ⇒ x⁷ = −1             ((x + 1)·Φ₁₄(x) = x⁷ + 1)
    fourteen    Φ₁₄(x) = 0 ⇒ x¹⁴ = 1
    reduce      x^r = 1, x¹⁴ = 1, r·a = 14·b + g ⇒ x^g = 1
    not_one     Φ₁₄(x) = 0, x = 1 ⇒ 2 = 0
    not_sq_one  Φ₁₄(x) = 0, x² = 1 ⇒ 7 = 0
    ord14       Φ₁₄(x) = 0, 2 ≠ 0, 7 ≠ 0, r < 14, x^r = 1 ⇒ r = 0
  (so the order of x is exactly 14). Lean 4 core plus lib/Fermat, lib/Euler.
-/
import lib.Fermat
import lib.Euler

namespace Cyc14Alg
open DetChain LibRing

section Gen
variable {R : Type} (K : CRing R)

/-- Φ₁₄(x) written out. -/
def phi14 (x : R) : R :=
  K.add (K.add (K.add (K.add (K.add (K.add K.one (K.neg x)) (K.mul x x)) (K.neg (K.mul (K.mul x x) x)))
    (K.mul (K.mul (K.mul x x) x) x)) (K.neg (K.mul (K.mul (K.mul (K.mul x x) x) x) x)))
    (K.mul (K.mul (K.mul (K.mul (K.mul x x) x) x) x) x)

theorem seven_neg (x : R) (h : phi14 K x = K.zero) : pw K x 7 = K.neg K.one := by
  have e : K.add (pw K x 7) K.one = K.mul (K.add x K.one) (phi14 K x) := by
    show K.add (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) x) x) x) x) x) x) K.one = _
    unfold phi14; lib_ring
  rw [h] at e
  have e2 : K.add (pw K x 7) K.one = K.zero := by rw [e]; lib_ring
  calc pw K x 7 = K.add (K.add (pw K x 7) K.one) (K.neg K.one) := by lib_ring
    _ = K.neg K.one := by rw [e2]; lib_ring

theorem fourteen (x : R) (h : phi14 K x = K.zero) : pw K x 14 = K.one := by
  have e : pw K x 14 = K.mul (pw K x 7) (pw K x 7) := LibEuler.pw_add_r K x 7 7
  rw [e, seven_neg K x h]; lib_ring

theorem reduce (x : R) (r a b g : Nat) (hr : pw K x r = K.one) (h14 : pw K x 14 = K.one)
    (e : r * a = 14 * b + g) : pw K x g = K.one := by
  have l : pw K x (r * a) = K.one := by rw [LibEuler.pw_mul_r K x r a, hr, LibFermat.pw_one]
  have m : pw K x (14 * b + g) = pw K x g := by
    rw [LibEuler.pw_add_r K x (14 * b) g, LibEuler.pw_mul_r K x 14 b, h14, LibFermat.pw_one]; lib_ring
  rw [← m, ← e]; exact l

theorem not_one (x : R) (h : phi14 K x = K.zero) (h1 : x = K.one) : castN K 2 = K.zero := by
  have s := seven_neg K x h
  rw [h1, LibFermat.pw_one] at s
  show K.add K.one (K.add K.one K.zero) = K.zero
  calc K.add K.one (K.add K.one K.zero) = K.add K.one K.one := by lib_ring
    _ = K.add K.one (K.neg K.one) := by rw [← s]
    _ = K.zero := by lib_ring

theorem not_sq_one (x : R) (h : phi14 K x = K.zero) (h2 : pw K x 2 = K.one) : castN K 7 = K.zero := by
  have s := seven_neg K x h
  have e7 : pw K x 7 = x := by
    have : pw K x 7 = K.mul (K.mul (K.mul (pw K x 2) (pw K x 2)) (pw K x 2)) x := by
      show K.mul (K.mul (K.mul (K.mul (K.mul (K.mul (K.mul K.one x) x) x) x) x) x) x
        = K.mul (K.mul (K.mul (K.mul (K.mul K.one x) x) (K.mul (K.mul K.one x) x)) (K.mul (K.mul K.one x) x)) x
      lib_ring
    rw [this, h2]; lib_ring
  rw [e7] at s
  rw [s] at h
  have e : castN K 7 = phi14 K (K.neg K.one) := by
    show K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one (K.add K.one K.zero)))))) = _
    unfold phi14; lib_ring
  rw [e]; exact h

theorem ord14 (x : R) (h : phi14 K x = K.zero) (h2 : castN K 2 ≠ K.zero) (h7 : castN K 7 ≠ K.zero)
    (r : Nat) (hr : r < 14) (hx : pw K x r = K.one) : r = 0 := by
  have h14 := fourteen K x h
  have g1 : pw K x 1 = K.one → False := fun e =>
    h2 (not_one K x h (by have : pw K x 1 = K.mul K.one x := rfl; rw [this] at e; rw [← e]; lib_ring))
  have g2 : pw K x 2 = K.one → False := fun e => h7 (not_sq_one K x h e)
  have g7 : pw K x 7 = K.one → False := fun e => by
    have s := seven_neg K x h
    rw [e] at s
    apply h2
    show K.add K.one (K.add K.one K.zero) = K.zero
    calc K.add K.one (K.add K.one K.zero) = K.add K.one K.one := by lib_ring
      _ = K.add K.one (K.neg K.one) := by rw [← s]
      _ = K.zero := by lib_ring
  match r, hr, hx with
  | 0, _, _ => rfl
  | 1, _, e => exact (g1 e).elim
  | 2, _, e => exact (g2 e).elim
  | 3, _, e => exact (g1 (reduce K x 3 5 1 1 e h14 rfl)).elim
  | 4, _, e => exact (g2 (reduce K x 4 4 1 2 e h14 rfl)).elim
  | 5, _, e => exact (g1 (reduce K x 5 3 1 1 e h14 rfl)).elim
  | 6, _, e => exact (g2 (reduce K x 6 5 2 2 e h14 rfl)).elim
  | 7, _, e => exact (g7 e).elim
  | 8, _, e => exact (g2 (reduce K x 8 2 1 2 e h14 rfl)).elim
  | 9, _, e => exact (g1 (reduce K x 9 11 7 1 e h14 rfl)).elim
  | 10, _, e => exact (g2 (reduce K x 10 3 2 2 e h14 rfl)).elim
  | 11, _, e => exact (g1 (reduce K x 11 9 7 1 e h14 rfl)).elim
  | 12, _, e => exact (g2 (reduce K x 12 6 5 2 e h14 rfl)).elim
  | 13, _, e => exact (g1 (reduce K x 13 13 12 1 e h14 rfl)).elim
  | n + 14, hr, _ => exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 14 n) hr) (Nat.lt_irrefl 14)

end Gen
end Cyc14Alg

#print axioms Cyc14Alg.seven_neg
#print axioms Cyc14Alg.fourteen
#print axioms Cyc14Alg.reduce
#print axioms Cyc14Alg.not_one
#print axioms Cyc14Alg.not_sq_one
#print axioms Cyc14Alg.ord14
