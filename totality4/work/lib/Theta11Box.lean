/-
  lib/Theta11Box.lean — T46 shared library (G2097): every representation x² + xy + 3y² = n < 60 lies in the box
  |x| ≤ 8, |y| ≤ 4, so the box counts LibTheta11Sq.cntBox 11 n are the full representation numbers.

    four_Q, twelve_Q   4Q = (2x + y)² + 11y²,   12Q = 11x² + (x + 6y)²
    sq_split           c·Q = A² + k·B² (Int) with Q = n  ⇒  |A|² + k|B|² = c·n  (Nat)
    small_sq           k·v² ≤ c·n,  c·n < k·(b+1)²  ⇒  v ≤ b
    box60              Q x y = n < 60  ⇒  |x| ≤ 8 ∧ |y| ≤ 4
  Lean 4 core only, proofs by hand (natAbs, Nat order), no axioms.
-/
import lib.Theta11Sq

namespace LibTheta11Box
open LibTheta11Sq

theorem four_Q (x y : Int) : 4 * Q x y = (2 * x + y) * (2 * x + y) + 11 * (y * y) := by
  unfold Q; lib_int

theorem twelve_Q (x y : Int) : 12 * Q x y = 11 * (x * x) + (x + 6 * y) * (x + 6 * y) := by
  unfold Q; lib_int

theorem sq_split (c k : Nat) (A B q : Int) (n : Nat) (hq : q = (n : Int))
    (h : (c : Int) * q = A * A + (k : Int) * (B * B)) :
    A.natAbs * A.natAbs + k * (B.natAbs * B.natAbs) = c * n := by
  rw [hq, ← Int.natAbs_mul_self (a := A), ← Int.natAbs_mul_self (a := B)] at h
  exact (Int.ofNat.inj h).symm

theorem small_sq (k c n v b : Nat) (h : k * (v * v) ≤ c * n) (hb : c * n < k * ((b + 1) * (b + 1))) : v ≤ b := by
  cases Nat.lt_or_ge b v with
  | inl hv =>
    have h1 : (b + 1) * (b + 1) ≤ v * v := Nat.mul_le_mul hv hv
    have h2 : k * ((b + 1) * (b + 1)) ≤ k * (v * v) := Nat.mul_le_mul (Nat.le_refl k) h1
    exact absurd (Nat.lt_of_lt_of_le hb (Nat.le_trans h2 h)) (Nat.lt_irrefl _)
  | inr hv => exact hv

/-- **The box is large enough.** -/
theorem box60 (x y : Int) (n : Nat) (h : Q x y = (n : Int)) (hn : n < 60) : x.natAbs ≤ 8 ∧ y.natAbs ≤ 4 := by
  have e4 := sq_split 4 11 (2 * x + y) y (Q x y) n h (four_Q x y)
  have e12 := sq_split 12 11 (x + 6 * y) x (Q x y) n h (by show (12 : Int) * Q x y = (x + 6 * y) * (x + 6 * y) + 11 * (x * x); unfold Q; lib_int)
  have hn4 : 4 * n < 11 * (5 * 5) := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide)
  have hn12 : 12 * n < 11 * (9 * 9) := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn (by decide)) (by decide)
  refine ⟨small_sq 11 12 n x.natAbs 8 ?_ hn12, small_sq 11 4 n y.natAbs 4 ?_ hn4⟩
  · rw [← e12]; exact Nat.le_add_left _ _
  · rw [← e4]; exact Nat.le_add_left _ _

end LibTheta11Box

#print axioms LibTheta11Box.four_Q
#print axioms LibTheta11Box.twelve_Q
#print axioms LibTheta11Box.sq_split
#print axioms LibTheta11Box.small_sq
#print axioms LibTheta11Box.box60
