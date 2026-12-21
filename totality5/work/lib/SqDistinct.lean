/-
  lib/SqDistinct.lean — T46 shared library: squares of 1, …, m are distinct in a ring of characteristic p = 2m + 1
  without zero divisors (1 ≠ 0).
    sq_eq_cases    x² = y² ⇒ x = y ∨ x = −y
    sq_distinct    1 ≤ i < j ≤ m ⇒ i² ≠ j²
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtArtinSchreier

namespace LibSqDistinct
open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem sq_eq_cases (hK : NoZD K) (x y : R) (h : K.mul x x = K.mul y y) : x = y ∨ x = K.neg y := by
  have h0 : K.mul (K.add x (K.neg y)) (K.add x y) = K.zero := by
    have : K.mul (K.add x (K.neg y)) (K.add x y) = K.add (K.mul x x) (K.neg (K.mul y y)) := by lib_ring
    rw [this, h]; generalize K.mul y y = u; lib_ring
  cases hK _ _ h0 with
  | inl h1 =>
    refine Or.inl ?_
    have : x = K.add (K.add x (K.neg y)) y := by lib_ring
    rw [this, h1]; lib_ring
  | inr h2 =>
    refine Or.inr ?_
    have : x = K.add (K.add x y) (K.neg y) := by lib_ring
    rw [this, h2]; lib_ring

variable (m : Nat) (hp : LibZp.Prime1 (m + m)) (hc : castN K (m + m + 1) = K.zero)

include hp hc in
/-- **1 ≤ i < j ≤ m ⇒ i² ≠ j²** for p = 2m + 1. -/
theorem sq_distinct (hK : NoZD K) (h10 : K.one ≠ K.zero) (i d : Nat) (h0 : 0 < i) (hj : i + (d + 1) ≤ m) :
    K.mul (castN K i) (castN K i) ≠ K.mul (castN K (i + (d + 1))) (castN K (i + (d + 1))) := by
  intro h
  have hlt : i + (d + 1) < m + m + 1 :=
    Nat.lt_succ_of_le (Nat.le_trans hj (Nat.le_add_left m m))
  cases sq_eq_cases K hK _ _ h with
  | inl h1 => exact LibCastNChar.castN_inj K (m + m) hc hp h10 i d hlt h1
  | inr h2 =>
    have hs : castN K (i + (i + (d + 1))) = K.zero := by
      rw [LibBinom.castN_add, h2]; generalize castN K (i + (d + 1)) = u; lib_ring
    apply LibCastNChar.castN_ne K (m + m) hc hp h10 (i + (i + (d + 1)))
      (Nat.lt_of_lt_of_le h0 (Nat.le_add_right i _)) _ hs
    have hi : i ≤ m := Nat.le_trans (Nat.le_add_right i (d + 1)) hj
    have : i + (i + (d + 1)) ≤ m + m := Nat.add_le_add hi hj
    exact Nat.lt_succ_of_le this

end LibSqDistinct

#print axioms LibSqDistinct.sq_eq_cases
#print axioms LibSqDistinct.sq_distinct
