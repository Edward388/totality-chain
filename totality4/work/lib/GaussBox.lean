/-
  lib/GaussBox.lean — T46 shared library (G1515e, Jacobi's two-square formula): the full-plane count r₂ on a box.

    dd n X      (X − n)² for X ≤ 2n, written in Nat ((X − n)² + (n − X)², one of them 0)
    R2 n        #{(X, Y) ∈ [0, 2n]² : dd X + dd Y = n}   (= r₂(n), the lattice points x² + y² = n, x = X − n, y = Y − n)
    S1_append   Σ_{a < A+B} g = Σ_{a < A} g + Σ_{j < B} g(A + j)
    r2_eq_4q_upto_40   R2 n = 4·Q n for 1 ≤ n ≤ 40 (decide)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TwoSqP1

namespace LibGaussBox
open LibSumScale

def dd (n X : Nat) : Nat := (X - n) * (X - n) + (n - X) * (n - X)

def R2 (n : Nat) : Nat :=
  S1 (fun X => S1 (fun Y => cond (Nat.beq (dd n X + dd n Y) n) 1 0) (n + n + 1)) (n + n + 1)

theorem S1_append (g : Nat → Nat) (A : Nat) : ∀ B, S1 g (A + B) = S1 g A + S1 (fun j => g (A + j)) B
  | 0 => rfl
  | B + 1 => by
    show S1 g (A + B) + g (A + B) = S1 g A + (S1 (fun j => g (A + j)) B + g (A + B))
    rw [S1_append g A B]; lib_nat

def chk4 : Nat → Bool
  | 0 => true
  | n + 1 => chk4 n && Nat.beq (R2 (n + 1)) (4 * LibTwoSqCount.Q (n + 1))

set_option maxRecDepth 100000 in
theorem r2_eq_4q_upto_40 : chk4 40 = true := rfl

end LibGaussBox

#print axioms LibGaussBox.S1_append
#print axioms LibGaussBox.r2_eq_4q_upto_40
