/-
  lib/PellNat.lean — T46 shared library: infinitely many solutions of the Pell equation x^2 = D y^2 + 1 in
  natural numbers, from a = b + 1 with a^2 = D + 1 (so the fundamental-type solution is (a, 1)):
    pell          the chain (1, 0), (a, 1), ...: x' = a x + D y, y' = x + a y
    pell_sol      x_n^2 = D y_n^2 + 1
    pell_x_pos    x_n = u + 1 for some u
    pell_y_grow   y_n + 1 ≤ y_(n+1),  hence  n ≤ y_n
    demo_pell2    a = 3, D = 8: (17, 6), (99, 35)
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lib.Semi

namespace LibPellNat

/-- The solution chain from (1, 0). -/
def pell (a D : Nat) : Nat → Nat × Nat
  | 0 => (1, 0)
  | n + 1 => (a * (pell a D n).1 + D * (pell a D n).2, (pell a D n).1 + a * (pell a D n).2)

theorem pell_step (a D x y : Nat) (h : a * a = D + 1) (hx : x * x = D * (y * y) + 1) :
    (a * x + D * y) * (a * x + D * y) = D * ((x + a * y) * (x + a * y)) + 1 := by
  have e1 : (a * x + D * y) * (a * x + D * y) = (a * a) * (x * x) + 2 * a * D * x * y + D * D * (y * y) := by lib_nat
  have e2 : D * ((x + a * y) * (x + a * y)) + 1 = D * (x * x) + 2 * a * D * x * y + D * (a * a) * (y * y) + 1 := by lib_nat
  rw [e1, e2, h, hx]; lib_nat

/-- **Every member of the chain solves x^2 = D y^2 + 1.** -/
theorem pell_sol (a D : Nat) (h : a * a = D + 1) : ∀ n,
    (pell a D n).1 * (pell a D n).1 = D * ((pell a D n).2 * (pell a D n).2) + 1
  | 0 => by show 1 * 1 = D * (0 * 0) + 1; lib_nat
  | n + 1 => pell_step a D _ _ h (pell_sol a D h n)

theorem pell_x_pos (b D : Nat) : ∀ n, ∃ u, (pell (b + 1) D n).1 = u + 1
  | 0 => ⟨0, rfl⟩
  | n + 1 => by
    obtain ⟨u, hu⟩ := pell_x_pos b D n
    refine ⟨b * u + b + u + D * (pell (b + 1) D n).2, ?_⟩
    show (b + 1) * (pell (b + 1) D n).1 + D * (pell (b + 1) D n).2 = _
    rw [hu]; lib_nat

theorem pell_y_grow (b D n : Nat) : (pell (b + 1) D n).2 + 1 ≤ (pell (b + 1) D (n + 1)).2 := by
  obtain ⟨u, hu⟩ := pell_x_pos b D n
  show _ ≤ (pell (b + 1) D n).1 + (b + 1) * (pell (b + 1) D n).2
  rw [hu]
  exact Nat.le.intro (show (pell (b + 1) D n).2 + 1 + (u + b * (pell (b + 1) D n).2)
    = u + 1 + (b + 1) * (pell (b + 1) D n).2 by lib_nat)

/-- **The chain is unbounded: n ≤ y_n**, so the solutions are pairwise distinct. -/
theorem pell_y_ge (b D : Nat) : ∀ n, n ≤ (pell (b + 1) D n).2
  | 0 => Nat.zero_le _
  | n + 1 => Nat.le_trans (Nat.succ_le_succ (pell_y_ge b D n)) (pell_y_grow b D n)

theorem demo_pell2 : pell 3 8 2 = (17, 6) ∧ pell 3 8 3 = (99, 35) := by decide

end LibPellNat

#print axioms LibPellNat.pell_step
#print axioms LibPellNat.pell_sol
#print axioms LibPellNat.pell_x_pos
#print axioms LibPellNat.pell_y_grow
#print axioms LibPellNat.pell_y_ge
#print axioms LibPellNat.demo_pell2
