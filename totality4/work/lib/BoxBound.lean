/-
  lib/BoxBound.lean — T46 shared library (G2436, for agent1 T48 (a(n) as a finite sum)):
  elements of norm n lie in a box: for N(x, y) = x² + xy + Ky² = n with d = 4K − 1 ≥ 7,
    four_norm     4 N(x, y) = (2x + y)² + d y²       (Nat form via natAbs)
    le_sq         u ≤ u²
    box_y         |y| ≤ n
    box_t         |2x + y| ≤ 4n
    box_x         |x| ≤ 2n           (from 4K N = (2Ky + x)² + d x²)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormCS

namespace LibBoxBound
open LibInt LibNormCS

theorem four_norm (K x y : Int) : 4 * N K x y = (2 * x + y) * (2 * x + y) + (4 * K - 1) * (y * y) := by
  unfold N; lib_int

/-- Nat form: 4n = u² + d v² with u = |2x + y|, v = |y|. -/
theorem four_norm_nat (k : Nat) (x y : Int) (n : Nat) (h : N ((k + 2 : Nat) : Int) x y = (n : Int)) :
    4 * n = (2 * x + y).natAbs * (2 * x + y).natAbs + (4 * k + 7) * (y.natAbs * y.natAbs) := by
  apply Int.ofNat.inj
  have e1 : (((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int) = (2 * x + y) * (2 * x + y) := Int.natAbs_mul_self
  have e2 : ((y.natAbs * y.natAbs : Nat) : Int) = y * y := Int.natAbs_mul_self
  show ((4 : Nat) : Int) * (n : Int) = (((2 * x + y).natAbs * (2 * x + y).natAbs : Nat) : Int) +
    ((4 * k + 7 : Nat) : Int) * ((y.natAbs * y.natAbs : Nat) : Int)
  rw [e1, e2, ← h]
  have := four_norm ((k + 2 : Nat) : Int) x y
  show (4 : Int) * N ((k + 2 : Nat) : Int) x y = _
  rw [this]
  show (2 * x + y) * (2 * x + y) + (4 * ((k : Int) + 2) - 1) * (y * y) =
    (2 * x + y) * (2 * x + y) + (4 * (k : Int) + 7) * (y * y)
  lib_int

theorem le_sq : ∀ u : Nat, u ≤ u * u
  | 0 => Nat.le_refl 0
  | s + 1 => by
    show s + 1 ≤ (s + 1) * s + (s + 1)
    exact Nat.le_add_left (s + 1) ((s + 1) * s)

/-- **|y| ≤ n.** -/
theorem box_y (k : Nat) (x y : Int) (n : Nat) (h : N ((k + 2 : Nat) : Int) x y = (n : Int)) : y.natAbs ≤ n := by
  have e := four_norm_nat k x y n h
  have h4 : 4 * (y.natAbs * y.natAbs) ≤ 4 * n := by
    rw [e]
    have : (4 * k + 7) * (y.natAbs * y.natAbs) = 4 * (y.natAbs * y.natAbs) + ((4 * k + 3) * (y.natAbs * y.natAbs)) := by lib_nat
    rw [this]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ ((2 * x + y).natAbs * (2 * x + y).natAbs))
  exact Nat.le_trans (le_sq _) (Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 4))

/-- **|2x + y| ≤ 4n.** -/
theorem box_t (k : Nat) (x y : Int) (n : Nat) (h : N ((k + 2 : Nat) : Int) x y = (n : Int)) :
    (2 * x + y).natAbs ≤ 4 * n := by
  rw [four_norm_nat k x y n h]
  exact Nat.le_trans (le_sq _) (Nat.le_add_right _ _)

theorem fourK_norm (K x y : Int) : 4 * K * N K x y = (2 * K * y + x) * (2 * K * y + x) + (4 * K - 1) * (x * x) := by
  unfold N; lib_int

/-- **|x| ≤ 2n.** -/
theorem box_x (k : Nat) (x y : Int) (n : Nat) (h : N ((k + 2 : Nat) : Int) x y = (n : Int)) : x.natAbs ≤ 2 * n := by
  have e : (4 * k + 8) * n = (2 * ((k + 2 : Nat) : Int) * y + x).natAbs * (2 * ((k + 2 : Nat) : Int) * y + x).natAbs
      + (4 * k + 7) * (x.natAbs * x.natAbs) := by
    apply Int.ofNat.inj
    have e1 : (((2 * ((k + 2 : Nat) : Int) * y + x).natAbs * (2 * ((k + 2 : Nat) : Int) * y + x).natAbs : Nat) : Int)
        = (2 * ((k + 2 : Nat) : Int) * y + x) * (2 * ((k + 2 : Nat) : Int) * y + x) := Int.natAbs_mul_self
    have e2 : ((x.natAbs * x.natAbs : Nat) : Int) = x * x := Int.natAbs_mul_self
    show ((4 * k + 8 : Nat) : Int) * (n : Int) = (((2 * ((k + 2 : Nat) : Int) * y + x).natAbs *
      (2 * ((k + 2 : Nat) : Int) * y + x).natAbs : Nat) : Int) + ((4 * k + 7 : Nat) : Int) * ((x.natAbs * x.natAbs : Nat) : Int)
    rw [e1, e2, ← h]
    have := fourK_norm ((k + 2 : Nat) : Int) x y
    show (4 * (k : Int) + 8) * N ((k + 2 : Nat) : Int) x y = _
    have e3 : (4 * (k : Int) + 8) * N ((k + 2 : Nat) : Int) x y = 4 * ((k + 2 : Nat) : Int) * N ((k + 2 : Nat) : Int) x y := by
      show (4 * (k : Int) + 8) * N ((k + 2 : Nat) : Int) x y = 4 * ((k : Int) + 2) * N ((k + 2 : Nat) : Int) x y
      lib_int
    rw [e3, this]
    show (2 * ((k : Int) + 2) * y + x) * (2 * ((k : Int) + 2) * y + x) + (4 * ((k : Int) + 2) - 1) * (x * x) =
      (2 * ((k : Int) + 2) * y + x) * (2 * ((k : Int) + 2) * y + x) + (4 * (k : Int) + 7) * (x * x)
    lib_int
  have h1 : (4 * k + 7) * (x.natAbs * x.natAbs) ≤ (4 * k + 7) * (2 * n) := by
    have h2 : (4 * k + 7) * (x.natAbs * x.natAbs) ≤ (4 * k + 8) * n := by
      rw [e]; exact Nat.le_add_left _ _
    have h3 : (4 * k + 8) * n ≤ (4 * k + 7) * (2 * n) := by
      have : (4 * k + 7) * (2 * n) = (4 * k + 8) * n + (4 * k + 6) * n := by lib_nat
      rw [this]; exact Nat.le_add_right _ _
    exact Nat.le_trans h2 h3
  exact Nat.le_trans (le_sq _) (Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos (4 * k + 6)))

end LibBoxBound

#print axioms LibBoxBound.four_norm
#print axioms LibBoxBound.four_norm_nat
#print axioms LibBoxBound.le_sq
#print axioms LibBoxBound.box_y
#print axioms LibBoxBound.box_t
#print axioms LibBoxBound.box_x

#print axioms LibBoxBound.fourK_norm
