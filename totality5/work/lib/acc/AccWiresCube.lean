/-
  lib/acc/AccWiresCube.lean — T46 shared library, P vs NP cell 5' (round 744). **Explicit form of the n^(4/3) wire
  bound.** For every XOR of MOD_6 count gates computing the second count bit on n inputs with W wires there is T with
  n * n <= n + T and T * T <= 12 W^3 + 64 W^2 (wires_cube), i.e. (n^2 - n)^2 <= 12 W^3 + 64 W^2, so W >= (n^2 - n)^(2/3) / 12^(1/3)
  for large W. Derived from AccGateMerge.wires43 by elementary arithmetic.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateMerge
namespace LibAccWiresCube
set_option autoImplicit false
open LibAccDep2Sep (gsum)
open LibAccSubXor (cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccMod3Gates (sz)
open LibAccGateMerge (gF wires43)

/-- m * m <= 12 W from the top-degree bound. -/
theorem msq (m d W : Nat) (h9 : 9 ≤ m) (hd : m ≤ d + 3) (hW : LibMod.dv 3 m * d ≤ W) : m * m ≤ 12 * W := by
  have d6 : 6 ≤ d := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_trans h9 hd)))
  have m2d : m ≤ 2 * d := by
    have a : d + 3 ≤ d + d := Nat.add_le_add_left (Nat.le_trans (by decide : 3 ≤ 6) d6) d
    have b : d + d = 2 * d := by lib_nat
    rw [← b]; exact Nat.le_trans hd a
  have s := LibMod.spec 3 m
  have ml : LibMod.md 3 m < 3 := LibMod.md_lt (by decide : 0 < 3) m
  generalize LibMod.dv 3 m = q at hW s
  generalize LibMod.md 3 m = r at ml s
  have q1 : 1 ≤ q := by
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add] at s
      rw [s] at h9
      exact absurd (Nat.le_trans h9 (Nat.le_of_lt_succ ml)) (by decide)
    | succ q => exact Nat.succ_le_succ (Nat.zero_le q)
  have m6q : m ≤ 6 * q := by
    have a : m ≤ 3 * q + 2 := by rw [s]; exact Nat.add_le_add_left (Nat.le_of_lt_succ ml) _
    have b : 3 * q + 2 ≤ 3 * q + 3 * q := Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 3) (Nat.mul_le_mul_left 3 q1)) _
    have c : 3 * q + 3 * q = 6 * q := by lib_nat
    rw [← c]; exact Nat.le_trans a b
  have p := Nat.mul_le_mul m2d m6q
  have e : 2 * d * (6 * q) = 12 * (q * d) := by lib_nat
  rw [e] at p
  exact Nat.le_trans p (Nat.mul_le_mul_left 12 hW)

/-- **Explicit n^(4/3) wire bound.** -/
theorem wires_cube (n r : Nat) (S : Nat → Nat → Bool) (fm : Nat → Nat) (hfm : ∀ g, g < r → fm g < 64)
    (hC : ∀ y : Nat → Bool, xsF (gF n S fm) r y = b2f (cntB y n)) :
    ∃ T, n * n ≤ n + T ∧ T * T ≤ 12 * (gsum (fun g => sz (S g) n) r * gsum (fun g => sz (S g) n) r * gsum (fun g => sz (S g) n) r)
      + 64 * (gsum (fun g => sz (S g) n) r * gsum (fun g => sz (S g) n) r) := by
  obtain ⟨m, h1, h2⟩ := wires43 n r S fm hfm hC
  generalize gsum (fun g => sz (S g) n) r = W at h1 h2 ⊢
  refine ⟨m * W, h1, ?_⟩
  have e : m * W * (m * W) = m * m * (W * W) := by lib_nat
  rw [e]
  cases Nat.lt_or_ge m 9 with
  | inl l =>
    have a : m * m ≤ 64 := Nat.mul_le_mul (Nat.le_of_lt_succ l) (Nat.le_of_lt_succ l)
    exact Nat.le_trans (Nat.mul_le_mul_right _ a) (Nat.le_add_left _ _)
  | inr g =>
    obtain ⟨d, hd, hW⟩ := h2 g
    have a := Nat.mul_le_mul_right (W * W) (msq m d W g hd hW)
    have b : 12 * W * (W * W) = 12 * (W * W * W) := by lib_nat
    rw [b] at a
    exact Nat.le_trans a (Nat.le_add_right _ _)

end LibAccWiresCube

#print axioms LibAccWiresCube.msq
#print axioms LibAccWiresCube.wires_cube
