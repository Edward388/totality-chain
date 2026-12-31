/-
  lib/TwoSqCount.lean — T46 shared library (G1513, ladder to Jacobi's two-square formula): the quarter count Q(n) = r₂(n)/4.

    cntB n a B     #{b < B : a² + b² = n}
    Q n            #{(a, b) : 1 ≤ a ≤ n, 0 ≤ b ≤ n, a² + b² = n}   (= r₂(n)/4 for n > 0: one point per rotation orbit)
    Q_zero, Q_one, Q_two, Q_three, Q_five    Q(0) = 0, Q(1) = 1, Q(2) = 1, Q(3) = 0, Q(5) = 2
    cntB_le        cntB n a B ≤ B
  Target (G1515): Q(n) = Σ_{d∣n} χ₋₄(d) for n > 0 (LibChi4, LibEisGen).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Chi4

namespace LibTwoSqCount

def cntB (n a : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => cntB n a b + cond (Nat.beq (a * a + b * b) n) 1 0

def cntA (n : Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => cntA n a + cntB n (a + 1) (n + 1)

def Q (n : Nat) : Nat := cntA n n

theorem Q_zero : Q 0 = 0 := rfl
theorem Q_one : Q 1 = 1 := rfl
theorem Q_two : Q 2 = 1 := rfl
theorem Q_three : Q 3 = 0 := rfl
theorem Q_five : Q 5 = 2 := rfl

theorem cntB_le (n a : Nat) : ∀ B, cntB n a B ≤ B
  | 0 => Nat.le_refl 0
  | b + 1 => by
    show cntB n a b + cond (Nat.beq (a * a + b * b) n) 1 0 ≤ b + 1
    cases Nat.beq (a * a + b * b) n
    · exact Nat.le_trans (cntB_le n a b) (Nat.le_succ b)
    · exact Nat.succ_le_succ (cntB_le n a b)

/-- #{d ∣ n, d ≤ D : d ≡ r (mod 4)} -/
def cntD (n r : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => cntD n r d + cond (Nat.beq (LibMod.md (d + 1) n) 0 && Nat.beq (LibMod.md 4 (d + 1)) r) 1 0

/-- Jacobi's formula checked numerically: Q(n) + #{d ∣ n : d ≡ 3} = #{d ∣ n : d ≡ 1}. -/
def chk : Nat → Bool
  | 0 => true
  | n + 1 => chk n && Nat.beq (Q (n + 1) + cntD (n + 1) 3 (n + 1)) (cntD (n + 1) 1 (n + 1))

theorem jacobi_upto_60 : chk 60 = true := by decide

theorem sq4 : ∀ u v, u < 4 → v < 4 → LibMod.md 4 (LibMod.md 4 (u * u) + LibMod.md 4 (v * v)) ≠ 3
  | 0, 0, _, _ => by decide
  | 0, 1, _, _ => by decide
  | 0, 2, _, _ => by decide
  | 0, 3, _, _ => by decide
  | 1, 0, _, _ => by decide
  | 1, 1, _, _ => by decide
  | 1, 2, _, _ => by decide
  | 1, 3, _, _ => by decide
  | 2, 0, _, _ => by decide
  | 2, 1, _, _ => by decide
  | 2, 2, _, _ => by decide
  | 2, 3, _, _ => by decide
  | 3, 0, _, _ => by decide
  | 3, 1, _, _ => by decide
  | 3, 2, _, _ => by decide
  | 3, 3, _, _ => by decide
  | u + 4, _, h, _ => absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 u) h'))
  | _, v + 4, _, h => absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 v) h'))

theorem sumsq_ne3 (a b : Nat) : LibMod.md 4 (a * a + b * b) ≠ 3 := by
  have h4 : (0 : Nat) < 4 := by decide
  rw [LibMod.md_add (n := 4) h4, LibMod.md_mul (n := 4) h4 a a, LibMod.md_mul (n := 4) h4 b b]
  have := sq4 (LibMod.md 4 a) (LibMod.md 4 b) (LibMod.md_lt h4 a) (LibMod.md_lt h4 b)
  rw [LibMod.md_mul (n := 4) h4 (LibMod.md 4 a), LibMod.md_mul (n := 4) h4 (LibMod.md 4 b)] at this
  rw [LibMod.md_md (n := 4) h4, LibMod.md_md (n := 4) h4] at this
  exact this

theorem cntB_three {n : Nat} (hn : LibMod.md 4 n = 3) (a : Nat) : ∀ B, cntB n a B = 0
  | 0 => rfl
  | b + 1 => by
    show cntB n a b + cond (Nat.beq (a * a + b * b) n) 1 0 = 0
    rw [cntB_three hn a b]
    cases h : Nat.beq (a * a + b * b) n
    · rfl
    · exact absurd (hn ▸ congrArg (LibMod.md 4) (Nat.eq_of_beq_eq_true h)) (sumsq_ne3 a b)

theorem cntA_three {n : Nat} (hn : LibMod.md 4 n = 3) : ∀ A, cntA n A = 0
  | 0 => rfl
  | a + 1 => by
    show cntA n a + cntB n (a + 1) (n + 1) = 0
    rw [cntA_three hn a, cntB_three hn (a + 1) (n + 1)]

/-- n ≡ 3 (mod 4) is never a sum of two squares. -/
theorem Q_three_mod4 {n : Nat} (hn : LibMod.md 4 n = 3) : Q n = 0 := cntA_three hn n

end LibTwoSqCount

#print axioms LibTwoSqCount.Q_zero
#print axioms LibTwoSqCount.Q_one
#print axioms LibTwoSqCount.Q_two
#print axioms LibTwoSqCount.Q_three
#print axioms LibTwoSqCount.Q_five
#print axioms LibTwoSqCount.cntB_le
#print axioms LibTwoSqCount.jacobi_upto_60
#print axioms LibTwoSqCount.sumsq_ne3
#print axioms LibTwoSqCount.Q_three_mod4

#print axioms LibTwoSqCount.sq4
#print axioms LibTwoSqCount.cntB_three
#print axioms LibTwoSqCount.cntA_three
