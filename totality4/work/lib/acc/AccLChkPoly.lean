/-
  lib/acc/AccLChkPoly.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the advice-bit checker
  over GF(2^f), f = t2 + 1, table length 2^q = 2^f·2^f, runs in at most X·X·(5X + 2|z| + C + 1) + |A|·(|z| + 2) + 1
  steps with X = 2^f (chk_gf); when X ≤ 4·n·Y (Y = 4^μ, the smallest field for the advice bound) and |z| = n this is
  at most (4nY)²·(5·4nY + 2n + C + 1) + |A|·(n + 2) + 1, a polynomial in n for fixed μ (chk_poly).
    succ_le_pow, chk_gf, chk_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLChkBCost

namespace LibAccLChkPoly
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists
open LibAccJohnson1 LibAccAdvice LibAccLChk LibAccLChkCost LibAccLBitAdv LibAccBitCost LibAccBitG LibAccEncGBit
open LibAccFieldTable LibKumTower LibAccAmpGF LibAccLChkBCost

theorem succ_le_pow : ∀ n : Nat, n + 1 ≤ 2 ^ (n + 1)
  | 0 => Nat.le_succ 1
  | n + 1 => by
    have ih := succ_le_pow n
    show n + 1 + 1 ≤ 2 ^ (n + 1) * 2
    have e : 2 ^ (n + 1) * 2 = 2 ^ (n + 1) + 2 ^ (n + 1) := by generalize 2 ^ (n + 1) = a; lib_nat
    rw [e]
    exact Nat.add_le_add ih (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) ih)

/-- **Checker steps over GF(2^f).** -/
theorem chk_gf (t2 q : Nat) (hq : 2 ^ q = 2 ^ (t2 + 1) * 2 ^ (t2 + 1)) (gC : Nat → Bool × Nat) (C : Nat)
    (hg : ∀ i, (gC i).2 ≤ C) (K : Nat) (A : List Nat) (bs z : List Bool) :
    (chkLBC (gfF (t2 + 1)) t2 q gC K A bs z).2 ≤
      2 ^ (t2 + 1) * 2 ^ (t2 + 1) * (5 * 2 ^ (t2 + 1) + 2 * z.length + C + 1) + (A.length * (z.length + 2) + 1) := by
  have h := chkLBC_snd (gfF (t2 + 1)) t2 q gC C hg K A bs z
  rw [gf_size (t2 + 1) (Nat.succ_le_succ (Nat.zero_le t2)), hq] at h
  refine Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl _) ?_) _)
  show 2 ^ (t2 + 1) + 2 * z.length + 2 ^ (t2 + 1) + (2 * (t2 + 1) + 2 ^ (t2 + 1)) + C + 1 ≤ _
  have hs := succ_le_pow t2
  generalize 2 ^ (t2 + 1) = X at hs ⊢
  generalize t2 + 1 = s at hs ⊢
  generalize z.length = l
  have e1 : X + 2 * l + X + (2 * s + X) + C + 1 = (3 * X + 2 * s) + (2 * l + C + 1) := by lib_nat
  have e2 : 5 * X + 2 * l + C + 1 = (3 * X + 2 * X) + (2 * l + C + 1) := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_refl 2) hs) _) _

/-- **Polynomial bound in n.** -/
theorem chk_poly (t2 q n Y : Nat) (hq : 2 ^ q = 2 ^ (t2 + 1) * 2 ^ (t2 + 1)) (hX : 2 ^ (t2 + 1) ≤ 4 * n * Y)
    (gC : Nat → Bool × Nat) (C : Nat) (hg : ∀ i, (gC i).2 ≤ C) (K : Nat) (A : List Nat) (bs z : List Bool)
    (hz : z.length = n) :
    (chkLBC (gfF (t2 + 1)) t2 q gC K A bs z).2 ≤
      (4 * n * Y) * (4 * n * Y) * (5 * (4 * n * Y) + 2 * n + C + 1) + (A.length * (n + 2) + 1) := by
  have h := chk_gf t2 q hq gC C hg K A bs z
  rw [hz] at h
  refine Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hX hX) ?_) _)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 5) hX) _) _) _

end LibAccLChkPoly

#print axioms LibAccLChkPoly.succ_le_pow
#print axioms LibAccLChkPoly.chk_gf
#print axioms LibAccLChkPoly.chk_poly
