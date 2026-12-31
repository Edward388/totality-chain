/-
  lib/acc/AccGTZAnd.lean — T46 shared library, P vs NP cell 5' (round 1681, route (q1) step 1): the AND target for the
  deterministic Grolmusz–Tardos bound over ACC-gate terms. andF N w = [w = N]; on the cube the AND of the
  (m + B') L inputs is andF of their weight, andF (B' L) = 0 and andF ((m + B') L) = 1, so the difference -1 is not a
  multiple of p and AccGTZExp.zsym_exp applies: a mod-p sum of S terms, each any function of t ACC gates
  g(s mod m, [s = 0]), computing AND_N has (D - 1)^L S >= D^L (zand_exp).
    andF, neg_one_not_mul, and_lin, zand_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTZExp

namespace LibAccGTZAnd
open LibMod LibAccGTClust LibAccGTExp LibAccGTMix
open LibAccGTZExp (sumGZ zsym_exp)

/-- the AND as a function of the weight. -/
def andF (N w : Nat) : Int := cond (Nat.beq w N) 1 0

theorem neg_one_not_mul (k : Nat) (hk : 0 < k) (A : Int) : (0 : Int) - 1 ≠ ((k + 1 : Nat) : Int) * A := by
  intro h
  apply one_not_mul k hk (0 - A)
  have e : ((k + 1 : Nat) : Int) * (0 - A) = 0 - ((k + 1 : Nat) : Int) * A := by
    generalize ((k + 1 : Nat) : Int) = P
    lib_int
  rw [e, ← h]
  rfl

theorem lt_ne (a b : Nat) (h : a < b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e ▸ h) (Nat.lt_irrefl b)

/-- **exponential size for AND_N against Sigma_p of terms over t ACC gates of modulus m.** -/
theorem zand_exp (k : Nat) (hp : LibZp.Prime1 k) (hk : 0 < k) (m : Nat) (hm : 1 ≤ m) (t S B' j L : Nat)
    (hL : (k + 1) ^ j = L) (hB : (m + m) ^ t * m < m + B')
    (a : Nat → Nat → Nat) (g : Nat → List Nat → List Bool → Int) (kk : (Nat → Bool) → Int)
    (hf : ∀ x : Nat → Bool, andF ((m + B') * L) (linF (fun _ => 1) x ((m + B') * L)) =
      sumGZ g a m ((m + B') * L) t x S + ((k + 1 : Nat) : Int) * kk x) :
    ¬ ((LibAccGTBlock.cB (m + B') m - 1) ^ L * S < LibAccGTBlock.cB (m + B') m ^ L) := by
  have hL0 : 0 < L := by
    rw [← hL]
    exact LibAccGTForms.pow_pos' (k + 1) (Nat.succ_pos k) j
  refine zsym_exp k hp m hm t S B' j L hL hB (andF ((m + B') * L)) (fun A => ?_) a g kk hf
  have e1 : B' * L + m * L = (m + B') * L := by lib_nat
  have h0 : andF ((m + B') * L) (B' * L) = 0 := by
    show cond (Nat.beq (B' * L) ((m + B') * L)) 1 0 = 0
    rw [lt_ne _ _ (by
      rw [← e1]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hm hL0))]
    rfl
  have h1 : andF ((m + B') * L) (B' * L + m * L) = 1 := by
    show cond (Nat.beq (B' * L + m * L) ((m + B') * L)) 1 0 = 1
    rw [e1, LibMod.beq_self]
    rfl
  rw [h0, h1]
  exact neg_one_not_mul k hk A

end LibAccGTZAnd

#print axioms LibAccGTZAnd.neg_one_not_mul
#print axioms LibAccGTZAnd.lt_ne
#print axioms LibAccGTZAnd.zand_exp
