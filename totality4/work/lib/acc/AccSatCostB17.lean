/-
  lib/acc/AccSatCostB17.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), window 5 request M4 (2026-12-20 09:06),
  seventeenth piece of the counted build (AccSatCostB): the SYM AND list of a polynomial is bounded by its coefficient
  norm (AccEvalI.norm = sum of |c|), so the counted symC of AccSatCostB6 costs at most (3K + 5)·norm P.
    toNat_natAbs          c.toNat + (-c).toNat = |c|
    lenL_repL, pos_neg_norm   |posL P| + |negL P| = norm P
    lenSym_le             |symL P K| ≤ (K + 1)·norm P
    symC_norm             (symC P K).2 ≤ (3K + 5)·norm P
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSatCostB16

namespace LibAccSatCostB17
open LibInt LibAccEvalI LibAccPolAnd LibAccSymSeed LibAccSatCostB6

theorem toNat_natAbs : ∀ c : Int, c.toNat + (-c).toNat = c.natAbs
  | Int.ofNat 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc n => show 0 + (n + 1) = n + 1 from Nat.zero_add _

theorem lenL_repL (ms : List Nat) : ∀ k, lenL (repL ms k) = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (lenL_repL ms k)

theorem pos_neg_norm : ∀ P : List (Int × List Nat), lenL (posL P) + lenL (negL P) = norm P
  | [] => rfl
  | (c, ms) :: r => by
    show lenL (appL (repL ms c.toNat) (posL r)) + lenL (appL (repL ms (-c).toNat) (negL r)) = c.natAbs + norm r
    rw [lenL_app, lenL_app, lenL_repL, lenL_repL, ← toNat_natAbs c, ← pos_neg_norm r]
    generalize c.toNat = x; generalize (-c).toNat = y; generalize lenL (posL r) = u; generalize lenL (negL r) = v
    lib_nat

theorem lenSym_le (P : List (Int × List Nat)) (K : Nat) : lenL (symL P K) ≤ (K + 1) * norm P := by
  show lenL (appL (posL P) (repK (negL P) K)) ≤ _
  rw [lenL_app, lenL_repK, ← pos_neg_norm P]
  generalize lenL (posL P) = u; generalize lenL (negL P) = v
  calc u + K * v ≤ (u + v) + K * (u + v) :=
        Nat.add_le_add (Nat.le_add_right u v) (Nat.mul_le_mul_left K (Nat.le_add_left v u))
    _ = (K + 1) * (u + v) := by rw [Nat.succ_mul, Nat.add_comm]

/-- **Cost of the SYM AND list by the norm.** -/
theorem symC_norm (P : List (Int × List Nat)) (K : Nat) : (symC P K).2 ≤ (3 * K + 5) * norm P := by
  have h1 := sym_le P K
  have h2 := lenSym_le P K
  have h3 : lenL (negL P) ≤ norm P := by rw [← pos_neg_norm P]; exact Nat.le_add_left _ _
  refine Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 3 h2) (Nat.mul_le_mul_left 2 h3)) (Nat.le_of_eq ?_))
  generalize norm P = n; lib_nat

end LibAccSatCostB17

#print axioms LibAccSatCostB17.toNat_natAbs
#print axioms LibAccSatCostB17.lenL_repL
#print axioms LibAccSatCostB17.pos_neg_norm
#print axioms LibAccSatCostB17.lenSym_le
#print axioms LibAccSatCostB17.symC_norm
