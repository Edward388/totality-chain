/-
  lib/acc/AccFieldSize.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, toward C2b): the fields used for the
  seeds are of polynomial size. With e + 1 = depth (4B) (the e of acc_sym_closed_mD) and a prime q ≤ M:
      field_le    (q + 1)^(e + 1) ≤ (8B + 1)^depth (M + 1)
      table_le    ((q + 1)^(e + 1))^2 ≤ (8B + 1)^(2 · depth (M + 1))     (the size of one operation table)
  so building ffD q (e + 1) and its tables (AccFieldTable) is polynomial in B for fixed M.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldTable

namespace LibAccFieldSize
open LibAccAmpDepth LibKumTower

theorem pow_le_base {a b : Nat} (h : a ≤ b) (t : Nat) : a ^ t ≤ b ^ t := LibAccFqLayer.pow_le h t

/-- **The seed fields are of polynomial size.** -/
theorem field_le (q M B e : Nat) (hq : q ≤ M) (he : e + 1 = depth (4 * B)) :
    (q + 1) ^ (e + 1) ≤ (8 * B + 1) ^ depth (M + 1) := by
  have h1 : (q + 1) ^ (e + 1) ≤ (2 ^ depth (M + 1)) ^ (e + 1) :=
    pow_le_base (Nat.le_trans (Nat.succ_le_succ hq) (Nat.le_of_lt (depth_spec (M + 1)))) _
  have h2 : (2 ^ depth (M + 1)) ^ (e + 1) = (2 ^ (e + 1)) ^ depth (M + 1) := by
    rw [pow_pow, pow_pow, Nat.mul_comm]
  have h3 : 2 ^ (e + 1) ≤ 8 * B + 1 := by
    rw [he]; exact Nat.le_trans (depth_le (4 * B)) (Nat.le_of_eq (by lib_nat))
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) (pow_le_base h3 _))

/-- **One operation table is of polynomial size.** -/
theorem table_le (q M B e : Nat) (hq : q ≤ M) (he : e + 1 = depth (4 * B)) :
    (q + 1) ^ (e + 1) * (q + 1) ^ (e + 1) ≤ (8 * B + 1) ^ (2 * depth (M + 1)) := by
  have h := field_le q M B e hq he
  refine Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_of_eq ?_)
  rw [show 2 * depth (M + 1) = depth (M + 1) + depth (M + 1) by lib_nat, LibKumStepNat.pow_add]

end LibAccFieldSize

#print axioms LibAccFieldSize.pow_le_base
#print axioms LibAccFieldSize.field_le
#print axioms LibAccFieldSize.table_le
