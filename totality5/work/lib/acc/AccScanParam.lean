/-
  lib/acc/AccScanParam.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha, parameters): the
  arithmetic conditions of scan_tab / scan_wit met by an explicit choice. If M ≤ 2^μ, 2^r·2^M = 2^(μ+2)·2^R and
  2^q = 2^(μ+2)·2^w, then d := 2^R and K := 2^(μ+1)·2^w + 2^w satisfy 2·(M·d) < 2^r·2^M and
  2^r·2^M·2·K ≤ 2^q·(2^r·2^M + 2·d). The agreement threshold is K/2^q = 1/2 + 1/2^(μ+2).
    scan_param
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEasyWit

namespace LibAccScanParam
open LibAccTailParam

theorem scan_param (M μ R w P Q : Nat) (hM : M ≤ 2 ^ μ) (hP : P = 2 ^ (μ + 2) * 2 ^ R) (hQ : Q = 2 ^ (μ + 2) * 2 ^ w) :
    2 * (M * 2 ^ R) < P ∧ P * 2 * (2 ^ (μ + 1) * 2 ^ w + 2 ^ w) ≤ Q * (P + 2 * 2 ^ R) := by
  have hR : 0 < 2 ^ R := pw_pos 2 (by decide) R
  have hmu : 0 < 2 ^ μ := pw_pos 2 (by decide) μ
  refine ⟨?_, ?_⟩
  · rw [hP]
    have e : 2 ^ (μ + 2) * 2 ^ R = 2 * (2 ^ μ * 2 ^ R) + 2 * (2 ^ μ * 2 ^ R) := by
      show 2 ^ μ * 2 * 2 * 2 ^ R = _
      generalize 2 ^ μ = A; generalize 2 ^ R = B; lib_nat
    rw [e]
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hM)) ?_
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) (Nat.mul_pos hmu hR))
  · rw [hP, hQ]
    apply Nat.le_of_eq
    show 2 ^ μ * 2 * 2 * 2 ^ R * 2 * (2 ^ μ * 2 * 2 ^ w + 2 ^ w) =
      2 ^ μ * 2 * 2 * 2 ^ w * (2 ^ μ * 2 * 2 * 2 ^ R + 2 * 2 ^ R)
    generalize 2 ^ μ = A; generalize 2 ^ R = B; generalize 2 ^ w = C
    lib_nat

end LibAccScanParam

#print axioms LibAccScanParam.scan_param
