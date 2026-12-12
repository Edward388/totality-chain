/-
  ym/TuranCoef — T45, G44-L0 piece: the Turán inequality for the SU(2) Wilson weight, coefficient by coefficient.
  The Wilson weight has a_n = c_n/(n+1) = Σ_k t^{n+2k}/(k!(n+k+1)!) = I_{n+1}(2t)/t (SU2CharExp, ballot numbers).
  For μ = ν + 1 the coefficient of t^{2μ+2m} in I_μ² − I_{μ−1}I_{μ+1}, multiplied by m!(m+2μ)!, is
      Σ_j C(m,j)C(m+2μ, m+μ−j) − Σ_j C(m,j)C(m+2μ, m+μ−1−j) = C(2m+2μ, m+μ) − C(2m+2μ, m+μ−1) ≥ 0
  (Vandermonde, then the central binomial coefficient is the largest). Hence every power-series coefficient of the
  Turánian is ≥ 0, i.e. a_n² ≥ a_{n−1}a_{n+1} for the full (untruncated) series at every t ≥ 0.
    absorb     C(n,k+1)(k+1) + C(n,k)k = C(n,k)n
    central    C(2M+2, M) ≤ C(2M+2, M+1)
    turan_coef conv (C m) (C (m+2ν+2)) (m+ν) ≤ conv (C m) (C (m+2ν+2)) (m+ν+1)
  Lean 4 core only, no axioms.
-/
import lib.Vandermonde
import lib.NatLe

namespace TuranCoef

open LibBinom LibVandermonde

theorem absorb : ∀ n k, C n (k + 1) * (k + 1) + C n k * k = C n k * n
  | 0, 0 => rfl
  | 0, k + 1 => by show (0 : Nat) * (k + 1 + 1) + 0 * (k + 1) = 0 * 0; lib_nat
  | n + 1, 0 => by
    have h' : C n (0 + 1) * (0 + 1) + C n 0 * 0 = C n 0 * n := absorb n 0
    rw [C_zero_right] at h'
    have e : C n 1 = n := by
      have h2 : C n 1 * 1 + 1 * 0 = 1 * n := h'
      rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.one_mul] at h2; exact h2
    show (C n 0 + C n 1) * 1 + C (n + 1) 0 * 0 = C (n + 1) 0 * (n + 1)
    rw [C_zero_right, C_zero_right, e]; lib_nat
  | n + 1, k + 1 => by
    have h1 := absorb n (k + 1)
    have h0 := absorb n k
    show (C n (k + 1) + C n (k + 1 + 1)) * (k + 1 + 1) + (C n k + C n (k + 1)) * (k + 1) = (C n k + C n (k + 1)) * (n + 1)
    rw [show (C n k + C n (k + 1)) * (n + 1) = C n k * n + C n (k + 1) * n + C n k + C n (k + 1) by lib_nat, ← h0, ← h1]
    lib_nat

theorem add_cancel (a b : Nat) : ∀ c, a + c = b + c → a = b
  | 0, h => h
  | c + 1, h => add_cancel a b c (Nat.succ.inj h)

theorem add_le_cancel (a b : Nat) : ∀ c, a + c ≤ b + c → a ≤ b
  | 0, h => h
  | c + 1, h => add_le_cancel a b c (Nat.le_of_succ_le_succ h)

theorem mul_le_cancel (s : Nat) : ∀ a b, a * (s + 1) ≤ b * (s + 1) → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | a + 1, 0, h => by
    rw [show (a + 1) * (s + 1) = ((a + 1) * s + a) + 1 by lib_nat, show (0 : Nat) * (s + 1) = 0 by lib_nat] at h
    exact absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
    rw [show (a + 1) * (s + 1) = a * (s + 1) + (s + 1) by lib_nat,
      show (b + 1) * (s + 1) = b * (s + 1) + (s + 1) by lib_nat] at h
    exact Nat.succ_le_succ (mul_le_cancel s a b (add_le_cancel _ _ _ h))

theorem central (M : Nat) : C (2 * M + 2) M ≤ C (2 * M + 2) (M + 1) := by
  have h := absorb (2 * M + 2) M
  have e : C (2 * M + 2) (M + 1) * (M + 1) = C (2 * M + 2) M * (M + 2) := by
    apply add_cancel _ _ (C (2 * M + 2) M * M)
    rw [h]; lib_nat
  have le : C (2 * M + 2) M * (M + 1) ≤ C (2 * M + 2) (M + 1) * (M + 1) := by
    rw [e]; exact LibNatLe.le_of_eq_add (show C (2 * M + 2) M * (M + 2) = C (2 * M + 2) M * (M + 1) + C (2 * M + 2) M by lib_nat)
  exact mul_le_cancel M _ _ le

/-- **Turán, coefficientwise**: the m-th Turánian coefficient of I_{ν+1} is ≥ 0 -/
theorem turan_coef (m ν : Nat) :
    conv (C m) (C (m + 2 * ν + 2)) (m + ν) ≤ conv (C m) (C (m + 2 * ν + 2)) (m + ν + 1) := by
  rw [vandermonde, vandermonde, show m + (m + 2 * ν + 2) = 2 * (m + ν) + 2 by lib_nat]
  exact central (m + ν)

end TuranCoef

#print axioms TuranCoef.absorb
#print axioms TuranCoef.add_cancel
#print axioms TuranCoef.add_le_cancel
#print axioms TuranCoef.mul_le_cancel
#print axioms TuranCoef.central
#print axioms TuranCoef.turan_coef
