/-
  ym/WilsonVV — T45, G76a: the y-coefficients (y = t²) of the VV inequality for the SU(2) Wilson series are
  nonnegative wherever the truncation window is complete.
  With A_m = t^m Σ_k α(m,k) y^k, α(m,k) = 1/(k!(m+k+1)!), and c_m = (m+1)A_m, VV
      (c_m + c_{m+2}) c_{m+2} ≤ (c_{m+1} + c_{m+3}) c_{m+1}
  reads, coefficient of y^{T+1} (after dividing by t^{2m+2}):
      (m+1)(m+3)[A_mA_{m+2}]_{T+1} + (m+3)²[A_{m+2}²]_T ≤ (m+2)²[A_{m+1}²]_{T+1} + (m+2)(m+4)[A_{m+1}A_{m+3}]_T.
  By Vandermonde all four products are central binomials over B = 2T + 2m + 6: g = C(B, c−1), f = C(B, c)
  (c = T + m + 3), with g(c+1) = f c, and the difference is (2m+5)(m+2)(m+3)·f/(c+1) > 0.
  Lean 4 core only, no axioms.
-/
import ym.WilsonTuranF

namespace WilsonVV

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp LibBinom TuranCoef TuranWin WilsonTuran

/-- complete window: the G kernel anti-diagonal sum is a single binomial -/
theorem antiG_full (K ν T : Nat) (hT : T < K) : antiN (gG K ν) T = C (T + (T + 2 * ν + 2)) (T + ν) := by
  rw [antiN_aw]
  have hjk_lt : ∀ j k, j + k = T → j < K ∧ k < K := fun j k hjk =>
    ⟨Nat.lt_of_le_of_lt (LibNatLe.le_of_eq_add hjk.symm) hT,
     Nat.lt_of_le_of_lt (LibNatLe.le_of_eq_add (show T = k + j by rw [← hjk]; lib_nat)) hT⟩
  rw [aw_ws (gG K ν) (Gw T ν) T (T + 1) 0 0 (fun j k hjk _ _ => by
        rw [gG_in K ν j k (hjk_lt j k hjk).1 (hjk_lt j k hjk).2, hjk]; rfl) (by lib_nat)]
  exact vand (T + 2 * ν + 2) T ν

/-- complete window: the F kernel anti-diagonal sum is a single binomial -/
theorem antiF_full (K ν T : Nat) (hT : T < K) : antiN (gF K ν) T = C (T + (T + 2 * ν + 2)) (T + (ν + 1)) := by
  rw [antiN_aw]
  have hjk_lt : ∀ j k, j + k = T → j < K ∧ k < K := fun j k hjk =>
    ⟨Nat.lt_of_le_of_lt (LibNatLe.le_of_eq_add hjk.symm) hT,
     Nat.lt_of_le_of_lt (LibNatLe.le_of_eq_add (show T = k + j by rw [← hjk]; lib_nat)) hT⟩
  rw [aw_ws (gF K ν) (Fw T ν) T (T + 1) 0 0 (fun j k hjk _ _ => by
        rw [gF_in K ν j k (hjk_lt j k hjk).1 (hjk_lt j k hjk).2, hjk]; rfl) (by lib_nat)]
  exact vand (T + 2 * ν + 2) T (ν + 1)

/-- the Nat inequality behind the VV coefficient, given g(c+1) = f c -/
theorem nat_key (m T g f : Nat) (hu : g * (T + m + 4) = f * (T + m + 3)) :
    (m + 1) * (m + 3) * (T + 2 * m + 6) * g + (m + 3) * (m + 3) * (T + 1) * f
      ≤ (m + 2) * (m + 2) * (T + 2 * m + 6) * f + (m + 2) * (m + 4) * (T + 1) * g := by
  apply mul_le_cancel (T + m + 3)
  have eL : ((m + 1) * (m + 3) * (T + 2 * m + 6) * g + (m + 3) * (m + 3) * (T + 1) * f) * (T + m + 3 + 1)
      = f * ((m + 1) * (m + 3) * (T + 2 * m + 6) * (T + m + 3) + (m + 3) * (m + 3) * (T + 1) * (T + m + 4)) := by
    rw [show ((m + 1) * (m + 3) * (T + 2 * m + 6) * g + (m + 3) * (m + 3) * (T + 1) * f) * (T + m + 3 + 1)
        = (m + 1) * (m + 3) * (T + 2 * m + 6) * (g * (T + m + 4)) + (m + 3) * (m + 3) * (T + 1) * (T + m + 4) * f
        by lib_nat, hu]
    lib_nat
  have eR : ((m + 2) * (m + 2) * (T + 2 * m + 6) * f + (m + 2) * (m + 4) * (T + 1) * g) * (T + m + 3 + 1)
      = f * ((m + 1) * (m + 3) * (T + 2 * m + 6) * (T + m + 3) + (m + 3) * (m + 3) * (T + 1) * (T + m + 4))
        + f * ((2 * m + 5) * (m + 2) * (m + 3)) := by
    rw [show ((m + 2) * (m + 2) * (T + 2 * m + 6) * f + (m + 2) * (m + 4) * (T + 1) * g) * (T + m + 3 + 1)
        = (m + 2) * (m + 2) * (T + 2 * m + 6) * (T + m + 4) * f + (m + 2) * (m + 4) * (T + 1) * (g * (T + m + 4))
        by lib_nat, hu]
    lib_nat
  rw [eL, eR]
  exact Nat.le_add_right _ _

/-- g(c+1) = f c for the central pair over B = 2T + 2m + 6 -/
theorem hu_pair (m T : Nat) :
    C ((T + m + 2) + (T + m + 4)) (T + m + 2) * (T + m + 4)
      = C ((T + m + 2) + (T + m + 4)) (T + m + 3) * (T + m + 3) := (TuranWin.up (T + m + 2) (T + m + 4)).symm

/-- **the VV y-coefficient inequality in Nat form** (complete windows, T + 1 < Kk) -/
theorem vv_nat (m Kk T : Nat) (hT : T + 1 < Kk) :
    (m + 1) * (m + 3) * (T + 2 * m + 6) * antiN (gG Kk (m + 1)) (T + 1)
      + (m + 3) * (m + 3) * (T + 1) * antiN (gF Kk (m + 2)) T
      ≤ (m + 2) * (m + 2) * (T + 2 * m + 6) * antiN (gF Kk (m + 1)) (T + 1)
        + (m + 2) * (m + 4) * (T + 1) * antiN (gG Kk (m + 2)) T := by
  rw [antiG_full Kk (m + 1) (T + 1) hT, antiF_full Kk (m + 2) T (Nat.lt_of_succ_lt hT),
    antiF_full Kk (m + 1) (T + 1) hT, antiG_full Kk (m + 2) T (Nat.lt_of_succ_lt hT)]
  rw [show T + 1 + (T + 1 + 2 * (m + 1) + 2) = (T + m + 2) + (T + m + 4) by lib_nat,
    show T + (T + 2 * (m + 2) + 2) = (T + m + 2) + (T + m + 4) by lib_nat,
    show T + 1 + (m + 1) = T + m + 2 by lib_nat, show T + (m + 2 + 1) = T + m + 3 by lib_nat,
    show T + 1 + (m + 1 + 1) = T + m + 3 by lib_nat, show T + (m + 2) = T + m + 2 by lib_nat]
  exact nat_key m T _ _ (hu_pair m T)

end WilsonVV

#print axioms WilsonVV.antiG_full
#print axioms WilsonVV.antiF_full
#print axioms WilsonVV.nat_key
#print axioms WilsonVV.hu_pair
#print axioms WilsonVV.vv_nat
