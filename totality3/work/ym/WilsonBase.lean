/-
  ym/WilsonBase — T45, G76d (complete windows): the y-coefficients of the Wilson base condition
      c₁² ≤ (c₀ + c₂)c₀   ⇔   4y·Q₁₁ ≤ Q₀₀ + 3y·Q₀₂   (Q_ab = ev(pL_a·pL_b)(y), y = t²)
  are nonnegative wherever the truncation window is complete (T + 1 < Kk):
      4[Q₁₁]_T ≤ [Q₀₀]_{T+1} + 3[Q₀₂]_T.
  By Vandermonde all three are binomials over B = 2T + 4 and the difference reduces to
  4(T+1)(T+3) + 6 = (T+4)(T+3) + 3(T+1)(T+2). Lean 4 core only, no axioms.
-/
import ym.WilsonVVR

namespace WilsonBase

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp LibBinom TuranCoef TuranWin WilsonTuran

/-- Nat, F kernel at ν = 0 -/
theorem natF0 (j k : Nat) :
    fact (j + k) * fact (j + k + 2 * 0 + 2)
      = (C (j + k) j * C (j + k + 2 * 0 + 2) (0 + 1 + j)) * ((fact j * fact (0 + j + 1)) * (fact k * fact (0 + k + 1))) := by
  have e1 := ch_fact (k + j) k j rfl
  have e2 := ch_fact ((0 + k + 1) + (0 + 1 + j)) (0 + k + 1) (0 + 1 + j) rfl
  rw [WilsonTuranF.ch_C] at e1 e2
  rw [show j + k = k + j by lib_nat, show k + j + 2 * 0 + 2 = (0 + k + 1) + (0 + 1 + j) by lib_nat,
    ← e1, ← e2, show 0 + j + 1 = 0 + 1 + j by lib_nat]
  lib_nat

/-- the Nat inequality, given g(c+1) = f c (c = T + 2) -/
theorem nat_base (T f g : Nat) (hu : g * (T + 3) = f * (T + 2)) :
    4 * (T + 1) * f ≤ (T + 4) * f + 3 * (T + 1) * g := by
  apply mul_le_cancel (T + 2)
  have eR : ((T + 4) * f + 3 * (T + 1) * g) * (T + 2 + 1) = f * ((T + 4) * (T + 3) + 3 * (T + 1) * (T + 2)) := by
    rw [show ((T + 4) * f + 3 * (T + 1) * g) * (T + 2 + 1) = (T + 4) * (T + 3) * f + 3 * (T + 1) * (g * (T + 3)) by lib_nat, hu]
    lib_nat
  rw [eR, show 4 * (T + 1) * f * (T + 2 + 1) = f * (4 * (T + 1) * (T + 3)) by lib_nat]
  exact Nat.mul_le_mul_left _ (by lib_nat_le)

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- T!(T+2)!·[A₀²]_T is the F kernel sum at ν = 0 -/
theorem coF0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Kk T : Nat) :
    K.mul (cN K (fact T * fact (T + 2 * 0 + 2))) (co K (mulL K (WilsonTuranF.pL K O F 0 Kk) (WilsonTuranF.pL K O F 0 Kk)) T)
      = cN K (antiN (gF Kk 0) T) := by
  rw [co_mulL, WilsonTuranF.anti_smul, WilsonTuranF.cast_anti]
  apply WilsonTuranF.anti_diag; intro j k hjk
  cases Nat.lt_or_ge j Kk with
  | inr hj => rw [WilsonTuranF.co_pL_out K O F 0 Kk j hj, gF_out1 Kk 0 j k hj]; show _ = K.zero; lib_ring
  | inl hj =>
    cases Nat.lt_or_ge k Kk with
    | inr hk => rw [WilsonTuranF.co_pL_out K O F 0 Kk k hk, gF_out2 Kk 0 j k hk]; show _ = K.zero; lib_ring
    | inl hk =>
      rw [WilsonTuranF.co_pL_in K O F 0 Kk j hj, WilsonTuranF.co_pL_in K O F 0 Kk k hk, gF_in Kk 0 j k hj hk, ← hjk]
      exact WilsonTuranF.coef K O F h1 h10 _ _ j (0 + j + 1) k (0 + k + 1) _ (natF0 j k)

/-- **base-condition coefficient inequality, complete windows** -/
theorem base_co (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Kk T : Nat) (hT : T + 1 < Kk) :
    O.le (K.mul (cN K 4) (co K (mulL K (WilsonTuranF.pL K O F 1 Kk) (WilsonTuranF.pL K O F 1 Kk)) T))
      (K.add (co K (mulL K (WilsonTuranF.pL K O F 0 Kk) (WilsonTuranF.pL K O F 0 Kk)) (T + 1))
        (K.mul (cN K 3) (co K (mulL K (WilsonTuranF.pL K O F 0 Kk) (WilsonTuranF.pL K O F 2 Kk)) T))) := by
  generalize ea : co K (mulL K (WilsonTuranF.pL K O F 1 Kk) (WilsonTuranF.pL K O F 1 Kk)) T = a
  generalize eb : co K (mulL K (WilsonTuranF.pL K O F 0 Kk) (WilsonTuranF.pL K O F 0 Kk)) (T + 1) = b
  generalize ec : co K (mulL K (WilsonTuranF.pL K O F 0 Kk) (WilsonTuranF.pL K O F 2 Kk)) T = c
  have eA : K.mul (cN K (fact T * fact (T + 4))) a = cN K (C (T + (T + 4)) (T + 2)) := by
    have h : K.mul (cN K (fact T * fact (T + 4))) (co K (mulL K (WilsonTuranF.pL K O F 1 Kk) (WilsonTuranF.pL K O F 1 Kk)) T)
        = cN K (antiN (gF Kk 1) T) := WilsonTuranF.coF K O F h1 h10 0 Kk T
    rw [WilsonVV.antiF_full Kk 1 T (Nat.lt_of_succ_lt hT), ea,
      show T + (T + 2 * 1 + 2) = T + (T + 4) by lib_nat, show T + (1 + 1) = T + 2 by lib_nat] at h
    exact h
  have eC : K.mul (cN K (fact T * fact (T + 4))) c = cN K (C (T + (T + 4)) (T + 1)) := by
    have h : K.mul (cN K (fact T * fact (T + 4))) (co K (mulL K (WilsonTuranF.pL K O F 0 Kk) (WilsonTuranF.pL K O F 2 Kk)) T)
        = cN K (antiN (gG Kk 1) T) := WilsonTuranF.coG K O F h1 h10 0 Kk T
    rw [WilsonVV.antiG_full Kk 1 T (Nat.lt_of_succ_lt hT), ec,
      show T + (T + 2 * 1 + 2) = T + (T + 4) by lib_nat] at h
    exact h
  have eB : K.mul (cN K (fact (T + 1) * fact (T + 3))) b = cN K (C (T + (T + 4)) (T + 2)) := by
    have h : K.mul (cN K (fact (T + 1) * fact (T + 3))) (co K (mulL K (WilsonTuranF.pL K O F 0 Kk) (WilsonTuranF.pL K O F 0 Kk)) (T + 1))
        = cN K (antiN (gF Kk 0) (T + 1)) := coF0 K O F h1 h10 Kk (T + 1)
    rw [WilsonVV.antiF_full Kk 0 (T + 1) hT, eb,
      show T + 1 + (T + 1 + 2 * 0 + 2) = T + (T + 4) by lib_nat, show T + 1 + (0 + 1) = T + 2 by lib_nat] at h
    exact h
  -- common denominator D = (T+1)!·(T+4)! = T!(T+4)!·(T+1) = (T+1)!(T+3)!·(T+4)
  have hD1 : cN K (fact (T + 1) * fact (T + 4)) = K.mul (cN K (fact T * fact (T + 4))) (cN K (T + 1)) := by
    rw [← cN_mul K]
    show cN K (fact T * (T + 1) * fact (T + 4)) = _
    rw [show fact T * (T + 1) * fact (T + 4) = fact T * fact (T + 4) * (T + 1) by lib_nat]
  have hD2 : cN K (fact (T + 1) * fact (T + 4)) = K.mul (cN K (fact (T + 1) * fact (T + 3))) (cN K (T + 4)) := by
    rw [← cN_mul K]
    show cN K (fact (T + 1) * (fact (T + 3) * (T + 3 + 1))) = _
    rw [show fact (T + 1) * (fact (T + 3) * (T + 3 + 1)) = fact (T + 1) * fact (T + 3) * (T + 4) by lib_nat]
  have hp := WilsonTuranF.fpos K O h1 h10 (T + 1) (T + 4)
  refine GridQ.cancel K O F _ _ _ hp.1 hp.2 ?_
  have nat := nat_base T (C (T + (T + 4)) (T + 2)) (C (T + (T + 4)) (T + 1))
    (by rw [show T + (T + 4) = (T + 1) + (T + 3) by lib_nat]; exact (TuranWin.up (T + 1) (T + 3)).symm)
  have le := cN_mono K O h1 _ _ nat
  have L : K.mul (cN K (fact (T + 1) * fact (T + 4))) (K.mul (cN K 4) a)
      = cN K (4 * (T + 1) * C (T + (T + 4)) (T + 2)) := by
    rw [hD1, cN_mul K (4 * (T + 1)), cN_mul K 4, ← eA]; lib_ring
  have Rr : K.mul (cN K (fact (T + 1) * fact (T + 4))) (K.add b (K.mul (cN K 3) c))
      = cN K ((T + 4) * C (T + (T + 4)) (T + 2) + 3 * (T + 1) * C (T + (T + 4)) (T + 1)) := by
    rw [cN_add K, cN_mul K (T + 4), cN_mul K (3 * (T + 1)), cN_mul K 3, ← eB, ← eC]
    have e : K.mul (cN K (fact (T + 1) * fact (T + 4))) (K.add b (K.mul (cN K 3) c))
        = K.add (K.mul (K.mul (cN K (fact (T + 1) * fact (T + 3))) (cN K (T + 4))) b)
          (K.mul (K.mul (cN K (fact T * fact (T + 4))) (cN K (T + 1))) (K.mul (cN K 3) c)) := by
      rw [← hD1, ← hD2]; lib_ring
    rw [e]; lib_ring
  rw [L, Rr]; exact le

end WilsonBase

#print axioms WilsonBase.natF0
#print axioms WilsonBase.nat_base
#print axioms WilsonBase.coF0
#print axioms WilsonBase.base_co
