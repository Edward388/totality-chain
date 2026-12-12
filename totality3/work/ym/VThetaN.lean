/-
  ym/VThetaN — T45, G56e-4b5f (a), large L, pair route (4b5f-6e, step e9a): the theta error of a pair window in closed form.
      mono_mul   0 ≤ a ≤ b, 0 ≤ c ≤ d  ⇒  a·c ≤ b·d
      cw_le      d < N, A, B ≥ 0  ⇒  (d+1)(A + B(d+1)²) ≤ N·(A + B·N²)
      sum_cw     Σ_{d<N} (d+1)(A + B(d+1)²) ≤ N·(N·(A + B·N²))
      theta_N    S_N(h_{A,B}) ≥ −2·Q^{2N+1}·N·(N·(A + B·N²))          (from VThetaAB.theta_eps_AB)
  Lean 4 core only, no axioms.
-/
import ym.VThetaAB
import ym.N0CellC
import ym.VDecK
import ym.VThetaErr

namespace VThetaN

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem mono_mul (a b c d : R) (ha : O.le K.zero a) (hab : O.le a b) (hc : O.le K.zero c) (hcd : O.le c d) :
    O.le (K.mul a c) (K.mul b d) := by
  have b0 := O.le_trans _ _ _ ha hab
  have s1 := O.mul_le_mul_right _ _ c hab hc
  have s2 := O.mul_le_mul_right _ _ b hcd b0
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ s2 (R2aAbs.leq K O _ _ (by lib_ring))))

theorem cw_le (h1 : O.le K.zero K.one) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (N d : Nat) (hd : d < N) :
    O.le (VThetaAB.cwAB K A B d) (K.mul (cN K N) (K.add A (K.mul B (K.mul (cN K N) (cN K N))))) := by
  have c0 := SU2CharExp.cN_nn K O h1 (d + 1)
  have cN' := SU2CharExp.cN_mono K O h1 (d + 1) N hd
  have sq := mono_mul K O _ _ _ _ c0 cN' c0 cN'
  have sq0 := O.mul_nonneg _ _ c0 c0
  have bq := O.mul_le_mul_right _ _ B sq hB
  have in0 : O.le K.zero (K.add A (K.mul B (K.mul (cN K (d + 1)) (cN K (d + 1))))) :=
    VDecK.nn_add K O _ _ hA (O.mul_nonneg _ _ hB sq0)
  have inl : O.le (K.add A (K.mul B (K.mul (cN K (d + 1)) (cN K (d + 1)))))
      (K.add A (K.mul B (K.mul (cN K N) (cN K N)))) :=
    O.add_le_add _ _ _ _ (O.le_refl A)
      (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ bq (R2aAbs.leq K O _ _ (by lib_ring))))
  exact mono_mul K O _ _ _ _ c0 cN' in0 inl

theorem sum_cw (h1 : O.le K.zero K.one) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) (N : Nat) :
    O.le (QBinom.sumN K (VThetaAB.cwAB K A B) N)
      (K.mul (cN K N) (K.mul (cN K N) (K.add A (K.mul B (K.mul (cN K N) (cN K N)))))) := by
  have s := VThetaSum.sum_le_lt K O (VThetaAB.cwAB K A B)
    (fun _ => K.mul (cN K N) (K.add A (K.mul B (K.mul (cN K N) (cN K N))))) N (fun d hd => cw_le K O h1 A B hA hB N d hd)
  rw [N0CellC.sumN_const] at s
  exact s

/-- **theta error of a pair window** -/
theorem theta_N (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Q : R) (hQ : Q ≠ K.zero)
    (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (hq0 : O.le K.zero (K.mul Q Q)) (hq1 : O.le (K.mul Q Q) K.one)
    (hqne : K.mul Q Q ≠ K.one) (N : Nat) (A B : R) (hA : O.le K.zero A) (hB : O.le K.zero B) :
    O.le (K.neg (K.mul (K.mul (K.add K.one K.one) (pwR K Q (2 * N + 1)))
        (K.mul (cN K N) (K.mul (cN K N) (K.add A (K.mul B (K.mul (cN K N) (cN K N))))))))
      (AltSplit.Sm K (VThetaAB.hAB K Q A B) N) := by
  have e := VThetaAB.theta_eps_AB K O F h1 h10 Q hQ hQ0 hQ1 hq0 hq1 hqne N A B hA hB
  have two0 : O.le K.zero (K.add K.one K.one) := VDecK.nn_add K O _ _ h1 h1
  have p0 := O.mul_nonneg _ _ two0 (VDecK.pw_nn K O h1 Q hQ0 (2 * N + 1))
  have m := O.mul_le_mul_right _ _ (K.mul (K.add K.one K.one) (pwR K Q (2 * N + 1))) (sum_cw K O h1 A B hA hB N) p0
  have n := VThetaErr.neg_le K O _ _ m
  exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.le_trans _ _ _ n (O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) e))

end VThetaN

#print axioms VThetaN.mono_mul
#print axioms VThetaN.cw_le
#print axioms VThetaN.sum_cw
#print axioms VThetaN.theta_N
