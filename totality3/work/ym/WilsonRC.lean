/-
  ym/WilsonRC — T45, G74 (small-β leg): the normalised truncated SU(2) Wilson weight has the ratio class
  RC t (x_{n+1} ≤ t x_n), and for 0 < t ≤ 1 with (4t)⁴ ≤ t (e.g. t ≤ 1/8) the whole Wilson MK flow
  (FlowStep.mk iterates) keeps v-goodness, a nonincreasing and RC t at every step, every truncation and length.
  Ingredients: WilsonGood.A_ratio ((n+2)A_{n+1} ≤ tA_n), WilsonFlow.wilson_flow, FlowRatio.flow_ratio.
  Lean 4 core only, no axioms.
-/
import ym.WilsonFlow
import ym.FlowRatio

namespace WilsonRC

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- c_{n+1} ≤ t c_n for the truncated Wilson coefficients (t ≥ 0) -/
theorem cn_le (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (n Kk : Nat) :
    O.le (cS K O F t (n + 1) Kk) (K.mul t (cS K O F t n Kk)) := by
  rw [WilsonTuranF.cS_eq K O F h1 h10 t (n + 1) Kk, WilsonTuranF.cS_eq K O F h1 h10 t n Kk]
  have An : O.le K.zero (WilsonTuranF.A K O F t n Kk) := by
    unfold WilsonTuranF.A
    rw [WilsonTuranF.ev_pL]
    refine O.mul_nonneg _ _ (AreaLower.pw_nn K O t ht0 h1 n) (OneFactor.sum_nn K O _ (fun k => ?_) Kk)
    have hD := WilsonTuranF.fpos K O h1 h10 k (n + k + 1)
    exact O.mul_nonneg _ _ (F.inv_pos _ hD.1 hD.2) (AreaLower.pw_nn K O _ (O.mul_nonneg _ _ ht0 ht0) h1 k)
  have r := WilsonGood.A_ratio K O F h1 h10 t ht0 n Kk
  have one : O.le K.one (cN K (n + 1)) := by
    have := cN_mono K O h1 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    rw [show cN K 1 = K.one by unfold cN; lib_ring] at this
    exact this
  have w := O.mul_le_mul_right _ _ (K.mul t (WilsonTuranF.A K O F t n Kk)) one (O.mul_nonneg _ _ ht0 An)
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ r (O.le_trans _ _ _
    (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))))
  · show K.mul (cN K (n + 2)) (WilsonTuranF.A K O F t (n + 1) Kk) = _; rfl
  · lib_ring
  · lib_ring

/-- the normalised Wilson start has the ratio class RC t -/
theorem wl_RC (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht1 : O.le t K.one) (htne : t ≠ K.zero) (Kk L : Nat) : RatioStep.RC K O t (WilsonCone.wl K O F t Kk L) := by
  have g := WilsonGood.wl_good K O F h1 h10 t ht0 ht1 htne Kk L
  have c0 := WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)
  have i0 := F.inv_pos _ c0 (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
  refine ⟨g.1, fun k => ?_⟩
  cases Nat.lt_or_ge (k + 1) L with
  | inr h =>
    have e : co K (WilsonCone.wl K O F t Kk L) (k + 1) = K.zero := by
      unfold WilsonCone.wl; exact RatioStep.co_lmap_ge K _ L 0 (k + 1) h
    rw [e]
    exact O.mul_nonneg _ _ ht0 (g.1 k)
  | inl h =>
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ L 0 (k + 1) h, RatioStep.co_lmap K _ L 0 k (Nat.lt_of_succ_lt h),
      Nat.zero_add, Nat.zero_add]
    have a := cn_le K O F h1 h10 t ht0 k (Kk + 1)
    have w := O.mul_le_mul_right _ _ (F.inv (cS K O F t 0 (Kk + 1))) a i0
    refine O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_)
    lib_ring

/-- **the Wilson MK flow keeps v-goodness, a nonincreasing and RC t at every step** for 0 < t ≤ 1, (4t)⁴ ≤ t -/
theorem wilson_rc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht1 : O.le t K.one) (htne : t ≠ K.zero) (h4 : O.le (pwR K (K.add (K.add t t) (K.add t t)) 4) t) (Kk M : Nat) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M k) ∧
      (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M k).length = FlowIter.itM M k + 2 ∧
      RatioStep.RC K O t (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M k) := by
  have s := WilsonFlow.wilson_flow K O F h1 h10 t ht0 ht1 htne Kk M 0
  exact FlowRatio.flow_ratio K O F h1 h10 _ M s.1 s.2.1 s.2.2 (fun _ => t) (fun _ => ht0) (fun _ => h4)
    (wl_RC K O F h1 h10 t ht0 ht1 htne Kk (M + 2))

end WilsonRC

#print axioms WilsonRC.cn_le
#print axioms WilsonRC.wl_RC
#print axioms WilsonRC.wilson_rc
