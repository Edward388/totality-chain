/-
  ym/WilsonFlow — T45, G70b: for 0 < t ≤ 1 (β ≤ 2) the MK flow started from the normalised truncated SU(2)
  Wilson weight wl(t, Kk, M+2) stays in the flow class (v-good and a_n = X_n/(n+1) nonincreasing) at every step k,
  for every truncation Kk and every starting length.
  Ingredients: WilsonGood.wl_good (start is v-good), WilsonANon.wilson_anoninc (start has a nonincreasing),
  FlowStep.flow_step (one MK step keeps the class), FlowStep.len_mk. Lean 4 core only, no axioms.
-/
import ym.WilsonGood
import ym.FlowIter

namespace WilsonFlow

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the normalised Wilson start has a nonincreasing (t ≤ 2) -/
theorem wl_anoninc (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht : O.le t (cN K 2)) (htne : t ≠ K.zero) (Kk L : Nat) : FlowStep.ANoninc K O (WilsonCone.wl K O F t Kk L) := by
  have c0 := WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)
  have i0 := F.inv_pos _ c0 (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
  intro k
  cases Nat.lt_or_ge (k + 1) L with
  | inr h =>
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap_ge K _ L 0 (k + 1) h, show K.mul K.zero (cN K (k + 1)) = K.zero by lib_ring]
    refine O.mul_nonneg _ _ ?_ (cN_nn K O h1 (k + 2))
    cases Nat.lt_or_ge k L with
    | inl h' =>
      rw [RatioStep.co_lmap K _ L 0 k h', Nat.zero_add]
      exact O.mul_nonneg _ _ (WilsonGood.cS_nn K O F h1 h10 t ht0 k (Kk + 1)) i0
    | inr h' => rw [RatioStep.co_lmap_ge K _ L 0 k h']; exact O.le_refl _
  | inl h =>
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ L 0 (k + 1) h, RatioStep.co_lmap K _ L 0 k (Nat.lt_of_succ_lt h),
      Nat.zero_add, Nat.zero_add]
    have a := WilsonANon.wilson_anoninc K O F h1 h10 t ht0 ht (Kk + 1) k
    have w := O.mul_le_mul_right _ _ (F.inv (cS K O F t 0 (Kk + 1))) a i0
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring

theorem one_le_two (h1 : O.le K.zero K.one) : O.le K.one (cN K 2) := by
  have := cN_mono K O h1 1 2 (Nat.le_succ 1)
  rw [show cN K 1 = K.one by unfold cN; lib_ring] at this
  exact this

/-- **the Wilson MK flow stays in the class at every step** (0 < t ≤ 1, every truncation Kk, every length M + 2) -/
theorem wilson_flow (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht1 : O.le t K.one) (htne : t ≠ K.zero) (Kk M : Nat) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M k) ∧
      (FlowIter.itX K O F (WilsonCone.wl K O F t Kk (M + 2)) M k).length = FlowIter.itM M k + 2
  | 0 => ⟨WilsonGood.wl_good K O F h1 h10 t ht0 ht1 htne Kk (M + 2),
      wl_anoninc K O F h1 h10 t ht0 (O.le_trans _ _ _ ht1 (one_le_two K O h1)) htne Kk (M + 2), by
        show (WilsonCone.wl K O F t Kk (M + 2)).length = M + 2
        unfold WilsonCone.wl; exact WilsonGood.len_lmap _ 0 (M + 2)⟩
  | k + 1 => by
    have ⟨hg, ha, hl⟩ := wilson_flow h1 h10 t ht0 ht1 htne Kk M k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    refine ⟨fs.1, fs.2, ?_⟩
    show (FlowStep.mk K O F _ (FlowIter.itM M k)).length = 4 * FlowIter.itM M k + 3 + 2
    exact FlowStep.len_mk K O F _ _

end WilsonFlow

#print axioms WilsonFlow.wl_anoninc
#print axioms WilsonFlow.one_le_two
#print axioms WilsonFlow.wilson_flow
