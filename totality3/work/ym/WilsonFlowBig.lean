/-
  ym/WilsonFlowBig — T45, G70 for β ≤ 8 (flow class): for 0 < t ≤ 4 the MK flow started from the normalised
  truncated Wilson weight wl(t, 28, M + 2) (truncation 29, M + 2 ≥ 65) stays v-good with a_n nonincreasing at
  every step. Ingredients: WilsonGood4.wl_good8, WilsonANonT.wilson_anoninc_big (2t ≤ 30), FlowStep.flow_step.
  Lean 4 core only, no axioms.
-/
import ym.WilsonGood4
import ym.WilsonANonT
import ym.WilsonFlow

namespace WilsonFlowBig

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the normalised Wilson start has a nonincreasing, 2t ≤ Kk + 2 -/
theorem wl_anoninc_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (htne : t ≠ K.zero) (Kk L : Nat) (ht : O.le (K.add t t) (cN K (Kk + 2))) :
    FlowStep.ANoninc K O (WilsonCone.wl K O F t Kk L) := by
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
    have a := WilsonANonT.wilson_anoninc_big K O F h1 h10 t ht0 Kk k ht
    have w := O.mul_le_mul_right _ _ (F.inv (cS K O F t 0 (Kk + 1))) a i0
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring

/-- t ≤ 4 ⇒ t² ≤ 16 and 2t ≤ 30 -/
theorem t4_bounds (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (ht4 : O.le t (cN K 4)) :
    O.le (K.mul t t) (cN K 16) ∧ O.le (K.add t t) (cN K (28 + 2)) := by
  have c4 := cN_nn K O h1 4
  have a := O.mul_le_mul_right _ _ t ht4 ht0
  have b := O.mul_le_mul_right _ _ (cN K 4) ht4 c4
  have e1 : K.mul (cN K 4) t = K.mul t (cN K 4) := by lib_ring
  have e2 : K.mul (cN K 4) (cN K 4) = cN K 16 := by rw [← cN_mul K]
  refine ⟨O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ e1) (O.le_trans _ _ _ b
    (TripleE.le_of_eq' K O _ _ e2))), ?_⟩
  have s := O.add_le_add _ _ _ _ ht4 ht4
  have e3 : K.add (cN K 4) (cN K 4) = cN K (4 + 4) := by rw [← cN_add K]
  exact O.le_trans _ _ _ s (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ e3) (cN_mono K O h1 (4 + 4) (28 + 2) (by decide)))

/-- **the Wilson MK flow stays in the class at every step for 0 < t ≤ 4 (β ≤ 8)**, start length M + 2 ≥ 65 -/
theorem wilson_flow8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht4 : O.le t (cN K 4)) (htne : t ≠ K.zero) (M : Nat) (hM : 63 ≤ M) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t 28 (M + 2)) M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F (WilsonCone.wl K O F t 28 (M + 2)) M k) ∧
      (FlowIter.itX K O F (WilsonCone.wl K O F t 28 (M + 2)) M k).length = FlowIter.itM M k + 2
  | 0 => by
    have b := t4_bounds K O h1 t ht0 ht4
    exact ⟨WilsonGood4.wl_good8 K O F h1 h10 t ht0 htne b.1 (M + 2) (Nat.succ_le_succ (Nat.succ_le_succ hM)),
      wl_anoninc_big K O F h1 h10 t ht0 htne 28 (M + 2) b.2, by
        show (WilsonCone.wl K O F t 28 (M + 2)).length = M + 2
        unfold WilsonCone.wl; exact WilsonGood.len_lmap _ 0 (M + 2)⟩
  | k + 1 => by
    have ⟨hg, ha, hl⟩ := wilson_flow8 h1 h10 t ht0 ht4 htne M hM k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    refine ⟨fs.1, fs.2, ?_⟩
    show (FlowStep.mk K O F _ (FlowIter.itM M k)).length = 4 * FlowIter.itM M k + 3 + 2
    exact FlowStep.len_mk K O F _ _

/-- t ≤ T ⇒ t² ≤ T² and 2t ≤ 2T (T a natural number) -/
theorem tN_bounds (h1 : O.le K.zero K.one) (T : Nat) (t : R) (ht0 : O.le K.zero t) (htT : O.le t (cN K T)) :
    O.le (K.mul t t) (cN K (T * T)) ∧ O.le (K.add t t) (cN K (T + T)) := by
  have cT := cN_nn K O h1 T
  have a := O.mul_le_mul_right _ _ t htT ht0
  have b := O.mul_le_mul_right _ _ (cN K T) htT cT
  have e1 : K.mul (cN K T) t = K.mul t (cN K T) := by lib_ring
  have e2 : K.mul (cN K T) (cN K T) = cN K (T * T) := by rw [← cN_mul K]
  refine ⟨O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ e1) (O.le_trans _ _ _ b
    (TripleE.le_of_eq' K O _ _ e2))), ?_⟩
  have s := O.add_le_add _ _ _ _ htT htT
  exact O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ (by rw [← cN_add K]))

/-- **β ≤ 16**: the Wilson MK flow (truncation 80, start length ≥ 257) stays in the class at every step -/
theorem wilson_flow16 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht8 : O.le t (cN K 8)) (htne : t ≠ K.zero) (M : Nat) (hM : 255 ≤ M) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t 79 (M + 2)) M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F (WilsonCone.wl K O F t 79 (M + 2)) M k) ∧
      (FlowIter.itX K O F (WilsonCone.wl K O F t 79 (M + 2)) M k).length = FlowIter.itM M k + 2
  | 0 => by
    have b := tN_bounds K O h1 8 t ht0 ht8
    exact ⟨WilsonGood4.wl_good16 K O F h1 h10 t ht0 htne b.1 (M + 2) (Nat.succ_le_succ (Nat.succ_le_succ hM)),
      wl_anoninc_big K O F h1 h10 t ht0 htne 79 (M + 2) (O.le_trans _ _ _ b.2 (cN_mono K O h1 _ _ (by decide))), by
        show (WilsonCone.wl K O F t 79 (M + 2)).length = M + 2
        unfold WilsonCone.wl; exact WilsonGood.len_lmap _ 0 (M + 2)⟩
  | k + 1 => by
    have ⟨hg, ha, hl⟩ := wilson_flow16 h1 h10 t ht0 ht8 htne M hM k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    refine ⟨fs.1, fs.2, ?_⟩
    show (FlowStep.mk K O F _ (FlowIter.itM M k)).length = 4 * FlowIter.itM M k + 3 + 2
    exact FlowStep.len_mk K O F _ _

/-- **β ≤ 64**: the Wilson MK flow (truncation 320, start length ≥ 4097) stays in the class at every step -/
theorem wilson_flow64 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t)
    (ht32 : O.le t (cN K 32)) (htne : t ≠ K.zero) (M : Nat) (hM : 4095 ≤ M) :
    ∀ k, L1Full.Good K O (FlowIter.itX K O F (WilsonCone.wl K O F t 319 (M + 2)) M k) ∧
      FlowStep.ANoninc K O (FlowIter.itX K O F (WilsonCone.wl K O F t 319 (M + 2)) M k) ∧
      (FlowIter.itX K O F (WilsonCone.wl K O F t 319 (M + 2)) M k).length = FlowIter.itM M k + 2
  | 0 => by
    have b := tN_bounds K O h1 32 t ht0 ht32
    exact ⟨WilsonGood4.wl_good64 K O F h1 h10 t ht0 htne b.1 (M + 2) (Nat.succ_le_succ (Nat.succ_le_succ hM)),
      wl_anoninc_big K O F h1 h10 t ht0 htne 319 (M + 2) (O.le_trans _ _ _ b.2 (cN_mono K O h1 _ _ (by decide))), by
        show (WilsonCone.wl K O F t 319 (M + 2)).length = M + 2
        unfold WilsonCone.wl; exact WilsonGood.len_lmap _ 0 (M + 2)⟩
  | k + 1 => by
    have ⟨hg, ha, hl⟩ := wilson_flow64 h1 h10 t ht0 ht32 htne M hM k
    have fs := FlowStep.flow_step K O F h1 h10 _ hg _ hl ha
    refine ⟨fs.1, fs.2, ?_⟩
    show (FlowStep.mk K O F _ (FlowIter.itM M k)).length = 4 * FlowIter.itM M k + 3 + 2
    exact FlowStep.len_mk K O F _ _

end WilsonFlowBig

#print axioms WilsonFlowBig.wl_anoninc_big
#print axioms WilsonFlowBig.t4_bounds
#print axioms WilsonFlowBig.wilson_flow8
#print axioms WilsonFlowBig.tN_bounds
#print axioms WilsonFlowBig.wilson_flow16
#print axioms WilsonFlowBig.wilson_flow64
