/-
  ym/FlowRC — T45, G74 piece: the uniform ratio class passes down the LR order.
  If W = B·g with g >= 0 nonincreasing (FlowCmp.Below) and B has x_{n+1} <= σ x_n (RatioStep.RC σ), then so does W.
  With FlowCmp.cmp_iter: once a reference MK flow enters a ratio class, every v-good flow below it does too.
  Lean 4 core only, no axioms.
-/
import ym.FlowCmp
import ym.RatioStep

namespace FlowRC

open YMChain SU2Haar SU2Char Fusion MigdalCone CgSplit HeatPair QBinom LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem below_RC (σ : R) (hσ : O.le K.zero σ) (W B : List R) (hb : FlowCmp.Below K O W B) (hB : RatioStep.RC K O σ B) :
    RatioStep.RC K O σ W := by
  obtain ⟨g, gd, gn, gx⟩ := hb
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [gx k]; exact O.mul_nonneg _ _ (hB.1 k) (gn k)
  · rw [gx (k + 1), gx k]
    have a := O.mul_le_mul_right _ _ (g (k + 1)) (hB.2 k) (gn (k + 1))
    have b := O.mul_le_mul_right _ _ (K.mul σ (co K B k)) (gd k) (O.mul_nonneg _ _ hσ (hB.1 k))
    refine O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ b (TripleE.le_of_eq' K O _ _ ?_)))
    · lib_ring
    · lib_ring

/-- along the two flows: if the reference flow is in RC σ at step k, so is the compared flow -/
theorem flow_RC (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (X Mh : List R) (M : Nat)
    (h0 : FlowCmp.Pair K O X Mh M) (σ : R) (hσ : O.le K.zero σ) (k : Nat)
    (hM : RatioStep.RC K O σ (FlowIter.itX K O F Mh M k)) : RatioStep.RC K O σ (FlowIter.itX K O F X M k) :=
  below_RC K O σ hσ _ _ (FlowCmp.cmp_iter K O F h1 h10 X Mh M h0 k).2.2.2.2.2.2 hM

end FlowRC

#print axioms FlowRC.below_RC
#print axioms FlowRC.flow_RC
