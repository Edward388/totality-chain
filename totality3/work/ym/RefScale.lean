/-
  ym/RefScale — T45, G78g route (B): positive rescaling of references. The rung certificates work with integer lists
  on a common scale S, so the reference used in the ladder is S·refL. Rescaling by s > 0 keeps v-goodness and
  "a nonincreasing", and the comparison X ≼ B is unchanged when B is rescaled. Lean 4 core only, no axioms.
-/
import ym.MkExt
import ym.FlowCmp

namespace RefScale

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem mul_ne' (a b : R) (ha : O.le K.zero a) (hane : a ≠ K.zero) (hbne : b ≠ K.zero) : K.mul a b ≠ K.zero :=
  fun e => hbne (O.pos_mul_eq_zero _ _ ha hane e)

/-- an inequality survives multiplication by s² (s ≥ 0) -/
theorem le_sq (s x y : R) (hs : O.le K.zero s) (h : O.le x y) : O.le (K.mul (K.mul s s) x) (K.mul (K.mul s s) y) := by
  have w := O.mul_le_mul_right _ _ (K.mul s s) h (O.mul_nonneg _ _ hs hs)
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **v-goodness survives positive rescaling** -/
theorem good_scale (s : R) (hs : O.le K.zero s) (hsne : s ≠ K.zero) (X : List R) (hg : L1Full.Good K O X) :
    L1Full.Good K O (Projective.scaleL K s X) := by
  refine ⟨fun j => ?_, fun j hj => ?_, fun m => ?_, ?_⟩
  · rw [FlowRatio.co_scale K s X j]; exact O.mul_nonneg _ _ hs (hg.1 j)
  · rw [MkExt.len_scale K s X] at hj
    rw [FlowRatio.co_scale K s X j]; exact mul_ne' K O _ _ hs hsne (hg.2.1 j hj)
  · have v := le_sq K O s _ _ hs (hg.2.2.1 m)
    unfold HalfRatio.VV at v ⊢
    rw [FlowRatio.co_scale K s X m, FlowRatio.co_scale K s X (m + 1), FlowRatio.co_scale K s X (m + 2),
      FlowRatio.co_scale K s X (m + 3)]
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ v (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  · have v := le_sq K O s _ _ hs hg.2.2.2
    rw [FlowRatio.co_scale K s X 0, FlowRatio.co_scale K s X 1, FlowRatio.co_scale K s X 2]
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ v (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **"a nonincreasing" survives positive rescaling** -/
theorem anon_scale (s : R) (hs : O.le K.zero s) (X : List R) (ha : FlowStep.ANoninc K O X) :
    FlowStep.ANoninc K O (Projective.scaleL K s X) := fun k => by
  rw [FlowRatio.co_scale K s X (k + 1), FlowRatio.co_scale K s X k]
  have w := O.mul_le_mul_right _ _ s (ha k) hs
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

include F in
/-- **rescaling the reference keeps the comparison**: W ≼ B and s > 0 give W ≼ s·B (weight g/s) -/
theorem below_scale (s : R) (hs : O.le K.zero s) (hsne : s ≠ K.zero) (W B : List R) (hb : FlowCmp.Below K O W B) :
    FlowCmp.Below K O W (Projective.scaleL K s B) := by
  obtain ⟨g, hdec, hnn, heq⟩ := hb
  have ip := F.inv_pos _ hs hsne
  have i := F.mul_inv _ hsne
  refine ⟨fun m => K.mul (g m) (F.inv s), fun m => O.mul_le_mul_right _ _ _ (hdec m) ip,
    fun m => O.mul_nonneg _ _ (hnn m) ip, fun k => ?_⟩
  rw [FlowRatio.co_scale K s B k, heq k,
    show K.mul (K.mul s (co K B k)) (K.mul (g k) (F.inv s)) = K.mul (K.mul (co K B k) (g k)) (K.mul s (F.inv s)) by lib_ring,
    i]
  lib_ring

/-- **rescaling the compared list keeps the comparison**: W ≼ B and s ≥ 0 give s·W ≼ B (weight s·g) -/
theorem below_scale_left (s : R) (hs : O.le K.zero s) (W B : List R) (hb : FlowCmp.Below K O W B) :
    FlowCmp.Below K O (Projective.scaleL K s W) B := by
  obtain ⟨g, hdec, hnn, heq⟩ := hb
  refine ⟨fun m => K.mul s (g m), fun m => ?_, fun m => O.mul_nonneg _ _ hs (hnn m), fun k => ?_⟩
  · show O.le (K.mul s (g (m + 1))) (K.mul s (g m))
    have w := O.mul_le_mul_right _ _ s (hdec m) hs
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  · show co K (Projective.scaleL K s W) k = K.mul (co K B k) (K.mul s (g k))
    rw [FlowRatio.co_scale K s W k, heq k]; lib_ring

end RefScale

#print axioms RefScale.mul_ne'
#print axioms RefScale.le_sq
#print axioms RefScale.good_scale
#print axioms RefScale.anon_scale
#print axioms RefScale.below_scale
#print axioms RefScale.below_scale_left
