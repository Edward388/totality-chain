/-
  ym/VGgCore — T45, G78m 6f-A′-2c: the error budget of the box moments, as pure ordered-ring algebra.
  x = 1 − Q², w ≥ x, 10x ≤ 1, w ≤ 1, A ≥ 1 with 3 ≤ A²x, the theta bounds 4|A·T| ≤ 3x², 729|A·t| ≤ x⁴ (VThEv),
  m²w² ≤ 6, two window tails 0 ≤ dA, dV ≤ 32τ with 20000τ ≤ w⁴:
    b_add, b_neg, b_eq   the two-sided bound B is additive, symmetric and congruent
    wa       30x² ≤ w²A²
    pT       |80T| ≤ 2w²A
    pt       |80m²t| ≤ w²A
    pd       |80(dV − m²dA)| ≤ w²A
    core     **|20((dV − m²dA) ± (T − m²t))| ≤ w²A**
  Lean 4 core only, no axioms.
-/
import ym.VTh4x
import ym.RingZ

namespace VGgCore

open YMChain LinkIntegral SU2Char VTh4x

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem lby (a b E : R) (hE : O.le K.zero E) (e : E = K.add b (K.neg a)) : O.le a b :=
  VThetaLo.le_of_sub_nn K O a b (O.le_trans _ _ _ hE (R2aAbs.leq K O _ _ e))

theorem b_add (b b' a a' : R) (h : B K O b a) (h' : B K O b' a') : B K O (K.add b b') (K.add a a') :=
  ⟨O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ h.1 h'.1), O.add_le_add _ _ _ _ h.2 h'.2⟩

theorem b_neg (b a : R) (h : B K O b a) : B K O b (K.neg a) :=
  ⟨lby K O _ _ _ (VHPart.le_sub K O _ _ h.2) (by lib_ring), lby K O _ _ _ (VHPart.le_sub K O _ _ h.1) (by lib_ring)⟩

theorem b_eq (b b' a a' : R) (h : B K O b a) (eb : b = b') (ea : a = a') : B K O b' a' := by
  rw [← eb, ← ea]; exact h

section
variable (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x w A0 T t dA dV mm τ : R)
  (hx0 : O.le K.zero x) (hxw : O.le x w) (hx10 : O.le (K.mul (cN K 10) x) K.one) (hw1 : O.le w K.one)
  (hwp : YMChain.Pos K O w) (hA : YMChain.Pos K O A0) (hA1 : O.le K.one A0)
  (h3 : O.le (cN K 3) (K.mul (K.mul A0 A0) x))

include h1 hx0 hxw hx10 hwp hA h3 in
theorem wa : O.le (K.mul (cN K 30) (K.mul x x)) (K.mul (K.mul w w) (K.mul A0 A0)) := by
  have w0 := O.le_trans _ _ _ hx0 hxw
  have q1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ hA.1 hA.1) (O.mul_nonneg _ _ (VHPart.le_sub K O _ _ hxw) (HeatGoodL.add_nn K O _ _ w0 hx0))
  have q2 := O.mul_nonneg _ _ hx0 (VHPart.le_sub K O _ _ h3)
  have q3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 3) hx0) (VHPart.le_sub K O _ _ hx10)
  refine lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) q3) ?_
  unfold cN; ring_z

include h1 h10 hx0 hxw hx10 hwp hA h3 in
theorem pT (hT : B K O (K.mul (cN K 3) (K.mul x x)) (K.mul (cN K 4) (K.mul A0 T))) :
    B K O (K.mul (cN K 2) (K.mul (K.mul w w) A0)) (K.mul (cN K 80) T) := by
  have h := b_smul K O (cN K 20) _ _ (B2Box.cN_nn K O h1 20) hT
  have W := wa K O h1 x w A0 hx0 hxw hx10 hwp hA h3
  have h' := b_mono K O _ (K.mul A0 (K.mul (cN K 2) (K.mul (K.mul w w) A0))) _ h
    (lby K O _ _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2) (VHPart.le_sub K O _ _ W)) (by unfold cN; ring_z))
  exact b_cancel K O A0 _ _ hA (b_eq K O _ _ _ _ h' rfl (by unfold cN; ring_z))

include h1 h10 hx0 hxw hx10 hwp hA h3 in
theorem pt (hm0 : O.le K.zero mm) (hm : O.le (K.mul mm (K.mul w w)) (cN K 6))
    (ht : B K O (K.mul (K.mul x x) (K.mul x x)) (K.mul (cN K 729) (K.mul A0 t))) :
    B K O (K.mul (K.mul w w) A0) (K.mul (cN K 80) (K.mul mm t)) := by
  have w0 := O.le_trans _ _ _ hx0 hxw
  have h := b_smul K O (K.mul (cN K 80) mm) _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 80) hm0) ht
  have W := wa K O h1 x w A0 hx0 hxw hx10 hwp hA h3
  have xx := O.mul_nonneg _ _ hx0 hx0
  have d1 := O.mul_nonneg _ _ (VHPart.le_sub K O _ _ hxw) (HeatGoodL.add_nn K O _ _ w0 hx0)
  have q1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 80) hm0) xx) d1
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 80) xx) (VHPart.le_sub K O _ _ hm)
  have q3 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 16) (VHPart.le_sub K O _ _ W)
  have q4 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 713) (O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 w0) (O.mul_nonneg _ _ hA.1 hA.1))
  have h' := b_mono K O _ (K.mul (K.mul (cN K 729) A0) (K.mul (K.mul w w) A0)) _ h
    (lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) q3) q4) (by unfold cN; ring_z))
  have c := B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 728) hA
  exact b_cancel K O _ _ _ c (b_eq K O _ _ _ _ h' rfl (by unfold cN; ring_z))

include h1 h10 hx0 hxw hwp hA hA1 hw1 in
theorem pd (hm0 : O.le K.zero mm) (hm : O.le (K.mul mm (K.mul w w)) (cN K 6))
    (hdA0 : O.le K.zero dA) (hdA : O.le dA (K.mul (cN K 32) τ)) (hdV0 : O.le K.zero dV) (hdV : O.le dV (K.mul (cN K 32) τ))
    (hτ : O.le (K.mul (cN K 20000) τ) (K.mul (K.mul w w) (K.mul w w))) :
    B K O (K.mul (K.mul w w) A0) (K.mul (cN K 80) (K.add dV (K.neg (K.mul mm dA)))) := by
  have w0 := O.le_trans _ _ _ hx0 hxw
  have τ0 : O.le K.zero (K.mul (cN K 32) τ) := O.le_trans _ _ _ hdA0 hdA
  have hb : B K O (K.mul (K.mul (cN K 32) τ) (K.add K.one mm)) (K.add dV (K.neg (K.mul mm dA))) := by
    constructor
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ hdV0 (O.mul_nonneg _ _ hm0 (VHPart.le_sub K O _ _ hdA))) τ0)
        (by unfold cN; ring_z)
    · exact lby K O _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hdV) (O.mul_nonneg _ _ hm0 hdA0))
        (O.mul_nonneg _ _ hm0 τ0)) (by unfold cN; ring_z)
  have h := b_smul K O (cN K 80) _ _ (B2Box.cN_nn K O h1 80) hb
  have t0 : O.le K.zero τ := by
    have p := B2Box.pos_succ K O h1 h10 31
    exact B2Box.nn_cancel K O _ _ p τ0
  have q1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2560) t0)
    (HeatGoodL.add_nn K O _ _ (VHPart.le_sub K O _ _ hw1) (O.mul_nonneg _ _ w0 (VHPart.le_sub K O _ _ hw1)))
  have q2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2560) t0) (VHPart.le_sub K O _ _ hm)
  have q3 := O.mul_nonneg _ _ (B2Box.cN_nn K O h1 2080) t0
  have q4 := VHPart.le_sub K O _ _ hτ
  have q5 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ w0 w0) (O.mul_nonneg _ _ w0 w0)) (VHPart.le_sub K O _ _ hA1)
  have ww : YMChain.Pos K O (K.mul w w) := B2Box.pos_mul K O _ _ hwp hwp
  have le : O.le (K.mul (cN K 80) (K.mul (K.mul (cN K 32) τ) (K.add K.one mm))) (K.mul (K.mul w w) A0) := by
    apply VThetaLo.le_of_sub_nn K O
    apply B2Box.nn_cancel K O _ _ ww
    exact O.le_trans _ _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ q1 q2) q3) q4) q5)
      (R2aAbs.leq K O _ _ (by unfold cN; ring_z))
  exact b_mono K O _ _ _ h le

include h1 h10 hx0 hxw hx10 hwp hA hA1 hw1 h3 in
theorem core (hm0 : O.le K.zero mm) (hm : O.le (K.mul mm (K.mul w w)) (cN K 6))
    (hT : B K O (K.mul (cN K 3) (K.mul x x)) (K.mul (cN K 4) (K.mul A0 T)))
    (ht : B K O (K.mul (K.mul x x) (K.mul x x)) (K.mul (cN K 729) (K.mul A0 t)))
    (hdA0 : O.le K.zero dA) (hdA : O.le dA (K.mul (cN K 32) τ)) (hdV0 : O.le K.zero dV) (hdV : O.le dV (K.mul (cN K 32) τ))
    (hτ : O.le (K.mul (cN K 20000) τ) (K.mul (K.mul w w) (K.mul w w))) :
    B K O (K.mul (K.mul w w) A0) (K.mul (cN K 20) (K.add (K.add dV (K.neg (K.mul mm dA))) (K.add T (K.neg (K.mul mm t)))))
    ∧ B K O (K.mul (K.mul w w) A0) (K.mul (cN K 20) (K.add (K.add dV (K.neg (K.mul mm dA))) (K.neg (K.add T (K.neg (K.mul mm t)))))) := by
  have a := pd K O h1 h10 x w A0 dA dV mm τ hx0 hxw hw1 hwp hA hA1 hm0 hm hdA0 hdA hdV0 hdV hτ
  have b := pT K O h1 h10 x w A0 T hx0 hxw hx10 hwp hA h3 hT
  have c := pt K O h1 h10 x w A0 t mm hx0 hxw hx10 hwp hA h3 hm0 hm ht
  have e := b_add K O _ _ _ _ b (b_neg K O _ _ c)
  have p4 := B2Box.pos_succ K O h1 h10 3
  constructor
  · have s := b_add K O _ _ _ _ a e
    exact b_cancel K O (cN K 4) _ _ p4 (b_eq K O _ _ _ _ s (by unfold cN; ring_z) (by unfold cN; ring_z))
  · have s := b_add K O _ _ _ _ a (b_neg K O _ _ e)
    exact b_cancel K O (cN K 4) _ _ p4 (b_eq K O _ _ _ _ s (by unfold cN; ring_z) (by unfold cN; ring_z))
end

#print axioms VGgCore.lby
#print axioms VGgCore.b_add
#print axioms VGgCore.b_neg
#print axioms VGgCore.b_eq
#print axioms VGgCore.wa
#print axioms VGgCore.pT
#print axioms VGgCore.pt
#print axioms VGgCore.pd
#print axioms VGgCore.core

end VGgCore
