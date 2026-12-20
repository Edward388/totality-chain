/-
  ym/VLrEndM — T45, G78m 6f-A′-2c: the end condition of the L = ∞ piece of heat-lr, the moment inequality.
  For moments G(n+2), G(n+3) within η of V − (n+j)²·A (VSosP.Near form), 2wV ≤ (2 + w)A, 20η ≤ w²A, (1 + w)·Q² = 1, w ≤ 1:
    mom_end   **(n + 2)·G(n+2) ≤ (n + 1)·Q²·G(n+3)  when 2n·w ≥ 3**
  The proof: 320w⁴·((n+1)G(n+3) − (1+w)(n+2)G(n+2)) is a sum of nonnegative terms, the last one A·H(2nw − 3, w) with
  H(s, w) = 360w² + 2080w³ + 4400w⁴ + w⁵(2192 − 72w − 32w²) + s(600w² + 2240w³ + w⁴(1840 − 16w − 8w²)) + 280s²w² + 480s²w³ + 40s³w².
  Lean 4 core only, no axioms.
-/
import ym.VGgCore
import ym.RingZ
import ym.DiagRho

namespace VLrEndM

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem mom_end (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (nr w A V η G2 G3 z : R)
    (hz : K.mul (K.add K.one w) z = K.one) (hn0 : O.le K.zero nr) (hw : YMChain.Pos K O w) (hw1 : O.le w K.one)
    (hA : O.le K.zero A)
    (hV1 : O.le (K.mul (cN K 2) (K.mul w V)) (K.mul (K.add (cN K 2) w) A))
    (hη : O.le (K.mul (cN K 20) η) (K.mul (K.mul w w) A))
    (hnw : O.le (cN K 3) (K.mul (cN K 2) (K.mul nr w)))
    (hG2 : O.le G2 (K.add (K.add V (K.neg (K.mul (K.mul (K.add nr (cN K 2)) (K.add nr (cN K 2))) A))) η))
    (hG3 : O.le (K.add (K.add V (K.neg (K.mul (K.mul (K.add nr (cN K 3)) (K.add nr (cN K 3))) A))) (K.neg η)) G3) :
    O.le (K.mul (K.add nr (cN K 2)) G2) (K.mul (K.mul (K.add nr (cN K 1)) z) G3) := by
  have c : ∀ k, O.le K.zero (cN K k) := fun k => B2Box.cN_nn K O h1 k
  have w0 := hw.1
  have s0 := VHPart.le_sub K O _ _ hnw
  have u1 := VHPart.le_sub K O _ _ hw1
  have p1 := VHPart.le_sub K O _ _ hG3
  have p2 := VHPart.le_sub K O _ _ hG2
  have p3 := VHPart.le_sub K O _ _ hV1
  have p4 := VHPart.le_sub K O _ _ hη
  have n1 := HeatGoodL.add_nn K O _ _ hn0 (c 1)
  have n2 := HeatGoodL.add_nn K O _ _ hn0 (c 2)
  have q0 := HeatGoodL.add_nn K O _ _ h1 w0
  have ww := O.mul_nonneg _ _ w0 w0
  have w3 := O.mul_nonneg _ _ ww w0
  have w4 := O.mul_nonneg _ _ ww ww
  have a1 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 320) w4) n1) p1
  have a2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 320) w4) q0) n2) p2
  have a3 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 160) w3) (HeatGoodL.add_nn K O _ _ h1 (O.mul_nonneg _ _ w0 n2))) p3
  have a4 := O.mul_nonneg _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 16) w4) (HeatGoodL.add_nn K O _ _ n1 (O.mul_nonneg _ _ q0 n2))) p4
  -- H(s, w) ≥ 0
  have k5 := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (c 2088) (O.mul_nonneg _ _ (c 72) u1)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 32) u1) q0)
  have k4 := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (c 1816) (O.mul_nonneg _ _ (c 16) u1)) (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 8) u1) q0)
  have hH := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
      (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _
        (O.mul_nonneg _ _ (c 360) ww) (O.mul_nonneg _ _ (c 2080) w3)) (O.mul_nonneg _ _ (c 4400) w4))
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ w4 w0) k5))
        (O.mul_nonneg _ _ s0 (HeatGoodL.add_nn K O _ _ (O.mul_nonneg _ _ (c 600) ww) (O.mul_nonneg _ _ (c 2240) w3))))
        (O.mul_nonneg _ _ (O.mul_nonneg _ _ s0 w4) k4))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 280) (O.mul_nonneg _ _ s0 s0)) ww))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 480) (O.mul_nonneg _ _ s0 s0)) w3))
      (O.mul_nonneg _ _ (O.mul_nonneg _ _ (c 40) (O.mul_nonneg _ _ (O.mul_nonneg _ _ s0 s0) s0)) ww)
  have a5 := O.mul_nonneg _ _ hA hH
  have tot := HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ (HeatGoodL.add_nn K O _ _ a1 a2) a3) a4) a5
  have X0 : O.le K.zero (K.add (K.mul (K.add nr (cN K 1)) G3) (K.neg (K.mul (K.mul (K.add K.one w) (K.add nr (cN K 2))) G2))) := by
    have p320 : YMChain.Pos K O (K.mul (cN K 320) (K.mul (K.mul w w) (K.mul w w))) :=
      B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 319) (B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ hw hw) (B2Box.pos_mul K O _ _ hw hw))
    apply B2Box.nn_cancel K O _ _ p320
    refine O.le_trans _ _ _ tot (R2aAbs.leq K O _ _ ?_)
    generalize G2 = g2
    generalize G3 = g3
    unfold cN
    ring_z
  apply VThetaLo.le_of_sub_nn K O
  have pq : YMChain.Pos K O (K.add K.one w) := ⟨q0, by rw [K.add_comm]; exact DiagRho.add_ne K O w K.one w0 h1 h10⟩
  apply B2Box.nn_cancel K O _ _ pq
  refine O.le_trans _ _ _ X0 (R2aAbs.leq K O _ _ ?_)
  have e : K.mul (K.add K.one w) (K.add (K.mul (K.mul (K.add nr (cN K 1)) z) G3) (K.neg (K.mul (K.add nr (cN K 2)) G2)))
      = K.add (K.mul (K.mul (K.add nr (cN K 1)) G3) (K.mul (K.add K.one w) z)) (K.neg (K.mul (K.mul (K.add K.one w) (K.add nr (cN K 2))) G2)) := by
    lib_ring
  rw [e, hz]
  lib_ring

#print axioms VLrEndM.mom_end

end VLrEndM
