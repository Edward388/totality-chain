/-
  ns/MidHighY.lean — T37 goal G795cnR3-S3d-8 (the s-weighted high-mode bound of the next midpoint, uniform in the
  box): the mode inequality of ns/MidHigh.high_mode, h (nu/2) |k|^2 |m'_k| <= w_k |a_k| + (h/2) |N_k|, multiplied by
  s(k) = |k1| + |k2| + |k3| and summed over the box gives
      h (nu/2) T_m' <= O + (h/2) sum_k s(k) |N(mid a b)_k|          (high_sum_y)
  with T = sum s |k|^2 |u| and O = sum s w |a|, the same O that ns/MidDampY.mid_sum_y2 subtracts.
    high_sum_y
  Lean 4 core plus ns/MidHigh, ns/MidBallW, ns/SWZT. Proofs by hand.
-/
import ns.MidHigh
import ns.MidBallW
import ns.SWZT

namespace MidHighY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Weighted high modes of the next midpoint: h (nu/2) W_m' <= O + (h/2) sum |k|^2 |N_k|.** -/
theorem high_sum_y (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k)))))) :
    ratPos.nn (A (A (lsumK (fun k => M (SW1.sw k) (M (w k) (vabs (a k)))) (box R))
        (M (M h GalerkinCN.halfQ) (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))))
      (N (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun k => M (SW1.sw k) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k)))) (box R))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (M (SW1.sw k) (M (w k) (vabs (a k))))
      (M (M h GalerkinCN.halfQ) (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k)))))
      (M (N (M h (M nu GalerkinCN.halfQ))) (M (SW1.sw k) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k)))))) :=
    fun k hk => nn_eq _ _ (by
      generalize vabs (GalerkinCN.mid a (midNext R h nu a b) k) = m
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (a k) = x
      generalize w k = u
      generalize SW1.sw k = s0
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (ratPos.nn_mul _ _ (SW1.sw_nn k) (MidHigh.high_mode R h nu (w k) hh hnu a b k hk (hw0 k) (hw1 k) (hwc k)))
  have hs := lsum_nn_mem _ (box R) hstep
  rw [LsumPerm.lsum_add (fun k => A (M (SW1.sw k) (M (w k) (vabs (a k))))
      (M (M h GalerkinCN.halfQ) (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k)))))
    (fun k => M (N (M h (M nu GalerkinCN.halfQ))) (M (SW1.sw k) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k))))) (box R)] at hs
  rw [LsumPerm.lsum_add (fun k => M (SW1.sw k) (M (w k) (vabs (a k))))
    (fun k => M (M h GalerkinCN.halfQ) (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k)))) (box R)] at hs
  rw [CNStepRes.lsum_sc (M h GalerkinCN.halfQ) (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)] at hs
  rw [CNStepRes.lsum_sc (N (M h (M nu GalerkinCN.halfQ)))
    (fun k => M (SW1.sw k) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k)))) (box R)] at hs
  exact nn_eq _ _ (by
      generalize lsumK (fun k => M (SW1.sw k) (M (w k) (vabs (a k)))) (box R) = O
      generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S
      generalize lsumK (fun k => M (SW1.sw k) (M (k2 k) (vabs (GalerkinCN.mid a (midNext R h nu a b) k)))) (box R) = W
      lib_ring) hs

end MidHighY

#print axioms MidHighY.high_sum_y
