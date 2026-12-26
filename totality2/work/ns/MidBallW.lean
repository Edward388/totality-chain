/-
  ns/MidBallW.lean — T37 goal G795cnR3-S2d (one midpoint Picard step in the |k|^2-weighted Wiener norm): multiplying
  the mode inequality c_k |m'_k| <= c_k |a_k| + h |N_k| of ns/MidBall.mid_mode (c_k = 1 + h (nu/2) |k|^2) by |k|^2 and
  summing over the box gives
      D_m' + h (nu/2) W_m' <= D_a + h (nu/2) W_a + h sum_k |k|^2 |N(mid a b)_k|                       (mid_sum_w)
  with D = sum |q|^2 |u_q|, W = sum |q|^4 |u_q|. With ns/NonlinW and ns/WCSK3 the last sum is at most 192 X W at the
  midpoint, so D does not grow along the run once X is small: the weighted ball of MidRunD.
    mid_sum_w
  Lean 4 core plus ns/MidBall, ns/WConv. Proofs by hand.
-/
import ns.MidBall
import ns.WConv

namespace MidBallW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The weighted midpoint step: D_m' + h (nu/2) W_m' <= D_a + h (nu/2) W_a + h sum |k|^2 |N_k|.** -/
theorem mid_sum_w (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) :
    ratPos.nn (A (A (A (lsumK (fun q => M (k2 q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R)))) (M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))))
      (N (A (lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R)))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (M (k2 k) (vabs (a k))) (M h (A (M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (k2 k) (M (k2 k) (vabs (a k)))))))) (N (A (M (k2 k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (k2 k) (M (k2 k) (vabs (midNext R h nu a b k)))))))) := fun k hk =>
    ShiftSum.nn_eq _ _ (by
      unfold cM
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (ratPos.nn_mul _ _ (GridCoer.k2_nn k) (MidBall.mid_mode R h nu hh hnu a b k hk))
  have hs := lsum_le_mem (fun k => A (M (k2 k) (vabs (a k))) (M h (A (M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (k2 k) (M (k2 k) (vabs (a k)))))))) (fun k => A (M (k2 k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (k2 k) (M (k2 k) (vabs (midNext R h nu a b k)))))) (box R) hstep
  have eF : lsumK (fun k => A (M (k2 k) (vabs (a k))) (M h (A (M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (k2 k) (M (k2 k) (vabs (a k)))))))) (box R) = A (lsumK (fun q => M (k2 q) (vabs (a q))) (box R)) (M h (A (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) (M (M nu GalerkinCN.halfQ) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R))))) := by
    rw [WConv.lsum_add2, ShiftSum.lsum_mul, WConv.lsum_add2, ShiftSum.lsum_mul]
  have eG : lsumK (fun k => A (M (k2 k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (k2 k) (M (k2 k) (vabs (midNext R h nu a b k)))))) (box R) = A (lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R))) := by
    rw [WConv.lsum_add2, ShiftSum.lsum_mul]
  rw [eF, eG] at hs
  revert hs
  generalize lsumK (fun q => M (k2 q) (vabs (a q))) (box R) = Da
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R) = Wa
  generalize lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S
  generalize lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R) = Dm
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R) = Wm
  generalize (M nu GalerkinCN.halfQ) = w
  intro hs
  exact ShiftSum.nn_eq _ _ (by lib_ring) hs

end MidBallW

#print axioms MidBallW.mid_sum_w
