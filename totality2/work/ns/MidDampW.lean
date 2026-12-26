/-
  ns/MidDampW.lean — T37 goal G795cnR3-S2g (the damped weighted midpoint step, uniform in the box): with weights
  0 <= w_k <= 1, w_k <= t_k = h (nu/2) |k|^2, the damped mode inequality of ns/MidDamp.mid_mode_w,
  c_k |m'_k| <= (c_k - 2 w_k) |a_k| + h |N_k|, multiplied by |k|^2 and summed over the box gives
      D_m' + h (nu/2) W_m' <= D_a + h (nu/2) W_a - 2 O + h sum_k |k|^2 |N(mid a b)_k|          (mid_sum_w2)
  with O = sum_k |k|^2 w_k |a_k|. With w_k = min(t_k, 1) the damping O is at least h (nu/2) W_a on the modes with
  t_k <= 1 and D_a on the others, with no bound on h |k|^2 (uniform in R): the weighted form of ns/MidDamp.mid_sum_w.
    mid_sum_w2
  Lean 4 core plus ns/MidDamp, ns/MidBallW. Proofs by hand.
-/
import ns.MidDamp
import ns.MidBallW

namespace MidDampW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The damped weighted midpoint step.** -/
theorem mid_sum_w2 (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (w : K3 → Q)
    (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k)))) :
    ratPos.nn (A (A (A (lsumK (fun q => M (k2 q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R)))) (M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))))
      (N (A (A (lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R))))
        (A (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)) (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (M (k2 k) (vabs (a k))) (M h (A (M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (k2 k) (M (k2 k) (vabs (a k))))))))
      (N (A (A (M (k2 k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (k2 k) (M (k2 k) (vabs (midNext R h nu a b k))))))
        (A (M (k2 k) (M (w k) (vabs (a k)))) (M (k2 k) (M (w k) (vabs (a k)))))))) := fun k hk =>
    ShiftSum.nn_eq _ _ (by
      unfold cM
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize w k = u
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (ratPos.nn_mul _ _ (GridCoer.k2_nn k) (MidDamp.mid_mode_w R h nu (w k) hh hnu a b k hk (hw1 k) (hwt k)))
  have hs := lsum_le_mem (fun k => A (M (k2 k) (vabs (a k))) (M h (A (M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (k2 k) (M (k2 k) (vabs (a k))))))))
    (fun k => A (A (M (k2 k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (k2 k) (M (k2 k) (vabs (midNext R h nu a b k))))))
        (A (M (k2 k) (M (w k) (vabs (a k)))) (M (k2 k) (M (w k) (vabs (a k)))))) (box R) hstep
  have eF : lsumK (fun k => A (M (k2 k) (vabs (a k))) (M h (A (M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (k2 k) (M (k2 k) (vabs (a k)))))))) (box R) = A (lsumK (fun q => M (k2 q) (vabs (a q))) (box R)) (M h (A (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) (M (M nu GalerkinCN.halfQ) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R))))) := by
    rw [WConv.lsum_add2, ShiftSum.lsum_mul, WConv.lsum_add2, ShiftSum.lsum_mul]
  have eG : lsumK (fun k => A (A (M (k2 k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (k2 k) (M (k2 k) (vabs (midNext R h nu a b k))))))
        (A (M (k2 k) (M (w k) (vabs (a k)))) (M (k2 k) (M (w k) (vabs (a k)))))) (box R)
      = A (A (lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R))))
        (A (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)) (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R))) := by
    rw [WConv.lsum_add2, WConv.lsum_add2, WConv.lsum_add2, ShiftSum.lsum_mul]
  rw [eF, eG] at hs
  revert hs
  generalize lsumK (fun q => M (k2 q) (vabs (a q))) (box R) = Da
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R) = Wa
  generalize lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S
  generalize lsumK (fun q => M (k2 q) (vabs (midNext R h nu a b q))) (box R) = Dm
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R) = Wm
  generalize lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R) = O
  generalize (M nu GalerkinCN.halfQ) = v
  intro hs
  exact ShiftSum.nn_eq _ _ (by lib_ring) hs

end MidDampW

#print axioms MidDampW.mid_sum_w2
