/-
  ns/MidDampY.lean — T37 goal G795cnR3-S3d-7 (the damped s-weighted midpoint step, uniform in the box): the damped
  mode inequality of ns/MidDamp.mid_mode_w, c_k |m'_k| <= (c_k - 2 w_k) |a_k| + h |N_k| (0 <= w_k <= 1,
  w_k <= t_k = h (nu/2) |k|^2), multiplied by s(k) = |k1| + |k2| + |k3| and summed over the box gives
      Y_m' + h (nu/2) T_m' <= Y_a + h (nu/2) T_a - 2 O + h sum_k s(k) |N(mid a b)_k|          (mid_sum_y2)
  with O = sum_k s(k) w_k |a_k|: the s-weighted form of ns/MidDampW.mid_sum_w2.
    mid_sum_y2
  Lean 4 core plus ns/MidDamp, ns/MidBallW, ns/SWZT. Proofs by hand.
-/
import ns.MidDamp
import ns.MidBallW
import ns.SWZT

namespace MidDampY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The damped weighted midpoint step.** -/
theorem mid_sum_y2 (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (w : K3 → Q)
    (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k)))) :
    ratPos.nn (A (A (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R)))) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))))
      (N (A (A (lsumK (fun q => M (SW1.sw q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R))))
        (A (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)) (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (M (SW1.sw k) (vabs (a k))) (M h (A (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (SW1.sw k) (M (k2 k) (vabs (a k))))))))
      (N (A (A (M (SW1.sw k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (SW1.sw k) (M (k2 k) (vabs (midNext R h nu a b k))))))
        (A (M (SW1.sw k) (M (w k) (vabs (a k)))) (M (SW1.sw k) (M (w k) (vabs (a k)))))))) := fun k hk =>
    ShiftSum.nn_eq _ _ (by
      unfold cM
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize w k = u
      generalize SW1.sw k = s0
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (ratPos.nn_mul _ _ (SW1.sw_nn k) (MidDamp.mid_mode_w R h nu (w k) hh hnu a b k hk (hw1 k) (hwt k)))
  have hs := lsum_le_mem (fun k => A (M (SW1.sw k) (vabs (a k))) (M h (A (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (SW1.sw k) (M (k2 k) (vabs (a k))))))))
    (fun k => A (A (M (SW1.sw k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (SW1.sw k) (M (k2 k) (vabs (midNext R h nu a b k))))))
        (A (M (SW1.sw k) (M (w k) (vabs (a k)))) (M (SW1.sw k) (M (w k) (vabs (a k)))))) (box R) hstep
  have eF : lsumK (fun k => A (M (SW1.sw k) (vabs (a k))) (M h (A (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (SW1.sw k) (M (k2 k) (vabs (a k)))))))) (box R) = A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M h (A (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) (M (M nu GalerkinCN.halfQ) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R))))) := by
    rw [WConv.lsum_add2, ShiftSum.lsum_mul, WConv.lsum_add2, ShiftSum.lsum_mul]
  have eG : lsumK (fun k => A (A (M (SW1.sw k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (SW1.sw k) (M (k2 k) (vabs (midNext R h nu a b k))))))
        (A (M (SW1.sw k) (M (w k) (vabs (a k)))) (M (SW1.sw k) (M (w k) (vabs (a k)))))) (box R)
      = A (A (lsumK (fun q => M (SW1.sw q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R))))
        (A (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)) (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R))) := by
    rw [WConv.lsum_add2, WConv.lsum_add2, WConv.lsum_add2, ShiftSum.lsum_mul]
  rw [eF, eG] at hs
  revert hs
  generalize lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R) = Da
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R) = Wa
  generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S
  generalize lsumK (fun q => M (SW1.sw q) (vabs (midNext R h nu a b q))) (box R) = Dm
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R) = Wm
  generalize lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R) = O
  generalize (M nu GalerkinCN.halfQ) = v
  intro hs
  exact ShiftSum.nn_eq _ _ (by lib_ring) hs

end MidDampY

#print axioms MidDampY.mid_sum_y2
