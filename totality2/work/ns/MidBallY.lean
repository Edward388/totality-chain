/-
  ns/MidBallY.lean — T37 goal G795cnR3-S3d-4 (one midpoint Picard step in the s-weighted Wiener norm): multiplying
  the mode inequality c_k |m'_k| <= c_k |a_k| + h |N_k| of ns/MidBall.mid_mode (c_k = 1 + h (nu/2) |k|^2) by the
  weight s(k) = |k1| + |k2| + |k3| (ns/SW1) and summing over the box gives
      Y_m' + h (nu/2) T_m' <= Y_a + h (nu/2) T_a + h sum_k s(k) |N(mid a b)_k|                       (mid_sum_y)
  with Y = sum s |u|, T = sum s |q|^2 |u|. With ns/NonlinY the last sum is at most 48 (Y^2 + X Z), Z = sum s^2 |u|,
  and T >= Z/3 on the lattice: the step of the Y chain.
    mid_sum_y
  Lean 4 core plus ns/MidBall, ns/WConv, ns/SW1. Proofs by hand.
-/
import ns.MidBall
import ns.WConv
import ns.SW1

namespace MidBallY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The s-weighted midpoint step: Y_m' + h (nu/2) T_m' <= Y_a + h (nu/2) T_a + h sum s |N_k|.** -/
theorem mid_sum_y (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) :
    ratPos.nn (A (A (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R)))) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))))
      (N (A (lsumK (fun q => M (SW1.sw q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R)))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (M (SW1.sw k) (vabs (a k))) (M h (A (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (SW1.sw k) (M (k2 k) (vabs (a k)))))))) (N (A (M (SW1.sw k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (SW1.sw k) (M (k2 k) (vabs (midNext R h nu a b k)))))))) := fun k hk =>
    ShiftSum.nn_eq _ _ (by
      unfold cM
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize SW1.sw k = w0
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (ratPos.nn_mul _ _ (SW1.sw_nn k) (MidBall.mid_mode R h nu hh hnu a b k hk))
  have hs := lsum_le_mem (fun k => A (M (SW1.sw k) (vabs (a k))) (M h (A (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (SW1.sw k) (M (k2 k) (vabs (a k)))))))) (fun k => A (M (SW1.sw k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (SW1.sw k) (M (k2 k) (vabs (midNext R h nu a b k)))))) (box R) hstep
  have eF : lsumK (fun k => A (M (SW1.sw k) (vabs (a k))) (M h (A (M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (M (M nu GalerkinCN.halfQ) (M (SW1.sw k) (M (k2 k) (vabs (a k)))))))) (box R) = A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M h (A (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) (M (M nu GalerkinCN.halfQ) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R))))) := by
    rw [WConv.lsum_add2, ShiftSum.lsum_mul, WConv.lsum_add2, ShiftSum.lsum_mul]
  have eG : lsumK (fun k => A (M (SW1.sw k) (vabs (midNext R h nu a b k))) (M (M h (M nu GalerkinCN.halfQ)) (M (SW1.sw k) (M (k2 k) (vabs (midNext R h nu a b k)))))) (box R) = A (lsumK (fun q => M (SW1.sw q) (vabs (midNext R h nu a b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R))) := by
    rw [WConv.lsum_add2, ShiftSum.lsum_mul]
  rw [eF, eG] at hs
  revert hs
  generalize lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R) = Ya
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R) = Ta
  generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S
  generalize lsumK (fun q => M (SW1.sw q) (vabs (midNext R h nu a b q))) (box R) = Ym
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (midNext R h nu a b q)))) (box R) = Tm
  generalize (M nu GalerkinCN.halfQ) = w
  intro hs
  exact ShiftSum.nn_eq _ _ (by lib_ring) hs

end MidBallY

#print axioms MidBallY.mid_sum_y
