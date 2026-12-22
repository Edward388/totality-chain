/-
  ns/MidDamp.lean — T37 goal G795cnB-S6e4a (one midpoint Picard step with damping, uniform in the box): with
  t_k = h (nu/2) |k|^2, c_k = 1 + t_k, d_k = 1 - t_k (ns/MidNext) and any weights w_k with 0 <= w_k <= 1 and
  w_k <= t_k, one has |d_k| <= c_k - 2 w_k, so the relation c_k m'_k = d_k a_k + h N(mid a b)_k of m' = midNext a b
  gives, summed over the box,
      X_m' + h (nu/2) D_m' <= X_a + h (nu/2) D_a - 2 W + h S_N        (W = sum_box w_k |a_k|).
  With w_k = min(t_k, 1) the damping W is at least h (nu/2) D_a on the modes with t_k <= 1 and X_a on the others;
  no bound on h |k|^2 is needed, so the estimate does not depend on the box size R.
    dM_bd_w       |d_k| <= c_k - 2 w_k
    mid_mode_w    one mode
    mid_sum_w     the summed inequality
  Lean 4 core plus ns/MidBall. Proofs by hand.
-/
import ns.MidBall

namespace MidDamp
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|d_k| <= c_k - 2 w_k when 0 <= w_k <= 1 and w_k <= t_k.** -/
theorem dM_bd_w (h nu w : Q) (k : K3) (hw1 : ratPos.nn (A ratR.one (N w)))
    (hwt : ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N w))) :
    Bd (dM h nu k) (A (cM h nu k) (N (A w w))) :=
  ⟨nn_eq _ (A (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N w)) (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N w)))
      (by
        unfold cM dM
        generalize M (M h nu) (M GalerkinCN.halfQ (k2 k)) = t
        lib_ring)
      (ratPos.nn_add _ _ hwt hwt),
   nn_eq _ (A (A ratR.one (N w)) (A ratR.one (N w))) (by
      unfold cM dM
      generalize M (M h nu) (M GalerkinCN.halfQ (k2 k)) = t
      lib_ring)
    (ratPos.nn_add _ _ hw1 hw1)⟩

/-- **One mode: c_k |m'_k| <= (c_k - 2 w_k) |a_k| + h |N_k|.** -/
theorem mid_mode_w (R : Nat) (h nu w : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (k : K3)
    (hk : k ∈ box R) (hw1 : ratPos.nn (A ratR.one (N w)))
    (hwt : ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N w))) :
    ratPos.nn (A (A (M (A (cM h nu k) (N (A w w))) (vabs (a k))) (M h (vabs (nonlin R (GalerkinCN.mid a b) k))))
      (N (M (cM h nu k) (vabs (midNext R h nu a b k))))) := by
  have r := rel_step (cM h nu k) h (ratPos.nn_add _ _ ex_one_nn (t_nn h nu hh hnu k)) hh (midNext R h nu a b k)
    (vsc (dM h nu k) (a k)) (nonlin R (GalerkinCN.mid a b) k) (mid_rel R h nu hh hnu a b k hk)
  have v := vabs_dsc (dM h nu k) (A (cM h nu k) (N (A w w))) (a k) (dM_bd_w h nu w k hw1 hwt)
  exact nn_eq _ (A (A (A (vabs (vsc (dM h nu k) (a k))) (M h (vabs (nonlin R (GalerkinCN.mid a b) k))))
      (N (M (cM h nu k) (vabs (midNext R h nu a b k)))))
      (A (M (A (cM h nu k) (N (A w w))) (vabs (a k))) (N (vabs (vsc (dM h nu k) (a k)))))) (by
      generalize vabs (vsc (dM h nu k) (a k)) = p
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize cM h nu k = c
      lib_ring)
    (ratPos.nn_add _ _ r v)

/-- **Summed over the box: X_m' + h (nu/2) D_m' <= X_a + h (nu/2) D_a - 2 W + h S_N.** -/
theorem mid_sum_w (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (w : K3 → Q)
    (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k)))) :
    ratPos.nn (A (A (A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R))))
        (N (A (lsumK (fun k => M (w k) (vabs (a k))) (box R)) (lsumK (fun k => M (w k) (vabs (a k))) (box R)))))
      (N (A (wX R (midNext R h nu a b)) (M (M h (M nu GalerkinCN.halfQ)) (wD R (midNext R h nu a b)))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (A (vabs (a k)) (M h (A (vabs (nonlin R (GalerkinCN.mid a b) k))
        (M (M nu GalerkinCN.halfQ) (M (k2 k) (vabs (a k)))))))
      (N (M (A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k))) (vabs (midNext R h nu a b k)))))
      (M (N (A ratR.one ratR.one)) (M (w k) (vabs (a k))))) := fun k hk =>
    nn_eq _ _ (by
      unfold cM
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize w k = u
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (mid_mode_w R h nu (w k) hh hnu a b k hk (hw1 k) (hwt k))
  have hs := lsum_nn_mem _ (box R) hstep
  rw [LsumPerm.lsum_add (fun k => A (A (vabs (a k)) (M h (A (vabs (nonlin R (GalerkinCN.mid a b) k))
        (M (M nu GalerkinCN.halfQ) (M (k2 k) (vabs (a k)))))))
      (N (M (A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k))) (vabs (midNext R h nu a b k)))))
    (fun k => M (N (A ratR.one ratR.one)) (M (w k) (vabs (a k)))) (box R)] at hs
  rw [WienerStep.lsum_lin (fun q => vabs (a q)) (fun q => vabs (midNext R h nu a b q)) k2
    (fun k => A (vabs (nonlin R (GalerkinCN.mid a b) k)) (M (M nu GalerkinCN.halfQ) (M (k2 k) (vabs (a k)))))
    h (M h (M nu GalerkinCN.halfQ)) (box R)] at hs
  rw [LsumPerm.lsum_add (fun k => vabs (nonlin R (GalerkinCN.mid a b) k))
    (fun k => M (M nu GalerkinCN.halfQ) (M (k2 k) (vabs (a k)))) (box R)] at hs
  rw [CNStepRes.lsum_sc (M nu GalerkinCN.halfQ) (fun k => M (k2 k) (vabs (a k))) (box R)] at hs
  rw [CNStepRes.lsum_sc (N (A ratR.one ratR.one)) (fun k => M (w k) (vabs (a k))) (box R)] at hs
  exact nn_eq _ _ (by
      unfold wX wD
      generalize lsumK (fun q => vabs (a q)) (box R) = X
      generalize lsumK (fun q => M (k2 q) (vabs (a q))) (box R) = D
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R) = S
      generalize lsumK (fun q => vabs (midNext R h nu a b q)) (box R) = X'
      generalize lsumK (fun k => M (k2 k) (vabs (midNext R h nu a b k))) (box R) = D'
      generalize lsumK (fun k => M (w k) (vabs (a k))) (box R) = W
      generalize M nu GalerkinCN.halfQ = v
      lib_ring) hs

end MidDamp

#print axioms MidDamp.dM_bd_w
#print axioms MidDamp.mid_mode_w
#print axioms MidDamp.mid_sum_w
