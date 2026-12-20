/-
  ns/MidBall.lean — T37 goal G795cnB-S6e2c (one midpoint Picard step in the Wiener norm): with
  c_k = 1 + h (nu/2) |k|^2 and d_k = 1 - h (nu/2) |k|^2 (ns/MidNext) one has |d_k| <= c_k, so the relation
      c_k m'_k = d_k a_k + h N(mid a b)_k
  of m' = midNext a b gives, mode by mode, c_k |m'_k| <= c_k |a_k| + h |N_k|, and summed over the box
      X_m' + h (nu/2) D_m' <= X_a + h (nu/2) D_a + h S_N        (S_N = sum_box |N(mid a b)_k|).
    abs_dsc     |d x| <= c |x| when |d| <= c
    vabs_dsc    the same for the six components
    dM_bd       |d_k| <= c_k
    mid_mode    one mode
    mid_sum     the summed inequality
  Lean 4 core plus ns/MidNext, ns/LsumPerm, ns/CNStepRes. Proofs by hand.
-/
import ns.MidNext
import ns.LsumPerm
import ns.CNStepRes

namespace MidBall
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **|d x| <= c |x| when |d| <= c.** -/
theorem abs_dsc (d c x : Q) (hb : Bd d c) : ratPos.nn (A (M c (absQ x)) (N (absQ (M d x)))) :=
  abs_le_of_bd (M d x) _ (by
    cases LoClamp.abs_cases x with
    | inl e =>
      rw [e.1]
      exact ⟨nn_eq _ (M (A c (N d)) x) (by lib_ring) (ratPos.nn_mul _ _ hb.1 e.2),
        nn_eq _ (M (A c d) x) (by lib_ring) (ratPos.nn_mul _ _ hb.2 e.2)⟩
    | inr e =>
      rw [e.1]
      exact ⟨nn_eq _ (M (A c d) (N x)) (by lib_ring) (ratPos.nn_mul _ _ hb.2 e.2),
        nn_eq _ (M (A c (N d)) (N x)) (by lib_ring) (ratPos.nn_mul _ _ hb.1 e.2)⟩)

/-- **|d v| <= c |v| when |d| <= c.** -/
theorem vabs_dsc (d c : Q) (v : V) (hb : Bd d c) : ratPos.nn (A (M c (vabs v)) (N (vabs (vsc d v)))) :=
  nn_eq _ (A (A (A (A (A (A (M c (absQ v.x.re)) (M c (absQ v.x.im))) (M c (absQ v.y.re))) (M c (absQ v.y.im)))
      (M c (absQ v.z.re))) (M c (absQ v.z.im))) (N (vabs (vsc d v)))) (by
      unfold vabs
      generalize absQ v.x.re = a1
      generalize absQ v.x.im = a2
      generalize absQ v.y.re = a3
      generalize absQ v.y.im = a4
      generalize absQ v.z.re = a5
      generalize absQ v.z.im = a6
      generalize absQ (vsc d v).x.re = c1
      generalize absQ (vsc d v).x.im = c2
      generalize absQ (vsc d v).y.re = c3
      generalize absQ (vsc d v).y.im = c4
      generalize absQ (vsc d v).z.re = c5
      generalize absQ (vsc d v).z.im = c6
      lib_ring)
    (add6 _ _ _ _ _ _ _ _ _ _ _ _ (abs_dsc d c _ hb) (abs_dsc d c _ hb) (abs_dsc d c _ hb) (abs_dsc d c _ hb)
      (abs_dsc d c _ hb) (abs_dsc d c _ hb))

/-- **h nu (|k|^2 / 2) >= 0.** -/
theorem t_nn (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (k : K3) :
    ratPos.nn (M (M h nu) (M GalerkinCN.halfQ (k2 k))) :=
  ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hnu) (ratPos.nn_mul _ _ hf_nn (GridCoer.k2_nn k))

/-- **|d_k| <= c_k.** -/
theorem dM_bd (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (k : K3) : Bd (dM h nu k) (cM h nu k) :=
  ⟨nn_eq _ (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (M (M h nu) (M GalerkinCN.halfQ (k2 k)))) (by
      unfold cM dM
      generalize M (M h nu) (M GalerkinCN.halfQ (k2 k)) = t
      lib_ring)
    (ratPos.nn_add _ _ (t_nn h nu hh hnu k) (t_nn h nu hh hnu k)),
   nn_eq _ (A ratR.one ratR.one) (by
      unfold cM dM
      generalize M (M h nu) (M GalerkinCN.halfQ (k2 k)) = t
      lib_ring)
    (ratPos.nn_add _ _ ex_one_nn ex_one_nn)⟩

/-- **One mode: c_k |m'_k| <= c_k |a_k| + h |N_k|.** -/
theorem mid_mode (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) (k : K3)
    (hk : k ∈ box R) :
    ratPos.nn (A (A (M (cM h nu k) (vabs (a k))) (M h (vabs (nonlin R (GalerkinCN.mid a b) k))))
      (N (M (cM h nu k) (vabs (midNext R h nu a b k))))) := by
  have r := rel_step (cM h nu k) h (ratPos.nn_add _ _ ex_one_nn (t_nn h nu hh hnu k)) hh (midNext R h nu a b k)
    (vsc (dM h nu k) (a k)) (nonlin R (GalerkinCN.mid a b) k) (mid_rel R h nu hh hnu a b k hk)
  have v := vabs_dsc (dM h nu k) (cM h nu k) (a k) (dM_bd h nu hh hnu k)
  exact nn_eq _ (A (A (A (vabs (vsc (dM h nu k) (a k))) (M h (vabs (nonlin R (GalerkinCN.mid a b) k))))
      (N (M (cM h nu k) (vabs (midNext R h nu a b k)))))
      (A (M (cM h nu k) (vabs (a k))) (N (vabs (vsc (dM h nu k) (a k)))))) (by
      generalize vabs (vsc (dM h nu k) (a k)) = p
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize cM h nu k = c
      lib_ring)
    (ratPos.nn_add _ _ r v)

/-- **Summed over the box: X_m' + h (nu/2) D_m' <= X_a + h (nu/2) D_a + h S_N.** -/
theorem mid_sum (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (a b : K3 → V) :
    ratPos.nn (A (A (A (wX R a) (M (M h (M nu GalerkinCN.halfQ)) (wD R a)))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R))))
      (N (A (wX R (midNext R h nu a b)) (M (M h (M nu GalerkinCN.halfQ)) (wD R (midNext R h nu a b)))))) := by
  have hstep : ∀ k, k ∈ box R → ratPos.nn (A (A (vabs (a k)) (M h (A (vabs (nonlin R (GalerkinCN.mid a b) k))
        (M (M nu GalerkinCN.halfQ) (M (k2 k) (vabs (a k)))))))
      (N (M (A ratR.one (M (M h (M nu GalerkinCN.halfQ)) (k2 k))) (vabs (midNext R h nu a b k))))) := fun k hk =>
    nn_eq _ _ (by
      unfold cM
      generalize vabs (nonlin R (GalerkinCN.mid a b) k) = s
      generalize vabs (midNext R h nu a b k) = m
      generalize vabs (a k) = x
      generalize k2 k = q
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (mid_mode R h nu hh hnu a b k hk)
  have hs := lsum_nn_mem _ (box R) hstep
  rw [WienerStep.lsum_lin (fun q => vabs (a q)) (fun q => vabs (midNext R h nu a b q)) k2
    (fun k => A (vabs (nonlin R (GalerkinCN.mid a b) k)) (M (M nu GalerkinCN.halfQ) (M (k2 k) (vabs (a k)))))
    h (M h (M nu GalerkinCN.halfQ)) (box R)] at hs
  rw [LsumPerm.lsum_add (fun k => vabs (nonlin R (GalerkinCN.mid a b) k))
    (fun k => M (M nu GalerkinCN.halfQ) (M (k2 k) (vabs (a k)))) (box R)] at hs
  rw [CNStepRes.lsum_sc (M nu GalerkinCN.halfQ) (fun k => M (k2 k) (vabs (a k))) (box R)] at hs
  exact nn_eq _ _ (by
      unfold wX wD
      generalize lsumK (fun q => vabs (a q)) (box R) = X
      generalize lsumK (fun q => M (k2 q) (vabs (a q))) (box R) = D
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R) = S
      generalize lsumK (fun q => vabs (midNext R h nu a b q)) (box R) = X'
      generalize lsumK (fun k => M (k2 k) (vabs (midNext R h nu a b k))) (box R) = D'
      generalize M nu GalerkinCN.halfQ = v
      lib_ring) hs

end MidBall

#print axioms MidBall.abs_dsc
#print axioms MidBall.vabs_dsc
#print axioms MidBall.t_nn
#print axioms MidBall.dM_bd
#print axioms MidBall.mid_mode
#print axioms MidBall.mid_sum
