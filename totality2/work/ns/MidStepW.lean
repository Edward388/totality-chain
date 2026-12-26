/-
  ns/MidStepW.lean — T37 goal G795cnR3-S2j (one exact Crank-Nicolson step keeps the weighted size): for an exact
  midpoint step b = midNext a b (supported in the box) with weights 0 <= w_k <= 1, w_k <= t_k <= w_k c_k, if the
  midpoint m = (a + b)/2 has X_m <= K and 192 K <= nu/2, then
      D_b + h (nu/2) W_b <= D_a + h (nu/2) W_a                                (step_w)
  uniformly in the box size R and with no condition on h. Proof: ns/MidDampW.mid_sum_w2 and ns/MidHighW.high_sum_w
  at the fixed point, the nonlinear bound S <= 24 * 2 (2 D_m^2 + 2 X_m W_m) of ns/NonlinW with D_m^2 <= X_m W_m
  (ns/WCSK3.dxw), so S <= 192 K W_m, and ns/MidAbsorbW.absorb.
    kc_nn     192 >= 0
    s_bound   S <= 192 K W_m
    step_w    the statement
  Lean 4 core plus ns/MidDampW, ns/MidHighW, ns/MidAbsorbW, ns/MidKeepW. Proofs by hand.
-/
import ns.MidDampW
import ns.MidHighW
import ns.MidAbsorbW
import ns.MidKeepW

namespace MidStepW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem e8_nn : ratPos.nn (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn))
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn))

theorem kc_nn : ratPos.nn (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) := ratPos.nn_mul _ _ WienerImp.c24_nn e8_nn

/-- **The weighted nonlinear sum at the midpoint: S <= 192 K W_m.** -/
theorem s_bound (R : Nat) (K : Q) (a b : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) (hb0 : ∀ q, inBox R q = false → b q = vz)
    (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a b))))) :
    ratPos.nn (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) (M K (MidKeepW.wW R (GalerkinCN.mid a b)))) (N (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)))) := by
  have nl := NonlinW.nonlin_w R (GalerkinCN.mid a b) (MidContr.mid_supp0 R a b ha hb0)
  have dx := WCSK3.dxw R (GalerkinCN.mid a b)
  have hW := MidKeepW.wW_nn R (GalerkinCN.mid a b)
  have p2 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ WienerImp.c24_nn (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn))) dx
  have p3 := ratPos.nn_mul _ _ kc_nn (ratPos.nn_mul _ _ hX hW)
  unfold wX at p3
  unfold MidKeepW.wW at p3 hW ⊢
  generalize (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) = C at nl p2 p3 ⊢
  generalize lsumK (fun q => vabs ((GalerkinCN.mid a b) q)) (box R) = Xm at nl dx p2 p3
  generalize lsumK (fun q => M (k2 q) (vabs ((GalerkinCN.mid a b) q))) (box R) = Dm at nl dx p2
  generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs ((GalerkinCN.mid a b) q)))) (box R) = Wm at nl dx p2 p3 hW ⊢
  generalize lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S at nl ⊢
  exact nn_eq _ _ (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ nl p2) p3)

/-- **One exact Crank-Nicolson step keeps D + h (nu/2) W when 192 K <= nu/2.** -/
theorem step_w (R : Nat) (h nu K : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ) (hK : ratPos.nn K)
    (a b : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (hb0 : ∀ q, inBox R q = false → b q = vz)
    (hfix : midNext R h nu a b = b) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a b)))))
    (hsm : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) K)))) :
    ratPos.nn (A (A (wD R a) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepW.wW R a)))
      (N (A (wD R b) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepW.wW R b))))) := by
  have d := MidDampW.mid_sum_w2 R h nu hh hnu a b w hw1 hwt
  have hi := MidHighW.high_sum_w R h nu hh hnu a b w hw0 hw1 hwc
  rw [hfix] at d hi
  have sb := s_bound R K a b ha hb0 hX
  have hO : ratPos.nn (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (ratPos.nn_mul _ _ (hw0 q) (vabs_nn _)))
  have hS : ratPos.nn (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _))
  exact MidAbsorbW.absorb (wD R a) (MidKeepW.wW R a) (wD R b) (MidKeepW.wW R b)
    (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R))
    (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))
    (MidKeepW.wW R (GalerkinCN.mid a b)) K (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) h nu GalerkinCN.halfQ hf_nn CNZero.two_half hh hnu hz hK kc_nn hO hS d hi sb hsm

end MidStepW

#print axioms MidStepW.e8_nn
#print axioms MidStepW.kc_nn
#print axioms MidStepW.s_bound
#print axioms MidStepW.step_w
