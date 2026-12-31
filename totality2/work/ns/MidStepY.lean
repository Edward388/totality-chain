/-
  ns/MidStepY.lean — T37 goal G795cnR3-S3d-9 (one exact Crank-Nicolson step keeps the s-weighted size): for an exact
  midpoint step b = midNext a b (supported in the box) with weights 0 <= w_k <= 1, w_k <= t_k <= w_k c_k, if the
  midpoint m = (a + b)/2 has X_m <= K and 288 K <= nu/2 (288 = 24 * 12), then
      Y_b + h (nu/2) T_b <= Y_a + h (nu/2) T_a                                (step_y)
  uniformly in the box size R and with no condition on h. Proof: ns/MidDampY.mid_sum_y2 and ns/MidHighY.high_sum_y
  at the fixed point, the nonlinear bound S <= 2C (Y_m^2 + X_m Z_m) of ns/NonlinY with Y_m^2 <= X_m Z_m and
  Z_m <= 3 T_m (ns/SWZT), so S <= 12 C K T_m, and ns/MidAbsorbW.absorb.
    kc_nn     288 >= 0
    s_bound   S <= 288 K T_m
    step_y    the statement
  Lean 4 core plus ns/MidDampY, ns/MidHighY, ns/MidAbsorbW, ns/MidKeepY. Proofs by hand.
-/
import ns.MidDampY
import ns.MidHighY
import ns.MidAbsorbW
import ns.MidKeepY

namespace MidStepY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem e12_nn : ratPos.nn (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) :=
  ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn))
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn))
      (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)))

theorem kc_nn : ratPos.nn (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) := ratPos.nn_mul _ _ WienerImp.c24_nn e12_nn

/-- **The s-weighted nonlinear sum at the midpoint: S <= 288 K T_m.** -/
theorem s_bound (R : Nat) (K : Q) (hK0 : ratPos.nn K) (a b : K3 → V)
    (ha : ∀ q, inBox R q = false → a q = vz) (hb0 : ∀ q, inBox R q = false → b q = vz)
    (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a b))))) :
    ratPos.nn (A (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M K (MidKeepY.wT R (GalerkinCN.mid a b)))) (N (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)))) := by
  have nl := NonlinY.nonlin_y R (GalerkinCN.mid a b) (MidContr.mid_supp0 R a b ha hb0)
  have yz := SWZT.yxz R (GalerkinCN.mid a b)
  have zt := SWZT.z_le_t R (GalerkinCN.mid a b)
  have hZ := MidKeepY.wZ_nn R (GalerkinCN.mid a b)
  have h1 : ratPos.nn ratR.one := ex_one_nn
  have h2 : ratPos.nn (A ratR.one ratR.one) := ratPos.nn_add _ _ h1 h1
  have h4 : ratPos.nn (A (A ratR.one ratR.one) (A ratR.one ratR.one)) := ratPos.nn_add _ _ h2 h2
  have p2 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ WienerImp.c24_nn h2) yz
  have p3 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ WienerImp.c24_nn h4) (ratPos.nn_mul _ _ hX hZ)
  have p4 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ WienerImp.c24_nn h4) (ratPos.nn_mul _ _ hK0 zt)
  unfold wX at p3 hX
  unfold MidKeepY.wT at zt p4 ⊢
  generalize (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) = C at nl p2 p3 p4 ⊢
  generalize lsumK (fun q => vabs ((GalerkinCN.mid a b) q)) (box R) = Xm at nl yz p2 p3
  generalize lsumK (fun q => M (SW1.sw q) (vabs ((GalerkinCN.mid a b) q))) (box R) = Ym at nl yz p2
  generalize lsumK (fun q => M (SW1.sw q) (M (SW1.sw q) (vabs ((GalerkinCN.mid a b) q)))) (box R) = Zm at nl yz zt p2 p3 p4
  generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs ((GalerkinCN.mid a b) q)))) (box R) = Tm at zt p4 ⊢
  generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R) = S at nl ⊢
  exact nn_eq _ _ (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ nl p2) p3) p4)

/-- **One exact Crank-Nicolson step keeps Y + h (nu/2) T when 288 K <= nu/2.** -/
theorem step_y (R : Nat) (h nu K : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : nu ≠ zeroQ) (hK : ratPos.nn K)
    (a b : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (hb0 : ∀ q, inBox R q = false → b q = vz)
    (hfix : midNext R h nu a b = b) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a b)))))
    (hsm : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K)))) :
    ratPos.nn (A (A (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R a)))
      (N (A (lsumK (fun q => M (SW1.sw q) (vabs (b q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R b))))) := by
  have d := MidDampY.mid_sum_y2 R h nu hh hnu a b w hw1 hwt
  have hi := MidHighY.high_sum_y R h nu hh hnu a b w hw0 hw1 hwc
  rw [hfix] at d hi
  have sb := s_bound R K hK a b ha hb0 hX
  have hO : ratPos.nn (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (ratPos.nn_mul _ _ (hw0 q) (vabs_nn _)))
  have hS : ratPos.nn (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn _))
  exact MidAbsorbW.absorb (lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R)) (MidKeepY.wT R a) (lsumK (fun q => M (SW1.sw q) (vabs (b q))) (box R)) (MidKeepY.wT R b)
    (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R))
    (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))
    (MidKeepY.wT R (GalerkinCN.mid a b)) K (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) h nu GalerkinCN.halfQ hf_nn CNZero.two_half hh hnu hz hK kc_nn hO hS d hi sb hsm

end MidStepY

#print axioms MidStepY.e12_nn
#print axioms MidStepY.kc_nn
#print axioms MidStepY.s_bound
#print axioms MidStepY.step_y
