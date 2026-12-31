/-
  ns/MidOneY.lean — T37 goal G795cnR3-S3d-10 (one Crank-Nicolson step of small data does not grow the s-weighted
  size ZY = Y + h (nu/2) T, up to 2^{-J}, uniformly in the box): the s-weighted form of ns/MidOneW, with
  s(k) = |k1| + |k2| + |k3|. With S_j = h sum_k s(k) |N(mid a b_j)_k| along the midpoint Picard iterates b_j and
  O = sum s w |a|,
      4 S_{j+1} <= 2 O + S_j                                         (chain_step_y; ns/MidHighY.high_sum_y and
                                                                       ns/MidStepY.s_bound when 2 * 288 K <= nu/2)
  so with the damped step ns/MidDampY.mid_sum_y2
      2^J ZY(b_{J+1}) <= 2^J ZY(a) + S_0                              (mid_one_y)
  for data with 48 * 4 Z_a <= nu/2 (the ball of ns/MidIter: X <= 2 Z_a at every midpoint) and 2 * 288 * 2 Z_a <= nu/2.
    ZY            the s-weighted size Y + h (nu/2) T
    chain_step_y  one step of the s-weighted chain
    mid_one_y     the statement
  Lean 4 core plus ns/MidOneW, ns/MidStepY. Proofs by hand.
-/
import ns.MidOneW
import ns.MidStepY

namespace MidOneY
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The s-weighted size Y + h (nu/2) T. -/
def ZY (R : Nat) (h nu : Q) (u : K3 → V) : Q :=
  A (lsumK (fun q => M (SW1.sw q) (vabs (u q))) (box R)) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepY.wT R u))

/-- **One step of the s-weighted chain: 4 h S_s(u) <= 2 O + h S_s(mid a b), u = mid a (midNext a b).** -/
theorem chain_step_y (R : Nat) (h nu K : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a b : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hK : ratPos.nn K) (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a (midNext R h nu a b))))))
    (hs : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) K)))) :
    ratPos.nn (A (A (A (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R))
          (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)))
        (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))))
      (N (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a (midNext R h nu a b)) k))) (box R)))))) := by
  have f2 := MidHighY.high_sum_y R h nu hh hnu a b w hw0 hw1 hwc
  have f3 := MidStepY.s_bound R K hK a (midNext R h nu a b) ha (fun q hq => mid_supp R h nu a b q hq) hX
  have hO : ratPos.nn (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (ratPos.nn_mul _ _ (hw0 q) (vabs_nn _)))
  have hSb : ratPos.nn (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn _))
  exact MidOneW.chain_alg _ _ _ (MidKeepY.wT R (GalerkinCN.mid a (midNext R h nu a b))) K (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) h (M nu GalerkinCN.halfQ) GalerkinCN.halfQ
    MidChain.half_two hh (ratPos.nn_mul _ _ hnu hf_nn) hz hK MidStepY.kc_nn hO hSb f2 f3 hs

/-- **One s-weighted step of small data: 2^J ZY(b_{J+1}) <= 2^J ZY(a) + h S_s(mid a a).** -/
theorem mid_one_y (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a)))))))
    (hsmallW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))))) (A (Zm R h nu a) (Zm R h nu a)))))) (J : Nat) :
    ratPos.nn (A (A (M (HalveSeq.tw J) (ZY R h nu a))
        (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))
      (N (M (HalveSeq.tw J) (ZY R h nu (midIt R h nu a (J + 1)))))) := by
  have hO : ratPos.nn (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (ratPos.nn_mul _ _ (hw0 q) (vabs_nn _)))
  have hs0 : ratPos.nn (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k))) (box R))) :=
    ratPos.nn_mul _ _ hh (lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (SW1.sw_nn q) (vabs_nn _)))
  have hZ2 : ratPos.nn (A (Zm R h nu a) (Zm R h nu a)) :=
    ratPos.nn_add _ _ (Zm_nn R h nu hh hnu a) (Zm_nn R h nu hh hnu a)
  have rb := MidChain.rec_bd
    (fun j => M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a j)) k))) (box R)))
    (lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R)) hO hs0
    (fun j => chain_step_y R h nu (A (Zm R h nu a) (Zm R h nu a)) hh hnu hz a (midIt R h nu a j) ha w hw0 hw1 hwc hZ2
      (mid_in R h nu hh hnu a (midIt R h nu a (j + 1)) (ball R h nu hh hnu hz a ha hsmall (j + 1))).1 hsmallW) J
  have dp := ratPos.nn_mul _ _ (HalveSeq.tw_nn J) (MidDampY.mid_sum_y2 R h nu hh hnu a (midIt R h nu a J) w hw1 hwt)
  show ratPos.nn (A (A (M (HalveSeq.tw J) (ZY R h nu a))
        (M h (lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k))) (box R))))
      (N (M (HalveSeq.tw J) (ZY R h nu (midNext R h nu a (midIt R h nu a J))))))
  exact nn_eq _ _ (by
      unfold ZY MidKeepY.wT
      generalize lsumK (fun q => M (SW1.sw q) (M (w q) (vabs (a q)))) (box R) = O
      generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k))) (box R) = S0
      generalize lsumK (fun k => M (SW1.sw k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a J)) k))) (box R) = SJ
      generalize lsumK (fun q => M (SW1.sw q) (vabs (midNext R h nu a (midIt R h nu a J) q))) (box R) = D'
      generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (midNext R h nu a (midIt R h nu a J) q)))) (box R) = W'
      generalize lsumK (fun q => M (SW1.sw q) (vabs (a q))) (box R) = D
      generalize lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (a q)))) (box R) = W
      generalize HalveSeq.tw J = t
      generalize M h (M nu GalerkinCN.halfQ) = c
      lib_ring)
    (ratPos.nn_add _ _ dp rb)

end MidOneY

#print axioms MidOneY.ZY
#print axioms MidOneY.chain_step_y
#print axioms MidOneY.mid_one_y
