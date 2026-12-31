/-
  ns/MidOneW.lean — T37 goal G795cnR3-S2k (one Crank-Nicolson step of small data does not grow the |k|^2-weighted
  size ZW = D + h (nu/2) W, up to 2^{-J}, uniformly in the box): the weighted form of ns/MidChain and ns/MidOne.
  With s_j = h sum_k |k|^2 |N(mid a b_j)_k| along the midpoint Picard iterates b_j and O = sum |k|^2 w_k |a_k|,
      4 s_{j+1} <= 2 O + s_j                                       (chain_step_w; by ns/MidHighW.high_sum_w and
                                                                     ns/MidStepW.s_bound when 2 * 192 K <= nu/2)
  so 2^J s_J <= 2^J 2 O + s_0 (ns/MidChain.rec_bd), and with the damped weighted step ns/MidDampW.mid_sum_w2
      2^J ZW(b_{J+1}) <= 2^J ZW(a) + s_0                           (mid_one_w)
  for data with 48 * 4 Z_a <= nu/2 (the ball of ns/MidIter, giving X <= 2 Z_a at every midpoint) and
  2 * 192 * 2 Z_a <= nu/2.
    chain_alg     the algebra of one chain step
    chain_step_w  one step of the weighted chain
    mid_one_w     the statement
  Lean 4 core plus ns/MidStepW, ns/MidItW, ns/MidOne. Proofs by hand.
-/
import ns.MidStepW
import ns.MidItW
import ns.MidOne

namespace MidOneW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The algebra of one chain step: 4 h S_u <= 2 O + h S_b.** -/
theorem chain_alg (O Sb Su Wu K Kc h mu f : Q) (hf2 : A f f = ratR.one) (hh : ratPos.nn h) (hmu : ratPos.nn mu)
    (hz : mu ≠ zeroQ) (hK : ratPos.nn K) (hKc : ratPos.nn Kc) (hO : ratPos.nn O) (hSb : ratPos.nn Sb)
    (h2 : ratPos.nn (A (A O (M (M h f) Sb)) (N (M (M h mu) Wu))))
    (h3 : ratPos.nn (A (M Kc (M K Wu)) (N Su)))
    (hs : ratPos.nn (A mu (N (M (A Kc Kc) K)))) :
    ratPos.nn (A (A (A O O) (M h Sb)) (N (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h Su)))) := by
  have four : ratPos.nn (A (A ratR.one ratR.one) (A ratR.one ratR.one)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  have p1 : ratPos.nn (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h mu)) (A (M Kc (M K Wu)) (N Su))) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ four (ratPos.nn_mul _ _ hh hmu)) h3
  have p2 : ratPos.nn (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M Kc K)) (A (A O (M (M h f) Sb)) (N (M (M h mu) Wu)))) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ four (ratPos.nn_mul _ _ hKc hK)) h2
  have p3 : ratPos.nn (M (A mu (N (M (A Kc Kc) K))) (A (A O O) (M h Sb))) :=
    ratPos.nn_mul _ _ hs (ratPos.nn_add _ _ (ratPos.nn_add _ _ hO hO) (ratPos.nn_mul _ _ hh hSb))
  have hT : ratPos.nn (A (A (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h mu)) (A (M Kc (M K Wu)) (N Su))) (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M Kc K)) (A (A O (M (M h f) Sb)) (N (M (M h mu) Wu))))) (M (A mu (N (M (A Kc Kc) K))) (A (A O O) (M h Sb)))) := ratPos.nn_add _ _ (ratPos.nn_add _ _ p1 p2) p3
  have hY : ratPos.nn (M mu (A (A (A O O) (M h Sb)) (N (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h Su))))) := by
    have k : M mu (A (A (A O O) (M h Sb)) (N (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h Su))))
        = A (A (A (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h mu)) (A (M Kc (M K Wu)) (N Su))) (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M Kc K)) (A (A O (M (M h f) Sb)) (N (M (M h mu) Wu))))) (M (A mu (N (M (A Kc Kc) K))) (A (A O O) (M h Sb)))) (N (M (M (A Kc Kc) K) (M (M h Sb) (A (A f f) (N ratR.one))))) := by
      lib_ring
    rw [k, hf2]
    exact nn_eq _ (A (A (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h mu)) (A (M Kc (M K Wu)) (N Su))) (M (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M Kc K)) (A (A O (M (M h f) Sb)) (N (M (M h mu) Wu))))) (M (A mu (N (M (A Kc Kc) K))) (A (A O O) (M h Sb)))) (by lib_ring) hT
  exact PicardSize.nn_cancel mu _ hmu hz hY

/-- **One step of the weighted chain: 4 h S_w(u) <= 2 O + h S_w(mid a b), u = mid a (midNext a b).** -/
theorem chain_step_w (R : Nat) (h nu K : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a b : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hK : ratPos.nn K) (hX : ratPos.nn (A K (N (wX R (GalerkinCN.mid a (midNext R h nu a b))))))
    (hs : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) K)))) :
    ratPos.nn (A (A (A (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R))
          (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)))
        (M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R))))
      (N (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a (midNext R h nu a b)) k))) (box R)))))) := by
  have f2 := MidHighW.high_sum_w R h nu hh hnu a b w hw0 hw1 hwc
  have f3 := MidStepW.s_bound R K a (midNext R h nu a b) ha (fun q hq => mid_supp R h nu a b q hq) hX
  have hO : ratPos.nn (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (ratPos.nn_mul _ _ (hw0 q) (vabs_nn _)))
  have hSb : ratPos.nn (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a b) k))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _))
  exact chain_alg _ _ _ (MidKeepW.wW R (GalerkinCN.mid a (midNext R h nu a b))) K (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) h (M nu GalerkinCN.halfQ) GalerkinCN.halfQ
    MidChain.half_two hh (ratPos.nn_mul _ _ hnu hf_nn) hz hK MidStepW.kc_nn hO hSb f2 f3 hs

/-- **One weighted step of small data: 2^J ZW(b_{J+1}) <= 2^J ZW(a) + h S_w(mid a a).** -/
theorem mid_one_w (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a)))))))
    (hsmallW : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))) (M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one))) (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one))))) (A (Zm R h nu a) (Zm R h nu a)))))) (J : Nat) :
    ratPos.nn (A (A (M (HalveSeq.tw J) (MidItW.ZW R h nu a))
        (M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a a) k))) (box R))))
      (N (M (HalveSeq.tw J) (MidItW.ZW R h nu (midIt R h nu a (J + 1)))))) := by
  have hO : ratPos.nn (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)) :=
    lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (ratPos.nn_mul _ _ (hw0 q) (vabs_nn _)))
  have hs0 : ratPos.nn (M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k))) (box R))) :=
    ratPos.nn_mul _ _ hh (lsum_nn_mem _ (box R) (fun q _ => ratPos.nn_mul _ _ (GridCoer.k2_nn q) (vabs_nn _)))
  have hZ2 : ratPos.nn (A (Zm R h nu a) (Zm R h nu a)) :=
    ratPos.nn_add _ _ (Zm_nn R h nu hh hnu a) (Zm_nn R h nu hh hnu a)
  have rb := MidChain.rec_bd
    (fun j => M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a j)) k))) (box R)))
    (lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R)) hO hs0
    (fun j => chain_step_w R h nu (A (Zm R h nu a) (Zm R h nu a)) hh hnu hz a (midIt R h nu a j) ha w hw0 hw1 hwc hZ2
      (mid_in R h nu hh hnu a (midIt R h nu a (j + 1)) (ball R h nu hh hnu hz a ha hsmall (j + 1))).1 hsmallW) J
  have dp := ratPos.nn_mul _ _ (HalveSeq.tw_nn J) (MidDampW.mid_sum_w2 R h nu hh hnu a (midIt R h nu a J) w hw1 hwt)
  show ratPos.nn (A (A (M (HalveSeq.tw J) (MidItW.ZW R h nu a))
        (M h (lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k))) (box R))))
      (N (M (HalveSeq.tw J) (MidItW.ZW R h nu (midNext R h nu a (midIt R h nu a J))))))
  exact nn_eq _ _ (by
      unfold MidItW.ZW MidKeepW.wW wD
      generalize lsumK (fun q => M (k2 q) (M (w q) (vabs (a q)))) (box R) = O
      generalize lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k))) (box R) = S0
      generalize lsumK (fun k => M (k2 k) (vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a J)) k))) (box R) = SJ
      generalize lsumK (fun q => M (k2 q) (vabs (midNext R h nu a (midIt R h nu a J) q))) (box R) = D'
      generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (midNext R h nu a (midIt R h nu a J) q)))) (box R) = W'
      generalize lsumK (fun q => M (k2 q) (vabs (a q))) (box R) = D
      generalize lsumK (fun q => M (k2 q) (M (k2 q) (vabs (a q)))) (box R) = W
      generalize HalveSeq.tw J = t
      generalize M h (M nu GalerkinCN.halfQ) = c
      lib_ring)
    (ratPos.nn_add _ _ dp rb)

end MidOneW

#print axioms MidOneW.chain_alg
#print axioms MidOneW.chain_step_w
#print axioms MidOneW.mid_one_w
