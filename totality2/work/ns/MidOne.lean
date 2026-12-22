/-
  ns/MidOne.lean — T37 goal G795cnB-S6e4d (one Crank-Nicolson step of small data does not grow the Wiener size
  Z = X + h (nu/2) D, up to 2^{-J}): for small data (48 * 4 Z_a <= nu/2, the ball condition of ns/MidIter) and weights
  0 <= w_k <= 1 with w_k <= t_k <= w_k c_k (t_k = h (nu/2) |k|^2, c_k = 1 + t_k; for instance w_k = min(t_k, 1)),
  the midpoint Picard iterate b_{J+1} satisfies
      2^J Z(b_{J+1}) <= 2^J Z_a + s_0          (s_0 = h S(a), S the Wiener sum of the nonlinear term),
  uniformly in the box size R: the damped step of ns/MidDamp, Z(b_{J+1}) <= Z_a - 2 W + s_J, and the chain of
  ns/MidChain, 2^J s_J <= 2^J 2 W + s_0, with the smallness at every midpoint from the ball of ns/MidIter.
    small_mid    2 * 48 X <= nu/2 at every midpoint mid a b_{j+1}
    mid_one      the statement
  Lean 4 core plus ns/MidDamp, ns/MidChain, ns/MidIter. Proofs by hand.
-/
import ns.MidDamp
import ns.MidChain
import ns.MidIter

namespace MidOne
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **Smallness at the midpoints: 2 * 48 X_{mid a b_{j+1}} <= nu/2.** -/
theorem small_mid (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) (j : Nat) :
    ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A c48 c48) (wX R (GalerkinCN.mid a (midIt R h nu a (j + 1))))))) := by
  have b := ball R h nu hh hnu hz a ha hsmall (j + 1)
  have mi := (mid_in R h nu hh hnu a (midIt R h nu a (j + 1)) b).1
  have c48n : ratPos.nn c48 := c48_nn'
  exact nn_eq _ _ (by
      generalize wX R (GalerkinCN.mid a (midIt R h nu a (j + 1))) = X
      generalize Zm R h nu a = Z
      generalize c48 = c
      generalize M nu GalerkinCN.halfQ = v
      lib_ring)
    (ratPos.nn_add _ _ hsmall (ratPos.nn_mul _ _ (ratPos.nn_add _ _ c48n c48n) mi))

/-- **One step: 2^J Z(b_{J+1}) <= 2^J Z_a + h S(mid a a).** -/
theorem mid_one (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwt : ∀ k, ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) (J : Nat) :
    ratPos.nn (A (A (M (HalveSeq.tw J) (Zm R h nu a))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R))))
      (N (M (HalveSeq.tw J) (Zm R h nu (midIt R h nu a (J + 1)))))) := by
  have hW : ratPos.nn (lsumK (fun k => M (w k) (vabs (a k))) (box R)) :=
    lsum_nn_mem _ (box R) (fun k _ => ratPos.nn_mul _ _ (hw0 k) (vabs_nn _))
  have hs0 : ratPos.nn (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k)) (box R))) :=
    ratPos.nn_mul _ _ hh (lsum_nn_mem _ (box R) (fun _ _ => vabs_nn _))
  have rb := MidChain.rec_bd (fun j => M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a j)) k)) (box R)))
    (lsumK (fun k => M (w k) (vabs (a k))) (box R)) hW hs0
    (fun j => MidChain.chain_step R h nu hh hnu hz a (midIt R h nu a j) ha w hw0 hw1 hwc
      (small_mid R h nu hh hnu hz a ha hsmall j)) J
  have dp := ratPos.nn_mul _ _ (HalveSeq.tw_nn J) (MidDamp.mid_sum_w R h nu hh hnu a (midIt R h nu a J) w hw1 hwt)
  show ratPos.nn (A (A (M (HalveSeq.tw J) (Zm R h nu a))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k)) (box R))))
      (N (M (HalveSeq.tw J) (Zm R h nu (midNext R h nu a (midIt R h nu a J))))))
  exact nn_eq _ _ (by
      unfold Zm
      generalize lsumK (fun k => M (w k) (vabs (a k))) (box R) = W
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a 0)) k)) (box R) = S0
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midIt R h nu a J)) k)) (box R) = SJ
      generalize wX R (midNext R h nu a (midIt R h nu a J)) = X'
      generalize wD R (midNext R h nu a (midIt R h nu a J)) = D'
      generalize wX R a = X
      generalize wD R a = D
      generalize HalveSeq.tw J = t
      generalize M h (M nu GalerkinCN.halfQ) = c
      lib_ring)
    (ratPos.nn_add _ _ dp rb)

end MidOne

#print axioms MidOne.small_mid
#print axioms MidOne.mid_one
