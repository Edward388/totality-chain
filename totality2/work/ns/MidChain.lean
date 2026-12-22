/-
  ns/MidChain.lean — T37 goal G795cnB-S6e4c (the nonlinear sums along the midpoint iterates): with
  s_j = h S(mid a b_j) (S(u) = sum_box |N(u)_k|), the high-mode bound of ns/MidHigh and the Wiener estimate
  S(u) <= 48 X_u D_u (ns/WienerImp.nonlin_sum) give, when 2 * 48 X_u <= nu/2 at the next midpoint u,
      4 s_{j+1} <= 2 W + s_j                       (chain_step),
  and such a recursion gives 2^j s_j <= 2^j 2 W + s_0 (rec_bd), so s_J <= 2 W + 2^{-J} s_0: the nonlinear sum of
  a deep iterate is absorbed by the damping 2 W of ns/MidDamp up to 2^{-J} s_0.
    rec_bd        the recursion
    half_two      1/2 + 1/2 = 1
    chain_step    one step of the chain
  Lean 4 core plus ns/MidHigh, ns/MidContr, ns/PicardSize, ns/HalveSeq. Proofs by hand.
-/
import ns.MidHigh
import ns.MidContr
import ns.PicardSize
import ns.HalveSeq

namespace MidChain
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **4 s_{j+1} <= 2 W + s_j for all j gives 2^j s_j <= 2^j (2 W) + s_0.** -/
theorem rec_bd (s : Nat → Q) (W : Q) (hW : ratPos.nn W) (hs0 : ratPos.nn (s 0))
    (hrec : ∀ j, ratPos.nn (A (A (A W W) (s j)) (N (M (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (s (j + 1)))))) :
    ∀ j, ratPos.nn (A (A (M (HalveSeq.tw j) (A W W)) (s 0)) (N (M (HalveSeq.tw j) (s j))))
  | 0 => by
    show ratPos.nn (A (A (M ratR.one (A W W)) (s 0)) (N (M ratR.one (s 0))))
    exact nn_eq _ (A W W) (by
      generalize s 0 = x
      lib_ring) (ratPos.nn_add _ _ hW hW)
  | j + 1 => by
    show ratPos.nn (A (A (M (A (HalveSeq.tw j) (HalveSeq.tw j)) (A W W)) (s 0))
      (N (M (A (HalveSeq.tw j) (HalveSeq.tw j)) (s (j + 1)))))
    have ih := rec_bd s W hW hs0 hrec j
    have h1 := ratPos.nn_mul _ _ (HalveSeq.tw_nn j) (hrec j)
    have h4 := ratPos.nn_mul _ _ (HalveSeq.tw_nn j) (ratPos.nn_add _ _ (ratPos.nn_add _ _ hW hW) (ratPos.nn_add _ _ hW hW))
    have tot := ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ h1 ih) h4) hs0
    have two : ratPos.nn (GalerkinQ.qI 2) := ratPos.nn_add _ _ ex_one_nn ex_one_nn
    refine PicardSize.nn_cancel (GalerkinQ.qI 2) _ two CNZero.two_ne (nn_eq _ _ ?_ tot)
    rw [CNZero.two_eq]
    generalize HalveSeq.tw j = t
    generalize s 0 = x0
    generalize s j = x
    generalize s (j + 1) = y
    lib_ring

/-- **1/2 + 1/2 = 1.** -/
theorem half_two : A GalerkinCN.halfQ GalerkinCN.halfQ = ratR.one := rfl

/-- **One step of the chain: 4 h S(u) <= 2 W + h S(mid a b) for u = mid a (midNext a b), when 2 * 48 X_u <= nu/2.** -/
theorem chain_step (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a b : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz) (w : K3 → Q)
    (hw0 : ∀ k, ratPos.nn (w k)) (hw1 : ∀ k, ratPos.nn (A ratR.one (N (w k))))
    (hwc : ∀ k, ratPos.nn (A (M (w k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))))
    (hX : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M (A c48 c48) (wX R (GalerkinCN.mid a (midNext R h nu a b))))))) :
    ratPos.nn (A (A (A (lsumK (fun k => M (w k) (vabs (a k))) (box R)) (lsumK (fun k => M (w k) (vabs (a k))) (box R)))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R))))
      (N (M (A (A ratR.one ratR.one) (A ratR.one ratR.one))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midNext R h nu a b)) k)) (box R)))))) := by
  have hsu := MidContr.mid_supp0 R a (midNext R h nu a b) ha (fun q hq => mid_supp R h nu a b q hq)
  have f1 := nonlin_sum R (GalerkinCN.mid a (midNext R h nu a b)) hsu
  have f2 := MidHigh.high_sum R h nu hh hnu a b w hw0 hw1 hwc
  unfold wX at hX
  unfold wD at f2
  have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
  have hXn : ratPos.nn (lsumK (fun q => vabs (GalerkinCN.mid a (midNext R h nu a b) q)) (box R)) :=
    lsum_nn_mem _ (box R) (fun _ _ => vabs_nn _)
  have hWn : ratPos.nn (lsumK (fun k => M (w k) (vabs (a k))) (box R)) :=
    lsum_nn_mem _ (box R) (fun k _ => ratPos.nn_mul _ _ (hw0 k) (vabs_nn _))
  have hSb : ratPos.nn (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R)) :=
    lsum_nn_mem _ (box R) (fun _ _ => vabs_nn _)
  have four : ratPos.nn (A (A ratR.one ratR.one) (A ratR.one ratR.one)) :=
    ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  have c48n : ratPos.nn c48 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
      ex_one_nn) ex_one_nn) ex_one_nn) ex_one_nn)
    (ratPos.nn_add _ _ ex_one_nn (ratPos.nn_add _ _ (ratPos.nn_add _ _ ex_one_nn ex_one_nn) ex_one_nn)))
    (ratPos.nn_add _ _ ex_one_nn ex_one_nn)
  have g1 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ four (ratPos.nn_mul _ _ hh hv)) f1
  have g2 := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ four (ratPos.nn_mul _ _ c48n hXn)) f2
  have g3 := ratPos.nn_mul _ _ hX (ratPos.nn_add _ _ (ratPos.nn_add _ _ hWn hWn)
    (ratPos.nn_add _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hf_nn) hSb) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hf_nn) hSb)))
  have key : ratPos.nn (A (A (M (M nu GalerkinCN.halfQ) (A (lsumK (fun k => M (w k) (vabs (a k))) (box R))
        (lsumK (fun k => M (w k) (vabs (a k))) (box R))))
      (M (M (M nu GalerkinCN.halfQ) h) (M (A GalerkinCN.halfQ GalerkinCN.halfQ)
        (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R)))))
      (N (M (M nu GalerkinCN.halfQ) (M (A (A ratR.one ratR.one) (A ratR.one ratR.one))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midNext R h nu a b)) k)) (box R))))))) :=
    nn_eq _ _ (by
      generalize lsumK (fun k => M (w k) (vabs (a k))) (box R) = W
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R) = Sb
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midNext R h nu a b)) k)) (box R) = S
      generalize lsumK (fun q => vabs (GalerkinCN.mid a (midNext R h nu a b) q)) (box R) = X
      generalize lsumK (fun q => M (k2 q) (vabs (GalerkinCN.mid a (midNext R h nu a b) q))) (box R) = D
      generalize c48 = c
      generalize GalerkinCN.halfQ = f
      lib_ring)
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ g1 g2) g3)
  rw [half_two] at key
  exact PicardSize.nn_cancel (M nu GalerkinCN.halfQ) _ hv hz (nn_eq _ _ (by
      generalize lsumK (fun k => M (w k) (vabs (a k))) (box R) = W
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a b) k)) (box R) = Sb
      generalize lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a (midNext R h nu a b)) k)) (box R) = S
      generalize M nu GalerkinCN.halfQ = v
      lib_ring) key)

end MidChain

#print axioms MidChain.rec_bd
#print axioms MidChain.half_two
#print axioms MidChain.chain_step
