/-
  ns/MidW.lean — T37 goal G795cnB-S6e4e (the weights w_k = min(t_k, 1)): with t_k = h (nu/2) |k|^2 the weight
  wt h nu k = (if t_k <= 1 then t_k else 1), decided by the Boolean test hodge/QBle.bleQ, satisfies the four bounds
  asked by ns/MidDamp, ns/MidHigh and ns/MidOne: 0 <= w_k, w_k <= 1, w_k <= t_k and t_k <= w_k (1 + t_k). So
  mid_one holds with these weights for small data:
      2^J Z(b_{J+1}) <= 2^J Z_a + h S(a),  uniformly in the box size R.
    tk, wt          the definitions
    wt_bounds       the four bounds
    mid_one_w       mid_one with w = wt
  Lean 4 core plus ns/MidOne, hodge/QBle, hodge/QLe. Proofs by hand.
-/
import ns.MidOne
import hodge.QBle
import hodge.QLe

namespace MidW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidBall MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- t_k = h nu |k|^2 / 2. -/
def tk (h nu : Q) (k : K3) : Q := M (M h nu) (M GalerkinCN.halfQ (k2 k))

/-- w_k = min(t_k, 1). -/
def wt (h nu : Q) (k : K3) : Q := cond (QBle.bleQ (tk h nu k) ratR.one) (tk h nu k) ratR.one

/-- **The four bounds: 0 <= w, w <= 1, w <= t, t <= w (1 + t).** -/
theorem wt_bounds (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (k : K3) :
    ratPos.nn (wt h nu k) ∧ ratPos.nn (A ratR.one (N (wt h nu k))) ∧
    ratPos.nn (A (M (M h nu) (M GalerkinCN.halfQ (k2 k))) (N (wt h nu k))) ∧
    ratPos.nn (A (M (wt h nu k) (cM h nu k)) (N (M (M h nu) (M GalerkinCN.halfQ (k2 k))))) := by
  have ht : ratPos.nn (tk h nu k) := t_nn h nu hh hnu k
  unfold wt cM
  show ratPos.nn (cond (QBle.bleQ (tk h nu k) ratR.one) (tk h nu k) ratR.one) ∧
    ratPos.nn (A ratR.one (N (cond (QBle.bleQ (tk h nu k) ratR.one) (tk h nu k) ratR.one))) ∧
    ratPos.nn (A (tk h nu k) (N (cond (QBle.bleQ (tk h nu k) ratR.one) (tk h nu k) ratR.one))) ∧
    ratPos.nn (A (M (cond (QBle.bleQ (tk h nu k) ratR.one) (tk h nu k) ratR.one) (A ratR.one (tk h nu k)))
      (N (tk h nu k)))
  generalize hb : QBle.bleQ (tk h nu k) ratR.one = b
  revert ht hb
  generalize tk h nu k = t
  intro ht hb
  cases b with
  | true =>
    have le1 : ratPos.nn (A ratR.one (N t)) := nn_eq _ (GalerkinQ.subQ ratR.one t) rfl (QLe.nn_sub_of_le (QBle.ble_true hb))
    show ratPos.nn t ∧ ratPos.nn (A ratR.one (N t)) ∧ ratPos.nn (A t (N t)) ∧
      ratPos.nn (A (M t (A ratR.one t)) (N t))
    exact ⟨ht, le1, nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero,
      nn_eq _ (M t t) (by lib_ring) (ratPos.nn_mul _ _ ht ht)⟩
  | false =>
    have ge1 : ratPos.nn (A t (N ratR.one)) := nn_eq _ (GalerkinQ.subQ t ratR.one) rfl (QLe.nn_sub_of_le (QBle.ble_false hb))
    show ratPos.nn ratR.one ∧ ratPos.nn (A ratR.one (N ratR.one)) ∧ ratPos.nn (A t (N ratR.one)) ∧
      ratPos.nn (A (M ratR.one (A ratR.one t)) (N t))
    exact ⟨ex_one_nn, nn_eq _ ratR.zero (by lib_ring) ratPos.nn_zero, ge1,
      nn_eq _ ratR.one (by lib_ring) ex_one_nn⟩

/-- **mid_one with the weights min(t_k, 1).** -/
theorem mid_one_w (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) (J : Nat) :
    ratPos.nn (A (A (M (HalveSeq.tw J) (Zm R h nu a))
        (M h (lsumK (fun k => vabs (nonlin R (GalerkinCN.mid a a) k)) (box R))))
      (N (M (HalveSeq.tw J) (Zm R h nu (midIt R h nu a (J + 1)))))) :=
  MidOne.mid_one R h nu hh hnu hz a ha (wt h nu)
    (fun k => (wt_bounds h nu hh hnu k).1) (fun k => (wt_bounds h nu hh hnu k).2.1)
    (fun k => (wt_bounds h nu hh hnu k).2.2.1) (fun k => (wt_bounds h nu hh hnu k).2.2.2) hsmall J

end MidW

#print axioms MidW.tk
#print axioms MidW.wt
#print axioms MidW.wt_bounds
#print axioms MidW.mid_one_w
