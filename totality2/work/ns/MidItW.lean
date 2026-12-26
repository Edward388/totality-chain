/-
  ns/MidItW.lean — T37 goal G795cnR3-S2f (the weighted ball along the midpoint Picard iterates): with
  ZW(u) = D(u) + h (nu/2) W(u) (D = sum |k|^2 |u_k|_1, W = sum |k|^4 |u_k|_1) and Z_a = X_a + h (nu/2) D_a, if
      nu/2 >= 48 (4 Z_a)          (the smallness of MidIter.ball, which keeps X of every midpoint below 2 Z_a)
      nu/2 >= 192 (4 Z_a)         (the smallness of MidKeepW.mid_keep_w with K = 2 Z_a)
  then every iterate b_j = midIt a j has ZW(b_j) <= 2 ZW(a) (ball_w), uniformly in the truncation R.
    c192, ZW, ZW_nn, ball_w
  Lean 4 core plus ns/MidKeepW, ns/MidIter. Proofs by hand.
-/
import ns.MidKeepW
import ns.MidIter

namespace MidItW
open Open.RQ LibRat LibRing GalerkinQ FlatV BdLip CxBd VAbs WienerImp WienerImpStep PicardBall MidNext MidIter

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The constant 192 of mid_keep_w. -/
def c192 : Q :=
  M (M (A (A (A (A (A ratR.one ratR.one) ratR.one) ratR.one) ratR.one) ratR.one) (A ratR.one (A (A ratR.one ratR.one) ratR.one)))
    (A (A (A ratR.one ratR.one) (A ratR.one ratR.one)) (A (A ratR.one ratR.one) (A ratR.one ratR.one)))

/-- ZW_u = D_u + h (nu/2) W_u. -/
def ZW (R : Nat) (h nu : Q) (u : K3 → V) : Q := A (wD R u) (M (M h (M nu GalerkinCN.halfQ)) (MidKeepW.wW R u))

theorem ZW_nn (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (u : K3 → V) : ratPos.nn (ZW R h nu u) :=
  ratPos.nn_add _ _ (MidKeep.wD_nn R u)
    (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh (ratPos.nn_mul _ _ hnu hf_nn)) (MidKeepW.wW_nn R u))

/-- **The iterates stay in the weighted ball 2 ZW_a.** -/
theorem ball_w (R : Nat) (h nu : Q) (hh : ratPos.nn h) (hnu : ratPos.nn nu) (hz : M nu GalerkinCN.halfQ ≠ zeroQ)
    (a : K3 → V) (ha : ∀ q, inBox R q = false → a q = vz)
    (hsmall : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c48
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a)))))))
    (hsw : ratPos.nn (A (M nu GalerkinCN.halfQ) (N (M c192
      (A (A (Zm R h nu a) (Zm R h nu a)) (A (Zm R h nu a) (Zm R h nu a))))))) :
    ∀ j, ratPos.nn (A (A (ZW R h nu a) (ZW R h nu a)) (N (ZW R h nu (midIt R h nu a j))))
  | 0 => by
    show ratPos.nn (A (A (ZW R h nu a) (ZW R h nu a)) (N (ZW R h nu a)))
    exact nn_eq _ (ZW R h nu a) (by
      generalize ZW R h nu a = Z
      lib_ring) (ZW_nn R h nu hh hnu a)
  | j + 1 => by
    have hK : ratPos.nn (A (Zm R h nu a) (Zm R h nu a)) :=
      ratPos.nn_add _ _ (Zm_nn R h nu hh hnu a) (Zm_nn R h nu hh hnu a)
    have hX := (mid_in R h nu hh hnu a (midIt R h nu a j) (ball R h nu hh hnu hz a ha hsmall j)).1
    have k := MidKeepW.mid_keep_w R h nu (A (Zm R h nu a) (Zm R h nu a)) hh hnu hK a (midIt R h nu a j) ha
      (it_supp R h nu a ha j) hX (ball_w R h nu hh hnu hz a ha hsmall hsw j) hsw
    have hv : ratPos.nn (M nu GalerkinCN.halfQ) := ratPos.nn_mul _ _ hnu hf_nn
    apply PicardSize.nn_cancel (M nu GalerkinCN.halfQ) _ hv hz
    show ratPos.nn (M (M nu GalerkinCN.halfQ) (A (A (ZW R h nu a) (ZW R h nu a))
      (N (ZW R h nu (midNext R h nu a (midIt R h nu a j))))))
    unfold ZW at k ⊢
    generalize wD R (midNext R h nu a (midIt R h nu a j)) = D' at k ⊢
    generalize MidKeepW.wW R (midNext R h nu a (midIt R h nu a j)) = W' at k ⊢
    generalize wD R a = Da at k ⊢
    generalize MidKeepW.wW R a = Wa at k ⊢
    generalize M nu GalerkinCN.halfQ = v at k ⊢
    exact nn_eq _ _ (by lib_ring) k

end MidItW

#print axioms MidItW.c192
#print axioms MidItW.ZW
#print axioms MidItW.ZW_nn
#print axioms MidItW.ball_w
