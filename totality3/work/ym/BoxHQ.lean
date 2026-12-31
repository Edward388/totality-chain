/-
  ym/BoxHQ — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-5b): the condition hQ of ym/GoodTr for the slice of a box
  is a condition on numbers which does not depend on the box.
    sc_mono  BlockPick.Sc a b x y is monotone in the two counts, a, b ≥ 0
    sc_box   Sc at the counts of the closing links of the slice of a box is at most Sc a b 3 12 (ym/CloseCount)
    hq_box   **c · Sc a b 3 12 ≤ Q'² gives the condition hQ for every box**
  Lean 4 core only, no axioms.
-/
import ym.CloseCount
import ym.BlockPick
import ym.B2Box

namespace BoxHQ

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert)
open SU2Char (cN)
open BoxKer (cu)
open SliceTree (Lb Pb)

theorem cn_mo (x : Nat) : ∀ {y : Nat}, x ≤ y → ratO.le (cN ratR x) (cN ratR y) := fun h => by
  induction h with
  | refl => exact ratO.le_refl _
  | step _ ih => exact ratO.le_trans _ _ _ ih (B2Box.cN_le ratR ratO one_nn _ 1)

theorem tw0 : ratO.le ratR.zero BlockPick.tw := ratO.le_trans _ _ _ one_nn BlockPick.tw1

/-- **Sc is monotone in the counts** -/
theorem sc_mono (a b : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b) (x y x' y' : Nat) (hx : x ≤ x') (hy : y ≤ y') :
    ratO.le (BlockPick.Sc a b x y) (BlockPick.Sc a b x' y') := by
  have c20 : ratO.le ratR.zero (cN ratR 20) := SU2CharExp.cN_nn ratR ratO one_nn 20
  have p1 := ratO.mul_nonneg _ _ a0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cn_mo x hx)) tw0)
  have p2 := ratO.mul_nonneg _ _ b0 (ratO.mul_nonneg _ _ (to_sub ratR ratO _ _ (cn_mo y hy)) (ratO.mul_nonneg _ _ c20 tw0))
  refine of_cert ratR ratO _ _ _ (ExpProdTail.nn_add ratR ratO p1 p2) ?_
  unfold BlockPick.Sc
  generalize cN ratR x = X
  generalize cN ratR x' = X'
  generalize cN ratR y = Y
  generalize cN ratR y' = Y'
  generalize cN ratR 20 = C
  generalize BlockPick.tw = w
  lib_ring

section
variable (q m : Nat) (hV : (cu (q + 1)).1 * (cu (q + 1)).2.1 * (cu (q + 1)).2.2 = m + 1) (a b : Q) (a0 : ratO.le ratR.zero a) (b0 : ratO.le ratR.zero b)

include hV a0 b0 in
theorem sc_box : ratO.le (BlockPick.Sc a b (MoveLocal.ct (BlockMove.rk m 3) (Lb (cu (q + 1)) m)) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m 3)) (Pb (cu (q + 1)) m))) (BlockPick.Sc a b 3 12) :=
  sc_mono a b a0 b0 _ _ 3 12 (CloseCount.lnk3 (cu (q + 1)) m hV) (CloseCount.plq12 (cu (q + 1)) m hV)

include hV a0 b0 in
/-- **the condition hQ for every box** -/
theorem hq_box (c Q' : Nat) (h : ratO.le (ratR.mul (cN ratR c) (BlockPick.Sc a b 3 12)) (cN ratR (Q' * Q'))) :
    ratO.le (ratR.mul (cN ratR c) (BlockPick.Sc a b (MoveLocal.ct (BlockMove.rk m 3) (Lb (cu (q + 1)) m)) (MoveLocal.ct (MoveLocal.rp (BlockMove.rk m 3)) (Pb (cu (q + 1)) m)))) (cN ratR (Q' * Q')) :=
  ratO.le_trans _ _ _ (ExpProdTail.mul_le_l ratR ratO (cN ratR c) (SU2CharExp.cN_nn ratR ratO one_nn c) (sc_box q m hV a b a0 b0)) h
end

end BoxHQ

#print axioms BoxHQ.sc_mono
#print axioms BoxHQ.sc_box
#print axioms BoxHQ.hq_box
