/-
  ym/PerBox — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-8k): the loss of one box is at most a constant times the
  28th power of the coupling.
    Bd        the bound of the loss of the slice with the constant V, for the order N of truncation and all exact sums of degree at least D₀
    per_box   **for each box and each time 2^(J+1) there is C such that for all B ≥ 1 and all couplings with B ≤ b and action at most S₀ B:
              (tr W^T)² ≤ C B^28 Σ_p Σ_q W^T(p, q)²** for some order of truncation
  The power 28 is the same for all boxes; C depends on the box.  This is not the statement Band0, where C is the same for all boxes.
  It holds for a truncated kernel with exact finite sums for the Haar measure (they exist for every degree, ChiExp.oneX); the limit of the
  truncation is not taken here.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.NumGrow

namespace PerBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec SheetSum RectStokes GaussSum CellLoss PathShift PathMean CellPair GroupMv PairCube CubeMono PolyInv SliceGp PushProd LinkInv PolyMap PolyLoss
open TwistGap hiding cs
open GaugeAct TrunStep SliceLoss SliceEnd BlockFib
open SU2Char (cN)
open HolLoss (Wp)
open GqPoly (dk)
open CellPick (cn_nn cn_le)
open SliceTree (sL tL Lb Pb)

/-- **the bound of the loss of the slice of a box**, for the order N of truncation and all exact sums of degree at least D₀ -/
def Bd (L : BoxKer.Tr) (m : Nat) (a b : Q) (k N D0 V : Nat) : Prop :=
  ∀ (w1 : Un ratR → Q) (l1 : List (Un ratR)), (∀ u, ratO.le ratR.zero (w1 u)) → sm ratR w1 l1 = ratR.one →
    ∀ D, D0 ≤ D → (∀ f, Pd D f → Ri ratR (unG ratR) w1 l1 f ∧ Li ratR (unG ratR) w1 l1 f) → ChiExp.Exa w1 l1 D →
    ratO.le (ratR.mul (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 k) p p)) (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => (Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 k) p p)))
      (ratR.mul (cN ratR V) (I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun p => I ratR (wn w1 (m + m + 3 + m)) (ln l1 (m + m + 3 + m)) (fun q => ratR.mul ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 k) p q) ((Wp (m + 1) (m + m) 3 m (sL L m) (tL L m) a b (Lb L m) (Pb L m) N w1 l1 k) p q)))))

/-- **the loss of one box is at most a constant times a power of the coupling, and the power is the same for all boxes** -/
theorem per_box (L : BoxKer.Tr) (m : Nat) (hV : L.1 * L.2.1 * L.2.2 = m + 1) (S0 : Nat) (S01 : 1 ≤ S0) (k J : Nat) (hk : k + k + 1 = FormPow.ix (J + 1)) :
    ∃ C, ∀ B, 1 ≤ B → ∀ a b : Q, ratO.le ratR.zero a → ratO.le (cN ratR B) b → ratO.le (Mx a b (Lb L m) (Pb L m)) (cN ratR (S0 * B)) →
      ∃ N D0, Bd L m a b k N D0 (C * B ^ 28) := by
  obtain ⟨C, hC⟩ := NumGrow.pick m (k + k + 2) S0 ((Pb L m).length + 1) J (Nat.succ_le_succ (Nat.zero_le _)) S01
  refine ⟨C, fun B B1 a b a0 hB hS => ?_⟩
  obtain ⟨w, e, Q', M, u, M0, d, M1, Y, ow, hw, he, Q1, hQ, hM, hu, hM0, hd1, hd2, hM1, Y1, hY, hV'⟩ := hC B B1
  have bp : YMChain.Pos ratR ratO b := BallMass.pos_up _ _ (BoxNum.cpos B B1) hB
  have S1 : 1 ≤ S0 * B := Nat.mul_le_mul S01 B1
  generalize hx1 : M + 11 + 12 * dgr a b (Lb L m) (Pb L m) (8 * (S0 * B) + (d + 1)) = x1
  generalize hx2 : (m + m + 3 + m) * (dgr a b (Lb L m) (Pb L m) (8 * (S0 * B) + (d + 1)) * 2) = x2
  generalize hx3 : dk 4 M1 = x3
  generalize hx4 : dk x3 (m + m) = x4
  generalize hy1 : 4 * (w * w) * 4 + 4 * (w * w) * 4 = y1
  refine ⟨8 * (S0 * B) + (d + 1), (M + 2) + 3 * (x1 + x2 + (x3 + x4)) + 9 + (M0 + 7 + 4 + (y1 + M1)), fun w1 l1 w0 w11 D hD hq hx => ?_⟩
  have r := SliceNum.slice L m hV a b a0 B hB (invQ b) (SphPos.inv_pos _ bp).1 (mul_invQ _ bp.2) (S0 * B) S1 hS k J hk w ow hw e he Q' Q1 hQ M hM u M0 hu hM0 d hd1 hd2
    ((Pb L m).length + 1) (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ _) M1 hM1 Y Y1 hY w1 l1 w0 w11 (x1 + x2 + (x3 + x4)) D hq hx
    (by
      rw [hx1]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    (by
      rw [hx2]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
    (by
      rw [hx3]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    (by
      rw [hx3, hx4]
      exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))
    (Nat.le_trans (Nat.le_add_right _ _) hD)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hD)
    (by
      rw [hy1]
      exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hD)
    (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) (Nat.le_add_left _ _)) hD)
  exact ratO.le_trans _ _ _ r (ratO.mul_le_mul_right _ _ _ (cn_le _ _ hV') (I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun x => I_nn ratR ratO _ _ (wn_nn w1 w0 _) _ (fun y => TwistGap.sq0 ratR ratO _))))

end PerBox

#print axioms PerBox.per_box
