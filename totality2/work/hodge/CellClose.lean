/-
  hodge/CellClose.lean — HODGE goal HC-T3c-1 (the points of a fine cell are near its coarse corner): for k, m > 0
  and j < m,
      0 <= (m c + j)/(k m) - c/k = j/(k m) <= 1/k,
  so the parameter of the fine corner liftC m c j of the grid k m is within 1/k of the coarse corner c of the grid k
  in every coordinate (CloseL with delta = 1/k), the closeness that the continuity of the pulled-back form needs.
    coord_close     one coordinate
    close_lift      the whole corner
  Lean 4 core plus hodge/BandQ, hodge/QLe, hodge/LoPolar, hodge/CornerLift. Proofs by hand.
-/
import hodge.BandQ
import hodge.QLe
import hodge.LoPolar
import hodge.CornerLift

namespace CellClose
open Open.HodgeF LibRat Open.RQ LibRing NSChain RatModel RsumScale BandQ CornerLift

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem ne_of_pos (k : Nat) (hk : 0 < k) : qN k ≠ zeroQ := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k' => rw [qN_cast]; exact CNParam.cast_ne k'

theorem qN_nn (j : Nat) : ratPos.nn (qN j) := by
  rw [qN_cast]
  exact RatModel.nn_cast ratR ratCone j

/-- **One coordinate: |(m c + j)/(k m) - c/k| <= 1/k for j < m.** -/
theorem coord_close (k m c j : Nat) (hk : 0 < k) (hm : 0 < m) (hj : j < m) :
    leQ (absQ (subQ (mulQ (qN (m * c + j)) (invQ (qN (k * m)))) (mulQ (qN c) (invQ (qN k))))) (invQ (qN k)) := by
  have um : M (qN m) (invQ (qN m)) = ratR.one := kinv m hm
  have e : subQ (mulQ (qN (m * c + j)) (invQ (qN (k * m)))) (mulQ (qN c) (invQ (qN k)))
      = M (qN j) (M (invQ (qN k)) (invQ (qN m))) := by
    rw [qN_mul, HomInv.inv_mul (qN k) (qN m) (ne_of_pos k hk), qN_cast (m * c + j), RatModel.cast_add, castN_mul,
      ← qN_cast m, ← qN_cast c, ← qN_cast j]
    show A (M (A (M (qN m) (qN c)) (qN j)) (M (invQ (qN k)) (invQ (qN m)))) (N (M (qN c) (invQ (qN k)))) = _
    generalize invQ (qN k) = i
    generalize invQ (qN m) = u at um ⊢
    generalize qN m = qm at um ⊢
    calc A (M (A (M qm (qN c)) (qN j)) (M i u)) (N (M (qN c) i))
        = A (M (M (M qm u) (qN c)) i) (A (M (qN j) (M i u)) (N (M (qN c) i))) := by lib_ring
      _ = M (qN j) (M i u) := by rw [um]; lib_ring
  have hnn : ratPos.nn (M (qN j) (M (invQ (qN k)) (invQ (qN m)))) :=
    ratPos.nn_mul _ _ (qN_nn j) (ratPos.nn_mul _ _ (inv_nn k hk) (inv_nn m hm))
  rw [e, LoPolar.abs_of_nn _ hnn]
  apply QLe.le_of_nn_sub
  obtain ⟨d, hd⟩ := DyadicModelZ.le_dest hj
  have hm' : qN m = A (A ratR.one (qN j)) (qN d) := by
    rw [← hd, qN_cast, RatModel.cast_add, qN_cast j, qN_cast d]
    rfl
  show ratPos.nn (A (invQ (qN k)) (N (M (qN j) (M (invQ (qN k)) (invQ (qN m))))))
  have r : A (invQ (qN k)) (N (M (qN j) (M (invQ (qN k)) (invQ (qN m)))))
      = M (M (invQ (qN k)) (invQ (qN m))) (A ratR.one (qN d)) := by
    calc A (invQ (qN k)) (N (M (qN j) (M (invQ (qN k)) (invQ (qN m)))))
        = A (M (invQ (qN k)) (A ratR.one (N (M (qN m) (invQ (qN m))))))
            (M (M (invQ (qN k)) (invQ (qN m))) (A (qN m) (N (qN j)))) := by lib_ring
      _ = A (M (invQ (qN k)) (A ratR.one (N ratR.one)))
            (M (M (invQ (qN k)) (invQ (qN m))) (A (A (A ratR.one (qN j)) (qN d)) (N (qN j)))) := by
          rw [um, hm']
      _ = M (M (invQ (qN k)) (invQ (qN m))) (A ratR.one (qN d)) := by lib_ring
  rw [r]
  exact ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (inv_nn k hk) (inv_nn m hm))
    (ratPos.nn_add _ _ (RatModel.nn_one' ratR ratCone) (qN_nn d))

/-- **The fine corner liftC m c j is within 1/k of the coarse corner c.** -/
theorem close_lift (k m : Nat) (hk : 0 < k) (hm : 0 < m) : ∀ (c j : List Nat), c.length = j.length →
    (∀ x, x ∈ j → x < m) →
    CloseL ((liftC m c j).map (fun i => mulQ (qN i) (invQ (qN (k * m)))))
      (c.map (fun i => mulQ (qN i) (invQ (qN k)))) (invQ (qN k))
  | [], _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, [], hl, _ => Nat.noConfusion hl
  | c0 :: cs, j0 :: js, hl, hj => fun i hi =>
    match i, hi with
    | 0, _ => coord_close k m c0 j0 hk hm (hj j0 (List.Mem.head _))
    | i + 1, hi => close_lift k m hk hm cs js (Nat.succ.inj hl) (fun x hx => hj x (List.Mem.tail _ hx)) i
        (Nat.lt_of_succ_lt_succ hi)

end CellClose

#print axioms CellClose.ne_of_pos
#print axioms CellClose.qN_nn
#print axioms CellClose.coord_close
#print axioms CellClose.close_lift
