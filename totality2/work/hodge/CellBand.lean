/-
  hodge/CellBand.lean — HODGE goal HC-T3d-5 (which coarse cells meet the fine corners): split the fine grid of the
  corners d (k m) into the cells c of the coarse grid, the fine point of the cell c with offset j (0 <= j_i < m)
  being m c + j (hodge/CornerLift.liftC). Then
    interior cells  sum c + d <= k:  every fine point m c + j is a corner (indicator 1)
    outer cells     k < sum c:       no fine point m c + j is a corner (indicator 0)
  so only the band cells (k < sum c + d, sum c <= k; C(k + d, d) - C(k, d) of them, hodge/CubeCut) can hold both.
    cell_low    m s + t + d <= k m, m > 0  gives s <= k
    cell_band   a fine corner m c + j lies in a cell with sum c <= k
    cell_in     interior cells: m c + j is a corner
    ind_in, ind_out    the same as values of the corner indicator decide (sum + d <= k m)
  Lean 4 core plus hodge/CornerLift, hodge/CornerCnt. Proofs by hand.
-/
import hodge.CornerLift
import hodge.CornerCnt

namespace CellBand
open Open.HodgeF CornerMem CornerLift

/-- **m s + t + d <= k m with m > 0 gives s <= k.** -/
theorem cell_low (m k s t d : Nat) (hm : 0 < m) (h : m * s + t + d ≤ k * m) : s ≤ k :=
  match Nat.lt_or_ge s (k + 1) with
  | Or.inl h' => Nat.le_of_lt_succ h'
  | Or.inr h' => absurd
      (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (show 1 ≤ m from hm) (m * k))
        (Nat.le_of_eq (Nat.mul_succ m k).symm)) (mul_le_l m _ _ h'))
        (Nat.le_trans (Nat.le_add_right (m * s) t) (Nat.le_add_right (m * s + t) d)))
        (Nat.le_trans h (Nat.le_of_eq (Nat.mul_comm k m))))
      (fun e => Nat.lt_irrefl (m * k) (Nat.lt_of_lt_of_le (Nat.lt_succ_self (m * k)) e))

/-- **A fine corner m c + j lies in a coarse cell with sum c <= k.** -/
theorem cell_band (d k m : Nat) (hm : 0 < m) (c js : List Nat) (hl : c.length = d) (hjl : js.length = d)
    (h : liftC m c js ∈ corners d (k * m)) : sumN c ≤ k := by
  have hs := (corners_mem d (k * m) (liftC m c js) h).2
  rw [sum_lift m c js (hl.trans hjl.symm)] at hs
  exact cell_low m k (sumN c) (sumN js) d hm hs

/-- **Interior cells: every fine point is a corner.** -/
theorem cell_in (d k m : Nat) (c js : List Nat) (hl : c.length = d) (hs : sumN c + d ≤ k) (hjl : js.length = d)
    (hj : ∀ x, x ∈ js → x < m) : liftC m c js ∈ corners d (k * m) :=
  lift_mem d k m c js (corners_of d k c hl hs) hjl hj

/-- **The corner indicator is 1 on interior cells.** -/
theorem ind_in (d k m : Nat) (c js : List Nat) (hl : c.length = d) (hs : sumN c + d ≤ k) (hjl : js.length = d)
    (hj : ∀ x, x ∈ js → x < m) : decide (sumN (liftC m c js) + d ≤ k * m) = true :=
  CornerCnt.dec_t (corners_mem d (k * m) _ (cell_in d k m c js hl hs hjl hj)).2

/-- **The corner indicator is 0 on outer cells.** -/
theorem ind_out (d k m : Nat) (hm : 0 < m) (c js : List Nat) (hl : c.length = d) (hjl : js.length = d)
    (hs : k < sumN c) : decide (sumN (liftC m c js) + d ≤ k * m) = false :=
  CornerCnt.dec_f (fun h => by
    rw [sum_lift m c js (hl.trans hjl.symm)] at h
    exact Nat.lt_irrefl k (Nat.lt_of_lt_of_le hs (cell_low m k (sumN c) (sumN js) d hm h)))

end CellBand

#print axioms CellBand.cell_low
#print axioms CellBand.cell_band
#print axioms CellBand.cell_in
#print axioms CellBand.ind_in
#print axioms CellBand.ind_out
