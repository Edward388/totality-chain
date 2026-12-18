/-
  hodge/FineSplit.lean — HODGE goal HC-T3d-6 (the Riemann sums of the grids k and k m, cell by cell): for any
  function F on corners,
      sum over corners d (k m) of F = sum over cells c in [0, k]^d of sum over offsets j in [0, m)^d of
                                      [m c + j is a corner] F(m c + j),
      sum over corners d k of G      = sum over cells c in [0, k]^d of [c is a corner] G(c),
  so the two Riemann sums are compared cell by cell. On an interior cell (sum c + d <= k) every offset counts, on
  an outer cell (k < sum c) none does (hodge/CellBand); only the band cells mix.
    gsum_congr_mem   sums agree when the terms agree on the list
    fine_regroup     the fine sum regrouped into the cells of [0, k]^d
    coarse_cube      the coarse sum as a cube sum with the corner indicator
    cell_inner       interior cells: the indicator drops
    cell_outer       outer cells: the cell contributes 0
  Lean 4 core plus hodge/CubeRegroup, hodge/CornerCubeN, hodge/CellBand. Proofs by hand.
-/
import hodge.CubeRegroup
import hodge.CornerCubeN
import hodge.CellBand

namespace FineSplit
open Open.HodgeF LibRat Open.RQ LibRing CornerSum CubeList CornerLift CubeRegroup CornerCube

variable {α : Type}

theorem gsum_congr_mem (f g : α → GQ) : ∀ l : List α, (∀ x, x ∈ l → f x = g x) → gsumL f l = gsumL g l
  | [], _ => rfl
  | x :: l, h => by
    rw [gsum_cons, gsum_cons, h x (List.Mem.head _), gsum_congr_mem f g l (fun y hy => h y (List.Mem.tail _ hy))]

/-- The corner indicator of the grid n in dimension d. -/
def ind (d n : Nat) (c : List Nat) : Bool := decide (sumN c + d ≤ n)

theorem le_fine (k m : Nat) (hm : 0 < m) : k * m + 1 ≤ m * (k + 1) := by
  rw [Nat.mul_comm k m]
  exact Nat.add_le_add_left (show 1 ≤ m from hm) (m * k)

/-- **The fine sum regrouped into the cells of [0, k]^d.** -/
theorem fine_regroup (d k m : Nat) (hm : 0 < m) (F : List Nat → GQ) :
    gsumL F (corners d (k * m))
      = gsumL (fun c => gsumL (fun j => cut (ind d (k * m)) F (liftC m c j)) (cube d m)) (cube d (k + 1)) := by
  rw [CornerCubeN.corners_cubeN d (k * m) (m * (k + 1)) (le_fine k m hm)]
  rw [gsum_filter (fun c => decide (sumN c + d ≤ k * m)) F (cube d (m * (k + 1)))]
  exact cube_regroup m (k + 1) d (cut (ind d (k * m)) F)

/-- **The coarse sum as a cube sum with the corner indicator.** -/
theorem coarse_cube (d k : Nat) (G : List Nat → GQ) :
    gsumL G (corners d k) = gsumL (cut (ind d k) G) (cube d (k + 1)) := by
  rw [corners_cube d k]
  exact gsum_filter (fun c => decide (sumN c + d ≤ k)) G (cube d (k + 1))

/-- **Interior cells: every offset counts.** -/
theorem cell_inner (d k m : Nat) (F : List Nat → GQ) (c : List Nat) (hl : c.length = d) (hs : sumN c + d ≤ k) :
    gsumL (fun j => cut (ind d (k * m)) F (liftC m c j)) (cube d m) = gsumL (fun j => F (liftC m c j)) (cube d m) :=
  gsum_congr_mem _ _ (cube d m) (fun j hj =>
    cut_t (ind d (k * m)) F (liftC m c j)
      (CellBand.ind_in d k m c j hl hs (cube_mem d m j hj).1 (cube_mem d m j hj).2))

/-- **Outer cells contribute 0.** -/
theorem cell_outer (d k m : Nat) (hm : 0 < m) (F : List Nat → GQ) (c : List Nat) (hl : c.length = d)
    (hs : k < sumN c) :
    gsumL (fun j => cut (ind d (k * m)) F (liftC m c j)) (cube d m) = gzero :=
  (gsum_congr_mem _ (fun _ => gzero) (cube d m) (fun j hj =>
    cut_f (ind d (k * m)) F (liftC m c j)
      (CellBand.ind_out d k m hm c j hl (cube_mem d m j hj).1 hs))).trans (gsum_zero (cube d m))

end FineSplit

#print axioms FineSplit.gsum_congr_mem
#print axioms FineSplit.le_fine
#print axioms FineSplit.fine_regroup
#print axioms FineSplit.coarse_cube
#print axioms FineSplit.cell_inner
#print axioms FineSplit.cell_outer
