/-
  hodge/CubeCut.lean — HODGE goal HC-T3d-4 (the band of boundary cells, counted exactly): the points of the cube
  [0, N)^d with b + sum <= k do not depend on N once N >= k + 1 (same list, same order). Taking b = 0 and comparing
  with the corners: the cells c of the coarse grid with sum c <= k are exactly corners d (k + d), so there are
  C(k + d, d) of them, against C(k, d) interior cells (sum c + d <= k, hodge/CornerCube.corners_cube). The cells of
  the band k < sum c + d, sum c <= k (the only ones that can hold a boundary point of the fine grid) number
  C(k + d, d) - C(k, d).
    cube_cut      (cube d N).filter (b + sum <= k) = (cube d (k + 1)).filter (b + sum <= k) for N >= k + 1
    iff_add       s + d <= k + d iff 0 + s <= k
    low_corners   (cube d (k + 1)).filter (0 + sum <= k) = corners d (k + d)
    low_cnt       its length is bin d (k + d)
  Lean 4 core plus hodge/CornerCubeN. Proofs by hand.
-/
import hodge.CornerCubeN

namespace CubeCut
open Open.HodgeF CornerCnt CubeList CornerSum

/-- The piece of the filtered cube with first coordinate i. -/
def G (d b k i : Nat) : List (List Nat) :=
  ((cube d (k + 1)).filter (fun c => decide (b + i + sumN c ≤ k))).map (fun c => i :: c)

/-- **The filtered cube does not depend on its size beyond k + 1.** -/
theorem cube_cut : ∀ (d b k N : Nat), k + 1 ≤ N →
    (cube d N).filter (fun c => decide (b + sumN c ≤ k)) = (cube d (k + 1)).filter (fun c => decide (b + sumN c ≤ k))
  | 0, _, _, _, _ => rfl
  | d + 1, b, k, N, hN => by
    have hp : ∀ M, k + 1 ≤ M → ∀ i,
        ((cube d M).map (fun j => i :: j)).filter (fun c => decide (b + sumN c ≤ k)) = G d b k i := by
      intro M hM i
      rw [filter_map_cons]
      show ((cube d M).filter (fun c => decide (b + sumN (i :: c) ≤ k))).map (fun c => i :: c) = G d b k i
      have e1 : (cube d M).filter (fun c => decide (b + sumN (i :: c) ≤ k))
          = (cube d M).filter (fun c => decide (b + i + sumN c ≤ k)) := by
        refine filter_congr _ _ _ (fun c _ => ?_)
        show decide (b + sumN (i :: c) ≤ k) = decide (b + i + sumN c ≤ k)
        rw [CornerMem.sumN_cons, Nat.add_assoc]
      rw [e1, cube_cut d (b + i) k M hM]
      all_goals rfl
    show ((List.range N).foldl (fun acc i => acc ++ (cube d N).map (fun j => i :: j)) []).filter
        (fun c => decide (b + sumN c ≤ k))
      = ((List.range (k + 1)).foldl (fun acc i => acc ++ (cube d (k + 1)).map (fun j => i :: j)) []).filter
        (fun c => decide (b + sumN c ≤ k))
    rw [filter_fold (fun i => (cube d N).map (fun j => i :: j)) (fun c => decide (b + sumN c ≤ k)),
      filter_fold (fun i => (cube d (k + 1)).map (fun j => i :: j)) (fun c => decide (b + sumN c ≤ k)),
      fold_ext (fun i => ((cube d N).map (fun j => i :: j)).filter (fun c => decide (b + sumN c ≤ k))) (G d b k)
        (List.range N) _ (fun i _ => hp N hN i),
      fold_ext (fun i => ((cube d (k + 1)).map (fun j => i :: j)).filter (fun c => decide (b + sumN c ≤ k))) (G d b k)
        (List.range (k + 1)) _ (fun i _ => hp (k + 1) (Nat.le_refl _) i)]
    obtain ⟨t, ht⟩ := NegKernel.le_ex hN
    rw [ht]
    refine fold_range_ext (G d b k) k (fun i hi => ?_) t
    show ((cube d (k + 1)).filter (fun c => decide (b + i + sumN c ≤ k))).map (fun c => i :: c) = []
    rw [filter_nil _ _ (fun c _ => dec_f (fun h => Nat.lt_irrefl i (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left i b) (Nat.le_add_right (b + i) (sumN c))) h) hi)))]
    all_goals rfl

theorem iff_add (s k : Nat) : ∀ d : Nat, s + d ≤ k + d ↔ 0 + s ≤ k
  | 0 => by
    show s ≤ k ↔ 0 + s ≤ k
    rw [Nat.zero_add]
    all_goals exact Iff.rfl
  | d + 1 => ⟨fun h => (iff_add s k d).1 (Nat.le_of_succ_le_succ h), fun h => Nat.succ_le_succ ((iff_add s k d).2 h)⟩

/-- **The coarse cells with sum <= k are the corners of size k + d.** -/
theorem low_corners (d k : Nat) :
    (cube d (k + 1)).filter (fun c => decide (0 + sumN c ≤ k)) = corners d (k + d) := by
  rw [CornerCube.corners_cube d (k + d), ← cube_cut d 0 k (k + d + 1) (Nat.succ_le_succ (Nat.le_add_right k d))]
  exact filter_congr _ _ _ (fun c _ => (dec_iff (iff_add (sumN c) k d)).symm)

/-- **There are C(k + d, d) of them.** -/
theorem low_cnt (d k : Nat) : ((cube d (k + 1)).filter (fun c => decide (0 + sumN c ≤ k))).length = bin d (k + d) := by
  rw [low_corners d k]
  exact corners_cnt d (k + d)

end CubeCut

#print axioms CubeCut.cube_cut
#print axioms CubeCut.iff_add
#print axioms CubeCut.low_corners
#print axioms CubeCut.low_cnt
