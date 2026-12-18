/-
  hodge/CornerCubeN.lean — HODGE goal HC-T3d-3 (the corners inside any larger cube): for every N >= n + 1 the corner
  list corners d n is, entry for entry and in order, the cube list cube d N filtered by sum + d <= n. With
  N = m (k + 1) this puts the corners of the fine grid m k inside a cube that hodge/CubeRegroup splits into the
  cells of the coarse grid k.
    corners_cubeN   corners d n = (cube d N).filter (sum + d <= n) for n + 1 <= N
  Lean 4 core plus hodge/CornerCube. Proofs by hand.
-/
import hodge.CornerCube

namespace CornerCubeN
open Open.HodgeF CornerCnt CubeList CornerSum

/-- **corners d n is cube d N filtered by sum + d <= n, for every N >= n + 1.** -/
theorem corners_cubeN : ∀ (d n N : Nat), n + 1 ≤ N →
    corners d n = (cube d N).filter (fun c => decide (sumN c + d ≤ n))
  | 0, n, _, _ => (filt_t (fun c => decide (sumN c + 0 ≤ n)) [] [] (dec_t (Nat.zero_le n))).symm
  | d + 1, n, N, hN => by
    rw [corners_succ d n]
    show _ = ((List.range N).foldl (fun acc i => acc ++ (cube d N).map (fun j => i :: j)) []).filter
      (fun c => decide (sumN c + (d + 1) ≤ n))
    rw [filter_fold (fun i => (cube d N).map (fun j => i :: j)) (fun c => decide (sumN c + (d + 1) ≤ n))]
    show _ = (List.range N).foldl
      (fun acc i => acc ++ ((cube d N).map (fun j => i :: j)).filter (fun c => decide (sumN c + (d + 1) ≤ n))) []
    have hp : ∀ i, ((cube d N).map (fun j => i :: j)).filter (fun c => decide (sumN c + (d + 1) ≤ n)) = piece d n i := by
      intro i
      rw [filter_map_cons]
      show ((cube d N).filter (fun c => decide (sumN (i :: c) + (d + 1) ≤ n))).map (fun c => i :: c)
        = ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)
      have e1 : (cube d N).filter (fun c => decide (sumN (i :: c) + (d + 1) ≤ n))
          = (cube d N).filter (fun c => decide (i + sumN c + d + 1 ≤ n)) := by
        refine filter_congr _ _ _ (fun c _ => ?_)
        show decide (sumN (i :: c) + (d + 1) ≤ n) = decide (i + sumN c + d + 1 ≤ n)
        rw [CornerMem.sumN_cons]
        all_goals rfl
      rw [e1, corners_cubeN d n N hN, filter_filter (fun c => decide (sumN c + d ≤ n))
        (fun c => decide (i + sumN c + d + 1 ≤ n)) (fun c h => dec_t (sum_le_part i (sumN c) d n (le_of_dec h)))]
    rw [fold_ext _ _ (List.range N) [] (fun i _ => hp i)]
    obtain ⟨t, ht⟩ := NegKernel.le_ex hN
    rw [ht]
    refine (fold_range_ext (piece d n) n (fun i hi => ?_) t).symm
    show ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c) = []
    rw [filter_nil _ _ (fun c _ => dec_f (fun h => Nat.not_le_of_gt hi
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right i (sumN c)) (Nat.le_trans (Nat.le_add_right _ d)
        (Nat.le_succ _))) h)))]
    all_goals rfl

end CornerCubeN

#print axioms CornerCubeN.corners_cubeN
