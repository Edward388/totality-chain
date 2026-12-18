/-
  hodge/CornerCube.lean — HODGE goal HC-T3d-3 (the corners as a filtered cube): the corner list corners d n of the
  Riemann sums of stmt/hodgef/Simplex is, entry for entry and in the same order, the cube list cube d (n + 1)
  (hodge/CubeList) filtered by sum + d <= n; and a gadd-sum over a filtered list is the sum over the whole list of
  the terms cut off by the filter. Together they turn a Riemann sum over the simplex corners into a sum over a cube
  with an indicator weight, where the regrouping into the cells of a coarser grid is a product regrouping.
    corners_cube   corners d n = (cube d (n + 1)).filter (sum + d <= n)
    fold_filter    a gadd-fold over a filtered list is a fold over the list with cut-off terms
    gsum_filter    the gsumL form
  Lean 4 core plus hodge/CornerCnt, hodge/CubeList, hodge/CornerSum. Proofs by hand.
-/
import hodge.CornerCnt
import hodge.CubeList
import hodge.CornerSum

namespace CornerCube
open Open.HodgeF CornerCnt CubeList CornerSum

/-- **corners d n is cube d (n + 1) filtered by sum + d <= n.** -/
theorem corners_cube : ∀ d n : Nat,
    corners d n = (cube d (n + 1)).filter (fun c => decide (sumN c + d ≤ n))
  | 0, n => (filt_t (fun c => decide (sumN c + 0 ≤ n)) [] [] (dec_t (Nat.zero_le n))).symm
  | d + 1, n => by
    rw [corners_succ d n]
    show _ = ((List.range (n + 1)).foldl (fun acc i => acc ++ (cube d (n + 1)).map (fun j => i :: j)) []).filter
      (fun c => decide (sumN c + (d + 1) ≤ n))
    rw [filter_fold (fun i => (cube d (n + 1)).map (fun j => i :: j)) (fun c => decide (sumN c + (d + 1) ≤ n))]
    show _ = (List.range (n + 1)).foldl
      (fun acc i => acc ++ ((cube d (n + 1)).map (fun j => i :: j)).filter (fun c => decide (sumN c + (d + 1) ≤ n))) []
    refine fold_ext _ _ (List.range (n + 1)) [] (fun i _ => ?_)
    rw [filter_map_cons]
    show ((corners d n).filter (fun c => decide (i + sumN c + d + 1 ≤ n))).map (fun c => i :: c)
      = ((cube d (n + 1)).filter (fun c => decide (sumN (i :: c) + (d + 1) ≤ n))).map (fun c => i :: c)
    have e1 : (cube d (n + 1)).filter (fun c => decide (sumN (i :: c) + (d + 1) ≤ n))
        = (cube d (n + 1)).filter (fun c => decide (i + sumN c + d + 1 ≤ n)) := by
      refine filter_congr _ _ _ (fun c _ => ?_)
      show decide (sumN (i :: c) + (d + 1) ≤ n) = decide (i + sumN c + d + 1 ≤ n)
      rw [CornerMem.sumN_cons]
      all_goals rfl
    rw [e1, corners_cube d n, filter_filter (fun c => decide (sumN c + d ≤ n))
      (fun c => decide (i + sumN c + d + 1 ≤ n)) (fun c h => dec_t (sum_le_part i (sumN c) d n (le_of_dec h)))]

/-- The term t x cut off where p x fails. -/
def cut {α : Type} (p : α → Bool) (t : α → GQ) (x : α) : GQ := cond (p x) (t x) gzero

theorem cut_t {α : Type} (p : α → Bool) (t : α → GQ) (x : α) (h : p x = true) : cut p t x = t x := by
  show cond (p x) (t x) gzero = t x
  rw [h]
  all_goals rfl

theorem cut_f {α : Type} (p : α → Bool) (t : α → GQ) (x : α) (h : p x = false) : cut p t x = gzero := by
  show cond (p x) (t x) gzero = gzero
  rw [h]
  all_goals rfl

/-- **A gadd-fold over a filtered list is a fold with cut-off terms.** -/
theorem fold_filter {α : Type} (p : α → Bool) (t : α → GQ) : ∀ (l : List α) (a : GQ),
    (l.filter p).foldl (fun s c => gadd s (t c)) a = l.foldl (fun s c => gadd s (cut p t c)) a
  | [], _ => rfl
  | x :: l, a => by
    show (List.filter p (x :: l)).foldl (fun s c => gadd s (t c)) a
      = l.foldl (fun s c => gadd s (cut p t c)) (gadd a (cut p t x))
    cases hp : p x with
    | true =>
      rw [filt_t p x l hp, cut_t p t x hp]
      exact fold_filter p t l (gadd a (t x))
    | false =>
      rw [filt_f p x l hp, cut_f p t x hp, gadd_zero]
      exact fold_filter p t l a

/-- **The gsumL form.** -/
theorem gsum_filter {α : Type} (p : α → Bool) (t : α → GQ) (l : List α) :
    gsumL t (l.filter p) = gsumL (cut p t) l :=
  fold_filter p t l gzero

end CornerCube

#print axioms CornerCube.corners_cube
#print axioms CornerCube.cut_t
#print axioms CornerCube.cut_f
#print axioms CornerCube.fold_filter
#print axioms CornerCube.gsum_filter
