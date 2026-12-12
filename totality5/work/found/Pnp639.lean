/-
  T330 piece 639. found/Pnp639 -- leaves and values of the tree loop (route W, algorithmic side:
  comparing the leaves of the computation tree with its work).

  With the value 1 at every leaf the tree value is the number of leaves once the fuel reaches
  every leaf (tv_one), the tree value is monotone in the leaf values (tv_mono), and with leaf
  values at least 1 on every leaf the leaves are at most the tree value (lv_le_tv). On the computation tree of Pnp637 this compares
  the number of base calls with the work (base value Pnp526.costN), once the base cost is at
  least 1 on the formulas that reach level 0.
    * tvL_le, tv_one, tv_mono, lv_le_tv.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp636

namespace Found.Pnp639

open Found.Pnp635 (tvL tv lvG)
open Found.Pnp636 (AllL FinT allL_mono tvL_congr)

theorem tvL_le {α : Type} (c c' : α -> Nat) (h : forall y, c y <= c' y) : forall ys : List α, tvL c ys <= tvL c' ys
  | [] => Nat.le_refl 0
  | y :: ys => Nat.add_le_add (h y) (tvL_le c c' h ys)

/-- With the value 1 at every leaf the value is the number of leaves, once the fuel reaches them. -/
theorem tv_one {α : Type} (lf : α -> Bool) (kids : α -> List α) :
    forall (m : Nat) (x : α), FinT lf kids m x -> tv lf (fun _ => 1) kids m x = lvG lf kids m x
  | 0, _, h => nomatch h
  | m + 1, x, h => by
    have h' : (match lf x with | true => True | false => AllL (fun y => FinT lf kids m y) (kids x)) := h
    show (match lf x with | true => 1 | false => tvL (tv lf (fun _ => 1) kids m) (kids x)) =
      (match lf x with | true => 1 | false => tvL (lvG lf kids m) (kids x))
    cases e : lf x with
    | true => rfl
    | false =>
      rw [e] at h'
      exact tvL_congr _ _ (kids x) (allL_mono _ _ (fun y hy => tv_one lf kids m y hy) (kids x) h')

/-- Leaf values that grow give a tree value that grows. -/
theorem tv_mono {α : Type} (lf : α -> Bool) (v v' : α -> Nat) (kids : α -> List α)
    (hv : forall x, lf x = true -> v x <= v' x) : forall (m : Nat) (x : α), tv lf v kids m x <= tv lf v' kids m x
  | 0, _ => Nat.le_refl 0
  | m + 1, x => by
    show (match lf x with | true => v x | false => tvL (tv lf v kids m) (kids x)) <=
      (match lf x with | true => v' x | false => tvL (tv lf v' kids m) (kids x))
    cases e : lf x with
    | true => exact hv x e
    | false => exact tvL_le _ _ (fun y => tv_mono lf v v' kids hv m y) (kids x)

/-- With leaf values at least 1, the leaves are at most the tree value. -/
theorem lv_le_tv {α : Type} (lf : α -> Bool) (v : α -> Nat) (kids : α -> List α)
    (hv : forall x, lf x = true -> 1 <= v x) (m : Nat) (x : α) (hF : FinT lf kids m x) :
    lvG lf kids m x <= tv lf v kids m x := by
  have h := tv_mono lf (fun _ => 1) v kids hv m x
  rw [tv_one lf kids m x hF] at h
  exact h

end Found.Pnp639

#print axioms Found.Pnp639.tvL_le
#print axioms Found.Pnp639.tv_one
#print axioms Found.Pnp639.tv_mono
#print axioms Found.Pnp639.lv_le_tv
