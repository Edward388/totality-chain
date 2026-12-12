/-
  T330 piece 672. found/Pnp672 -- cells of a stack numbered from the bottom (route (a)-2: the
  numbering in which push and pop do not move the other cells, for the segments of the block
  graph, PNP_MAP 2026-12-11 42).

  cellB u i is the i-th bit of the stack u counted from the bottom (the i-th entry of the reversed
  list). Putting bits on top does not change the cells below (cell_app). So if v arises from u by
  changing at most k top bits (Pnp669.Keep), every cell i with i + k < |u| is the same in u and v
  (keep_cell), and after k steps every register keeps its cells below its height minus k
  (run_cell). A block therefore leaves every segment below its window unchanged.
    * revL, nthO, cellB; app_nil, lt_cancel_r, len_revL, rev_app, nth_app, cell_app, keep_cell, run_cell.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp669

namespace Found.Pnp672

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp668 (app_assoc' len_app)
open Found.Pnp669 (Keep run_keep)

/-- The reversed list, by structural recursion. -/
def revL : List Bool -> List Bool
  | [] => []
  | x :: u => revL u ++ [x]

/-- The i-th entry. -/
def nthO : List Bool -> Nat -> Option Bool
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: u, i + 1 => nthO u i

/-- The i-th bit from the bottom. -/
def cellB (u : List Bool) (i : Nat) : Option Bool := nthO (revL u) i

theorem len_revL : forall u : List Bool, (revL u).length = u.length
  | [] => rfl
  | x :: u => by
    show (revL u ++ [x]).length = u.length + 1
    rw [len_app, len_revL u]
    rfl

theorem app_nil : forall u : List Bool, u ++ [] = u
  | [] => rfl
  | x :: u => congrArg (List.cons x) (app_nil u)

theorem lt_cancel_r (a b : Nat) : forall k : Nat, a + k < b + k -> a < b
  | 0, h => h
  | k + 1, h => lt_cancel_r a b k (Nat.lt_of_succ_lt_succ h)

theorem rev_app : forall (L s : List Bool), revL (L ++ s) = revL s ++ revL L
  | [], s => (app_nil (revL s)).symm
  | x :: L, s => by
    show revL (L ++ s) ++ [x] = revL s ++ (revL L ++ [x])
    rw [rev_app L s, app_assoc']

theorem nth_app : forall (A B : List Bool) (i : Nat), i < A.length -> nthO (A ++ B) i = nthO A i
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nth_app A B i (Nat.lt_of_succ_lt_succ h)

/-- Bits put on top do not change the cells below. -/
theorem cell_app (L s : List Bool) (i : Nat) (h : i < s.length) : cellB (L ++ s) i = cellB s i := by
  show nthO (revL (L ++ s)) i = nthO (revL s) i
  rw [rev_app]
  exact nth_app (revL s) (revL L) i (by rw [len_revL]; exact h)

theorem keep_cell (k : Nat) (u v : List Bool) (h : Keep k u v) (i : Nat) (hi : i + k < u.length) :
    cellB u i = cellB v i :=
  match h with
  | ⟨L, L', s, hu, hv, hl, _⟩ => by
    have hs : i < s.length := by
      have q : u.length = L.length + s.length := by rw [hu]; exact len_app L s
      rw [q] at hi
      have q2 : i + k < k + s.length := Nat.lt_of_lt_of_le hi (Nat.add_le_add_right hl s.length)
      rw [Nat.add_comm k] at q2
      exact lt_cancel_r i s.length k q2
    rw [hu, hv, cell_app L s i hs, cell_app L' s i hs]

/-- After k steps every register keeps its cells below its height minus k. -/
theorem run_cell (p : List Ins) (k : Nat) (c : Cfg) (r i : Nat) (hi : i + k < (c.regs r).length) :
    cellB (c.regs r) i = cellB ((run p k c).regs r) i :=
  keep_cell k _ _ (run_keep p k c r) i hi

end Found.Pnp672

#print axioms Found.Pnp672.len_revL
#print axioms Found.Pnp672.app_nil
#print axioms Found.Pnp672.lt_cancel_r
#print axioms Found.Pnp672.rev_app
#print axioms Found.Pnp672.nth_app
#print axioms Found.Pnp672.cell_app
#print axioms Found.Pnp672.keep_cell
#print axioms Found.Pnp672.run_cell
