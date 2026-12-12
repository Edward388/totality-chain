/-
  T330 piece 731. found/Pnp731 -- the value of a block node as a finite list of cells (route (a)-2,
  step (iv): node values of size O(b) instead of whole stacks).

  cellsL u lo n lists the cells lo, ..., lo + n - 1 of the stack u (counted from the bottom,
  Pnp672.cellB). Reading entry e of the list gives cell lo + e (cellsL_nth), and two stacks with
  the same cells in that range give the same list (cellsL_congr). A block node w keeps, for each
  register, the cells of the segments it touched, from the start of the segment of its window bottom
  up to its end height: a list of at most 3b entries per register.
    * cellsL, nthC; cellsL_len, cellsL_nth, cellsL_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp672

namespace Found.Pnp731

open Found.Pnp672 (cellB)

/-- The cells lo, ..., lo + n - 1 of u. -/
def cellsL (u : List Bool) (lo : Nat) : Nat -> List (Option Bool)
  | 0 => []
  | n + 1 => cellB u lo :: cellsL u (lo + 1) n

/-- Entry e of a list of cells (none past the end). -/
def nthC : List (Option Bool) -> Nat -> Option Bool
  | [], _ => none
  | x :: _, 0 => x
  | _ :: l, e + 1 => nthC l e

theorem cellsL_len (u : List Bool) : forall lo n, (cellsL u lo n).length = n
  | _, 0 => rfl
  | lo, n + 1 => congrArg Nat.succ (cellsL_len u (lo + 1) n)

theorem cellsL_nth (u : List Bool) : forall lo n e, e < n -> nthC (cellsL u lo n) e = cellB u (lo + e)
  | _, 0, e, h => absurd h (Nat.not_lt_zero e)
  | lo, _ + 1, 0, _ => rfl
  | lo, n + 1, e + 1, h => by
    show nthC (cellsL u (lo + 1) n) e = cellB u (lo + (e + 1))
    rw [cellsL_nth u (lo + 1) n e (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm lo 1 e]
    rfl

theorem cellsL_congr (u v : List Bool) : forall lo n, (forall e, e < n -> cellB u (lo + e) = cellB v (lo + e)) ->
    cellsL u lo n = cellsL v lo n
  | _, 0, _ => rfl
  | lo, n + 1, h => by
    show cellB u lo :: cellsL u (lo + 1) n = cellB v lo :: cellsL v (lo + 1) n
    have h0 : cellB u lo = cellB v lo := h 0 (Nat.succ_pos n)
    rw [h0, cellsL_congr u v (lo + 1) n (fun e he => by
      have q := h (e + 1) (Nat.succ_lt_succ he)
      rw [Nat.add_right_comm lo 1 e]
      exact q)]

end Found.Pnp731

#print axioms Found.Pnp731.cellsL_len
#print axioms Found.Pnp731.cellsL_nth
#print axioms Found.Pnp731.cellsL_congr
