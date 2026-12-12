/-
  T330 piece 673. found/Pnp673 -- a cell stays as it was while every block starts high above it
  (route (a)-2: the last block that wrote a cell, for the block graph of PNP_MAP 2026-12-11 42).

  Run in blocks of b steps. If at the start of each of the blocks w, ..., n - 1 the register r is
  higher than i + b, then cell i (counted from the bottom) at the start of block n is the cell i at
  the start of block w (cells_stay). So the content of a cell at the start of a block is the
  content after the last block that started within b of it: the block graph only needs, for each
  block and each stack, the last earlier block whose window reached the cells it reads.
    * md, cells_stay, cells_from.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp672
import found.Pnp671
import lib.Semi

namespace Found.Pnp673

open Found.Pnp20 (Ins Cfg run run_add)
open Found.Pnp672 (cellB run_cell)

theorem md (b w m : Nat) : b * (w + m) = b * w + b * m := by lib_nat

/-- While every block starts higher than i + b, cell i does not change. -/
theorem cells_stay (p : List Ins) (b : Nat) (c : Cfg) (r i : Nat) : forall n : Nat,
    (forall m, m < n -> i + b < ((run p (b * m) c).regs r).length) ->
    cellB (c.regs r) i = cellB ((run p (b * n) c).regs r) i
  | 0, _ => rfl
  | n + 1, h => by
    have ih := cells_stay p b c r i n (fun m hm => h m (Nat.lt_succ_of_lt hm))
    have e : run p (b * (n + 1)) c = run p b (run p (b * n) c) := run_add p (b * n) b c
    rw [e, ih]
    exact run_cell p b (run p (b * n) c) r i (h n (Nat.lt_succ_self n))

/-- The same from the start of block w. -/
theorem cells_from (p : List Ins) (b : Nat) (c : Cfg) (r i w : Nat) (n : Nat)
    (h : forall m, m < n -> i + b < ((run p (b * (w + m)) c).regs r).length) :
    cellB ((run p (b * w) c).regs r) i = cellB ((run p (b * (w + n)) c).regs r) i := by
  have q := cells_stay p b (run p (b * w) c) r i n (fun m hm => by
    have e : run p (b * m) (run p (b * w) c) = run p (b * (w + m)) c := by
      rw [<- run_add, md]
    rw [e]
    exact h m hm)
  have e2 : run p (b * n) (run p (b * w) c) = run p (b * (w + n)) c := by
    rw [<- run_add, md]
  rw [e2] at q
  exact q

end Found.Pnp673

#print axioms Found.Pnp673.md
#print axioms Found.Pnp673.cells_stay
#print axioms Found.Pnp673.cells_from
