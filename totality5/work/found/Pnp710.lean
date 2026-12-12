/-
  T330 piece 710. found/Pnp710 -- the top b bits of a stack are its cells from height minus b up
  (route (a)-2, step (iv): a block node is fixed by its pc, heights and window cells).

  Two stacks of the same height that agree on every cell i (counted from the bottom) with
  height <= i + b have the same top b bits (top_eq). So the block map (Pnp671.blk, which runs on the
  tops) of the configuration at the start of block j is fixed by the pc, the heights and the window
  cells; with Pnp708.cell_src each window cell is read from its source block (blk_eq).
    * cell_top, top_eq, blk_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp708

namespace Found.Pnp710

open Found.Pnp20 (Ins Cfg)
open Found.Pnp671 (top tops blk)
open Found.Pnp672 (cellB revL nthO cell_app len_revL)
open Found.Pnp699 (nth_hi)

/-- The top bit of x :: u is the cell at height |u|. -/
theorem cell_top (x : Bool) (u : List Bool) : cellB (x :: u) u.length = some x := by
  show nthO (revL u ++ [x]) u.length = some x
  have e := nth_hi (revL u) [x] 0
  rw [len_revL, Nat.add_zero] at e
  rw [e]
  rfl

/-- Stacks of the same height that agree on their top b cells have the same top b bits. -/
theorem top_eq : forall (b : Nat) (u v : List Bool), u.length = v.length ->
    (forall i, i < u.length -> u.length <= i + b -> cellB u i = cellB v i) -> top b u = top b v
  | 0, _, _, _, _ => rfl
  | _ + 1, [], [], _, _ => rfl
  | _ + 1, [], _ :: _, h, _ => Nat.noConfusion h
  | _ + 1, _ :: _, [], h, _ => Nat.noConfusion h
  | b + 1, x :: u, y :: v, h, hc => by
    have hl : u.length = v.length := Nat.succ.inj h
    have hx : some x = some y := by
      rw [<- cell_top x u, <- cell_top y v, <- hl]
      exact hc u.length (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_add_right u.length b))
    have hxy : x = y := Option.some.inj hx
    show x :: top b u = y :: top b v
    rw [hxy, top_eq b u v hl (fun i hi hb => by
      have q := hc i (Nat.lt_succ_of_lt hi) (Nat.succ_le_succ hb)
      have q1 : cellB ([x] ++ u) i = cellB u i := cell_app [x] u i hi
      have q2 : cellB ([y] ++ v) i = cellB v i := cell_app [y] v i (by rw [<- hl]; exact hi)
      rw [<- q1, <- q2]
      exact q)]

/-- The block map is fixed by the pc and the top b cells of every register (pointwise). -/
theorem blk_eq (p : List Ins) (b : Nat) (c d : Cfg) (hpc : c.pc = d.pc)
    (hl : forall r, (c.regs r).length = (d.regs r).length)
    (hc : forall r i, i < (c.regs r).length -> (c.regs r).length <= i + b -> cellB (c.regs r) i = cellB (d.regs r) i) :
    Found.Pnp20.Eqv (blk p b c) (blk p b d) :=
  Found.Pnp20.run_eqv p b (tops b c) (tops b d)
    ⟨hpc, fun r => top_eq b (c.regs r) (d.regs r) (hl r) (hc r)⟩

end Found.Pnp710

#print axioms Found.Pnp710.cell_top
#print axioms Found.Pnp710.top_eq
#print axioms Found.Pnp710.blk_eq
