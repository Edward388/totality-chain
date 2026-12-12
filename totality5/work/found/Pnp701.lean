/-
  T330 piece 701. found/Pnp701 -- every cell at the start of a block comes from the block map of the
  last block that touched it (route (a)-2, step (iii) exactly, cell by cell).

  St j is the configuration at the start of block j. Block m touches cell i of register r when i is at
  least |bot b u| for its start stack u, i.e. lies in the part that its block map rewrites (touchC).
  If w is the last block before j that touched cell i, then i = |bot b u_w| + e for some e and the cell
  at the start of block j is cell e of the block map's stack of block w (cell_last); if no block
  touched it, it is the initial cell (cell_none). This is the exact dependence; Pnp695 used the start
  height as an upper bound for it.
    * St, touchC; st_succ, ble_false, cell_keep, cell_last, cell_none.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp699

namespace Found.Pnp701

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp671 (bot blk blocks_run)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB lastB_some lastB_gap lastB_none)
open Found.Pnp693 (le_ex')
open Found.Pnp699 (cell_end_hi cell_end_lo)

/-- The configuration at the start of block j. -/
def St (p : List Ins) (b : Nat) (c : Cfg) (j : Nat) : Cfg := run p (b * j) c

/-- Block m rewrites cell i of register r. -/
def touchC (p : List Ins) (b : Nat) (c : Cfg) (r i m : Nat) : Bool :=
  Nat.ble (bot b ((St p b c m).regs r)).length i

theorem st_succ (p : List Ins) (b : Nat) (c : Cfg) (m : Nat) : St p b c (m + 1) = run p b (St p b c m) :=
  blocks_run p b m c

theorem ble_false : forall a b : Nat, Nat.ble a b = false -> b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false a b h)

/-- Blocks that do not touch cell i keep it. -/
theorem cell_keep (p : List Ins) (b : Nat) (c : Cfg) (r i w : Nat) : forall n : Nat,
    (forall m, m < n -> touchC p b c r i (w + m) = false) ->
    cellB ((St p b c w).regs r) i = cellB ((St p b c (w + n)).regs r) i
  | 0, _ => rfl
  | n + 1, h => by
    rw [cell_keep p b c r i w n (fun m hm => h m (Nat.lt_succ_of_lt hm))]
    show cellB ((St p b c (w + n)).regs r) i = cellB ((St p b c (w + n + 1)).regs r) i
    rw [st_succ, cell_end_lo p b _ r i (ble_false _ _ (h n (Nat.lt_succ_self n)))]

/-- The cell at the start of block j is a block-map cell of the last block that touched it. -/
theorem cell_last (p : List Ins) (b : Nat) (c : Cfg) (r i j w : Nat) (hw : lastB (touchC p b c r i) j = some w) :
    Exists fun e => i = (bot b ((St p b c w).regs r)).length + e /\
      cellB ((St p b c j).regs r) i = cellB ((blk p b (St p b c w)).regs r) e := by
  have hs := lastB_some _ j w hw
  obtain ⟨e, he⟩ := le_ex' _ i (Found.Pnp677.ble_le _ _ hs.2)
  refine ⟨e, he, ?_⟩
  obtain ⟨n, hn⟩ := le_ex' (w + 1) j hs.1
  have k1 := cell_keep p b c r i (w + 1) n (fun m hm => lastB_gap _ j w hw (w + 1 + m)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) (Nat.le_add_right _ _)) (by rw [hn]; exact Nat.add_lt_add_left hm _))
  rw [hn, <- k1, st_succ, he]
  exact cell_end_hi p b _ r e

/-- A cell that no earlier block touched is the initial cell. -/
theorem cell_none (p : List Ins) (b : Nat) (c : Cfg) (r i j : Nat) (hn : lastB (touchC p b c r i) j = none) :
    cellB ((St p b c j).regs r) i = cellB (c.regs r) i := by
  have k := cell_keep p b c r i 0 j (fun m hm => by rw [Nat.zero_add]; exact lastB_none _ j hn m hm)
  rw [Nat.zero_add] at k
  exact k.symm

end Found.Pnp701

#print axioms Found.Pnp701.st_succ
#print axioms Found.Pnp701.ble_false
#print axioms Found.Pnp701.cell_keep
#print axioms Found.Pnp701.cell_last
#print axioms Found.Pnp701.cell_none
