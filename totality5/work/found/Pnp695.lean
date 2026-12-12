/-
  T330 piece 695. found/Pnp695 -- one predecessor per stack in the PPST block graph (route (a)-2,
  step (iii), without segments).

  Fix a height h (in use: the height of register r at the start of block j). Block m goes low for h
  when it starts lower than h + b (lowB). If w = lastB (lowB) j, every cell below h at the start of
  block j is the cell after block w (low_last); if no earlier block went low, it is the initial cell
  (low_init). Taking h the start height of block j, the whole stack of register r that block j can
  read comes from one earlier block, so the block graph has in-degree at most 1 + k and needs no
  division into segments.
    * lowB; low_away, low_last, low_init.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp693

namespace Found.Pnp695

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp672 (cellB)
open Found.Pnp673 (cells_stay cells_from)
open Found.Pnp692 (lastB lastB_some lastB_gap lastB_none)
open Found.Pnp693 (le_ex')

/-- Block m (started from c) goes lower than h + b on register r. -/
def lowB (p : List Ins) (b h r : Nat) (c : Cfg) (m : Nat) : Bool :=
  !(Nat.ble (h + b) ((run p (b * m) c).regs r).length)

/-- A block that does not go low keeps every cell below h. -/
theorem low_away (p : List Ins) (b h r : Nat) (c : Cfg) (m : Nat) (hm : lowB p b h r c m = false)
    (i : Nat) (hi : i < h) : i + b < ((run p (b * m) c).regs r).length := by
  have q : Nat.ble (h + b) ((run p (b * m) c).regs r).length = true := by
    revert hm
    show (!(Nat.ble (h + b) ((run p (b * m) c).regs r).length)) = false -> _
    cases Nat.ble (h + b) ((run p (b * m) c).regs r).length with
    | true => exact fun _ => rfl
    | false => exact fun e => Bool.noConfusion e
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hi b) (Found.Pnp677.ble_le _ _ q)

/-- The cells below h at the start of block j are those after the last block that went low. -/
theorem low_last (p : List Ins) (b h r : Nat) (c : Cfg) (j w : Nat) (hw : lastB (lowB p b h r c) j = some w)
    (i : Nat) (hi : i < h) :
    cellB ((run p (b * (w + 1)) c).regs r) i = cellB ((run p (b * j) c).regs r) i := by
  obtain ⟨n, hn⟩ := le_ex' (w + 1) j (lastB_some _ j w hw).1
  rw [hn]
  exact cells_from p b c r i (w + 1) n (fun m hm => low_away p b h r c (w + 1 + m)
    (lastB_gap _ j w hw (w + 1 + m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) (Nat.le_add_right _ _))
      (by rw [hn]; exact Nat.add_lt_add_left hm _)) i hi)

/-- If no earlier block went low, the cells below h at the start of block j are the initial ones. -/
theorem low_init (p : List Ins) (b h r : Nat) (c : Cfg) (j : Nat) (hn : lastB (lowB p b h r c) j = none)
    (i : Nat) (hi : i < h) :
    cellB (c.regs r) i = cellB ((run p (b * j) c).regs r) i :=
  cells_stay p b c r i j (fun m hm => low_away p b h r c m (lastB_none _ j hn m hm) i hi)

end Found.Pnp695

#print axioms Found.Pnp695.low_away
#print axioms Found.Pnp695.low_last
#print axioms Found.Pnp695.low_init
