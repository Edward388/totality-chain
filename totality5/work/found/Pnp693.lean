/-
  T330 piece 693. found/Pnp693 -- a segment at the start of block j is the segment after the last
  block that touched it (route (a)-2, step (iii): the edges of the PPST block graph on a stack
  machine).

  Block i touches segment s of register r when it starts lower than s * b + 2 * b (touch); otherwise it
  stays away (Pnp674.Away). If w = lastB (touch) j (Pnp692), every cell of segment s at the start of
  block j equals the cell at the end of block w (seg_last); if no earlier block touched it, the cell
  is as at the start (seg_init). So the input of block j is determined by the outputs of block j - 1
  and, for each stack and each segment it reads, of one earlier block.
    * touch; le_ex', away_of, e3, seg_last, seg_init.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp674
import found.Pnp692
import found.Pnp677

namespace Found.Pnp693

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp672 (cellB)
open Found.Pnp673 (cells_stay)
open Found.Pnp674 (Away seg_from)
open Found.Pnp692 (lastB lastB_some lastB_gap lastB_none)

/-- Block i (started from c) touches segment s of register r. -/
def touch (p : List Ins) (b s r : Nat) (c : Cfg) (i : Nat) : Bool :=
  !(Nat.ble (s * b + b + b) ((run p (b * i) c).regs r).length)

theorem le_ex' : forall a n : Nat, a <= n -> Exists fun d => n = a + d
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | a + 1, 0, h => absurd h (Nat.not_succ_le_zero a)
  | a + 1, n + 1, h => match le_ex' a n (Nat.le_of_succ_le_succ h) with
    | ⟨d, hd⟩ => ⟨d, by rw [hd, Nat.add_assoc, Nat.add_comm d 1, <- Nat.add_assoc]⟩

theorem away_of (p : List Ins) (b s r : Nat) (c : Cfg) (i : Nat) (h : touch p b s r c i = false) :
    Away b s r (run p (b * i) c) := by
  have q : Nat.ble (s * b + b + b) ((run p (b * i) c).regs r).length = true := by
    revert h
    show (!(Nat.ble (s * b + b + b) ((run p (b * i) c).regs r).length)) = false -> _
    cases Nat.ble (s * b + b + b) ((run p (b * i) c).regs r).length with
    | true => exact fun _ => rfl
    | false => exact fun h => Bool.noConfusion h
  exact Found.Pnp677.ble_le _ _ q

theorem e3 (w m : Nat) : w + 1 + m = w + (m + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 m]

/-- The cells of segment s at the start of block j are those after the last block that touched it. -/
theorem seg_last (p : List Ins) (b s r : Nat) (c : Cfg) (j w : Nat) (hw : lastB (touch p b s r c) j = some w)
    (i : Nat) (hi : i < s * b + b) :
    cellB ((run p (b * (w + 1)) c).regs r) i = cellB ((run p (b * j) c).regs r) i := by
  have hwj := (lastB_some _ j w hw).1
  obtain ⟨n, hn⟩ := le_ex' (w + 1) j hwj
  rw [hn]
  exact seg_from p b c r s w n (fun m hm => away_of p b s r c (w + 1 + m)
    (lastB_gap _ j w hw (w + 1 + m) (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) (Nat.le_add_right _ _))
      (by rw [hn]; exact Nat.add_lt_add_left hm _))) i hi

/-- If no earlier block touched segment s, its cells at the start of block j are the initial ones. -/
theorem seg_init (p : List Ins) (b s r : Nat) (c : Cfg) (j : Nat) (hn : lastB (touch p b s r c) j = none)
    (i : Nat) (hi : i < s * b + b) :
    cellB (c.regs r) i = cellB ((run p (b * j) c).regs r) i :=
  cells_stay p b c r i j (fun m hm =>
    Found.Pnp674.away_cell b s r i _ hi (away_of p b s r c m (lastB_none _ j hn m hm)))

end Found.Pnp693

#print axioms Found.Pnp693.le_ex'
#print axioms Found.Pnp693.away_of
#print axioms Found.Pnp693.e3
#print axioms Found.Pnp693.seg_last
#print axioms Found.Pnp693.seg_init
