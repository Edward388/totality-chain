/-
  T330 piece 1242. found/Pnp1242 -- (Pnp696 for the short-read machine of Pnp1237) the stack at the start of a block is a suffix of the stack after
  its predecessor (route (a)-2, step (iii): what an edge of the PPST block graph carries).

  Stacks are lists with the top first and cellB counts from the bottom (Pnp672). If a stack u is at
  least as long as v and agrees with v on every cell of v, then u = D ++ v for some D (suffix_cells).
  With Pnp695: let h be the height of register r at the start of block j and w the last earlier block
  that went lower than h + b. Then the stack at the start of block j is a suffix of the stack after
  block w (pred_suffix), or of the initial stack if there is no such block (init_suffix). So block j
  reads, on each stack, only bits that block w wrote or that were there at the start.
    * rev_rev, nth_ext, cell_ext, cons_cell, suffix_cells, low_len, pred_suffix, init_suffix.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1241

namespace Found.Pnp1242

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp696 (rev_rev nth_ext cell_ext nth_none cell_none cons_cell suffix_cells)

open Found.Pnp20 (Cfg)
open Found.Pnp668 (app_assoc')
open Found.Pnp672 (revL nthO cellB len_revL rev_app app_nil cell_app)
open Found.Pnp692 (lastB lastB_some lastB_gap lastB_none)
open Found.Pnp693 (le_ex')
open Found.Pnp1241 (lowB)
open Found.Pnp1241 (low_last)
open Found.Pnp1241 (low_init)

/-- A block that does not go low starts at least h + b high. -/
theorem low_len (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b h r : Nat) (c : Cfg) (m : Nat) (hm : lowB mw xw p b h r c m = false) :
    h <= ((irunW mw xw p (b * m) c).regs r).length := by
  have q : Nat.ble (h + b) ((irunW mw xw p (b * m) c).regs r).length = true := by
    revert hm
    show (!(Nat.ble (h + b) ((irunW mw xw p (b * m) c).regs r).length)) = false -> _
    cases Nat.ble (h + b) ((irunW mw xw p (b * m) c).regs r).length with
    | true => exact fun _ => rfl
    | false => exact fun e => Bool.noConfusion e
  exact Nat.le_trans (Nat.le_add_right h b) (Found.Pnp677.ble_le _ _ q)

/-- The stack at the start of block j ends the stack after its predecessor w. -/
theorem pred_suffix (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b r : Nat) (c : Cfg) (j w : Nat)
    (hw : lastB (lowB mw xw p b ((irunW mw xw p (b * j) c).regs r).length r c) j = some w) :
    Exists fun D => (irunW mw xw p (b * (w + 1)) c).regs r = D ++ (irunW mw xw p (b * j) c).regs r := by
  apply suffix_cells
  · obtain ⟨n, hn⟩ := le_ex' (w + 1) j (lastB_some _ j w hw).1
    cases n with
    | zero => rw [hn]; exact Nat.le_refl _
    | succ n =>
      apply low_len mw xw p b _ r c (w + 1)
      exact lastB_gap _ j w hw (w + 1) (Nat.lt_succ_self w)
        (by rw [hn]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (w + 1)) (Nat.succ_le_succ (Nat.le_add_right _ _)))
  · intro i hi
    exact low_last mw xw p b _ r c j w hw i hi

/-- With no earlier low block, the stack at the start of block j ends the initial stack. -/
theorem init_suffix (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b r : Nat) (c : Cfg) (j : Nat)
    (hn : lastB (lowB mw xw p b ((irunW mw xw p (b * j) c).regs r).length r c) j = none) :
    Exists fun D => c.regs r = D ++ (irunW mw xw p (b * j) c).regs r := by
  apply suffix_cells
  · cases j with
    | zero => exact Nat.le_refl _
    | succ j =>
      have q := low_len mw xw p b _ r c 0 (lastB_none _ (j + 1) hn 0 (Nat.succ_pos j))
      rw [Nat.mul_zero] at q
      exact q
  · intro i hi
    exact low_init mw xw p b _ r c j hn i hi

end Found.Pnp1242

#print axioms Found.Pnp1242.low_len
#print axioms Found.Pnp1242.pred_suffix
#print axioms Found.Pnp1242.init_suffix
