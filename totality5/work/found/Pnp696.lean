/-
  T330 piece 696. found/Pnp696 -- the stack at the start of a block is a suffix of the stack after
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
import found.Pnp695

namespace Found.Pnp696

open Found.Pnp20 (Ins Cfg run)
open Found.Pnp668 (app_assoc')
open Found.Pnp672 (revL nthO cellB len_revL rev_app app_nil cell_app)
open Found.Pnp692 (lastB lastB_some lastB_gap lastB_none)
open Found.Pnp693 (le_ex')
open Found.Pnp695 (lowB low_last low_init)

theorem rev_rev : forall u : List Bool, revL (revL u) = u
  | [] => rfl
  | x :: u => by
    show revL (revL u ++ [x]) = x :: u
    rw [rev_app, rev_rev u]
    rfl

theorem nth_ext : forall A B : List Bool, (forall i, nthO A i = nthO B i) -> A = B
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h 0
  | _ :: _, [], h => nomatch h 0
  | x :: A, y :: B, h => by
    have e : x = y := Option.some.inj (h 0)
    rw [e, nth_ext A B (fun i => h (i + 1))]

theorem cell_ext (u v : List Bool) (h : forall i, cellB u i = cellB v i) : u = v := by
  rw [<- rev_rev u, <- rev_rev v, nth_ext (revL u) (revL v) h]

theorem nth_none : forall (A : List Bool) (i : Nat), A.length <= i -> nthO A i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: A, i + 1, h => nth_none A i (Nat.le_of_succ_le_succ h)

theorem cell_none (u : List Bool) (i : Nat) (h : u.length <= i) : cellB u i = none :=
  nth_none (revL u) i (by rw [len_revL]; exact h)

theorem cons_cell (x : Bool) (u : List Bool) (i : Nat) (h : i < u.length) : cellB (x :: u) i = cellB u i :=
  cell_app [x] u i h

/-- A longer stack that agrees on all cells of v ends with v. -/
theorem suffix_cells (v : List Bool) : forall u : List Bool, v.length <= u.length ->
    (forall i, i < v.length -> cellB u i = cellB v i) -> Exists fun D => u = D ++ v
  | [], hl, h => by
    have e : v = [] := match v, hl with
      | [], _ => rfl
    rw [e]; exact ⟨[], rfl⟩
  | x :: u, hl, h => by
    cases Nat.lt_or_ge v.length (u.length + 1) with
    | inl hlt =>
      have hl' : v.length <= u.length := Nat.le_of_lt_succ hlt
      obtain ⟨D, hD⟩ := suffix_cells v u hl' (fun i hi => by
        rw [<- cons_cell x u i (Nat.lt_of_lt_of_le hi hl')]; exact h i hi)
      exact ⟨x :: D, by rw [hD]; rfl⟩
    | inr hge =>
      have hle : (x :: u).length = v.length := Nat.le_antisymm hge hl
      refine ⟨[], cell_ext (x :: u) v (fun i => ?_)⟩
      cases Nat.lt_or_ge i v.length with
      | inl hi => exact h i hi
      | inr hi => rw [cell_none _ i (by rw [hle]; exact hi), cell_none v i hi]

/-- A block that does not go low starts at least h + b high. -/
theorem low_len (p : List Ins) (b h r : Nat) (c : Cfg) (m : Nat) (hm : lowB p b h r c m = false) :
    h <= ((run p (b * m) c).regs r).length := by
  have q : Nat.ble (h + b) ((run p (b * m) c).regs r).length = true := by
    revert hm
    show (!(Nat.ble (h + b) ((run p (b * m) c).regs r).length)) = false -> _
    cases Nat.ble (h + b) ((run p (b * m) c).regs r).length with
    | true => exact fun _ => rfl
    | false => exact fun e => Bool.noConfusion e
  exact Nat.le_trans (Nat.le_add_right h b) (Found.Pnp677.ble_le _ _ q)

/-- The stack at the start of block j ends the stack after its predecessor w. -/
theorem pred_suffix (p : List Ins) (b r : Nat) (c : Cfg) (j w : Nat)
    (hw : lastB (lowB p b ((run p (b * j) c).regs r).length r c) j = some w) :
    Exists fun D => (run p (b * (w + 1)) c).regs r = D ++ (run p (b * j) c).regs r := by
  apply suffix_cells
  · obtain ⟨n, hn⟩ := le_ex' (w + 1) j (lastB_some _ j w hw).1
    cases n with
    | zero => rw [hn]; exact Nat.le_refl _
    | succ n =>
      apply low_len p b _ r c (w + 1)
      exact lastB_gap _ j w hw (w + 1) (Nat.lt_succ_self w)
        (by rw [hn]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (w + 1)) (Nat.succ_le_succ (Nat.le_add_right _ _)))
  · intro i hi
    exact low_last p b _ r c j w hw i hi

/-- With no earlier low block, the stack at the start of block j ends the initial stack. -/
theorem init_suffix (p : List Ins) (b r : Nat) (c : Cfg) (j : Nat)
    (hn : lastB (lowB p b ((run p (b * j) c).regs r).length r c) j = none) :
    Exists fun D => c.regs r = D ++ (run p (b * j) c).regs r := by
  apply suffix_cells
  · cases j with
    | zero => exact Nat.le_refl _
    | succ j =>
      have q := low_len p b _ r c 0 (lastB_none _ (j + 1) hn 0 (Nat.succ_pos j))
      rw [Nat.mul_zero] at q
      exact q
  · intro i hi
    exact low_init p b _ r c j hn i hi

end Found.Pnp696

#print axioms Found.Pnp696.rev_rev
#print axioms Found.Pnp696.nth_ext
#print axioms Found.Pnp696.cell_ext
#print axioms Found.Pnp696.nth_none
#print axioms Found.Pnp696.cell_none
#print axioms Found.Pnp696.cons_cell
#print axioms Found.Pnp696.suffix_cells
#print axioms Found.Pnp696.low_len
#print axioms Found.Pnp696.pred_suffix
#print axioms Found.Pnp696.init_suffix
