/-
  T330 piece 1668. found/Pnp1668 -- the source of a window segment starts at most one segment below
  the window (route (a)-2, PNP_MAP note 91 progress 317, completeness step H6a): each step of the
  short-read machine pushes at most one bit (step_len), so a block of b steps grows a register by at
  most b (run_len, blk_len). The window bottom beta = |bot sz u| satisfies beta <= |u| <= beta + sz,
  with equality |u| = beta + sz when beta > 0 (bot_le, bot_add, bot_pos). src_low: if w' is the last
  block before w that touched a segment s at or above the segment hi of the window bottom of w, then
  hi * sz <= beta_w' + sz (with b <= sz). So the source of the first window segment has segment index
  hi - 1 or hi, and that of the next segment hi - 1, hi or hi + 1: the three ways of the second skip
  check (Pnp1667) and the two of the first.

  bot_le, bot_add, bot_pos, step_len, run_len, blk_len, ble_t, src_low.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1245
import found.Pnp1249
import found.Pnp1279

namespace Found.Pnp1668

set_option autoImplicit false

open Found.Pnp20 (Cfg upd)
open Found.Pnp774 (IIns inthI)
open Found.Pnp1237 (istepW irunW outW)
open Found.Pnp671 (bot)
open Found.Pnp692 (lastB lastB_some lastB_gap)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp1244 (St st_succ)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)

theorem bot_le : forall (b : Nat) (u : List Bool), (bot b u).length <= u.length
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | b + 1, _ :: u => Nat.le_succ_of_le (bot_le b u)

theorem bot_add : forall (b : Nat) (u : List Bool), u.length <= (bot b u).length + b
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.zero_le _
  | b + 1, _ :: u => Nat.succ_le_succ (bot_add b u)

theorem bot_pos : forall (b : Nat) (u : List Bool), 0 < (bot b u).length -> (bot b u).length + b = u.length
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.lt_irrefl 0)
  | b + 1, _ :: u, h => congrArg Nat.succ (bot_pos b u h)

theorem upd_len (x : Nat -> List Bool) (r' r : Nat) (v : List Bool) (hv : v.length <= (x r').length + 1) :
    (upd x r' v r).length <= (x r).length + 1 := by
  cases h : Nat.beq r r' with
  | true =>
    rw [Found.Pnp1279.eq_of_beq r r' h, Found.Pnp20.upd_same]; exact hv
  | false => rw [Found.Pnp20.upd_other x r' r v h]; exact Nat.le_succ _

theorem step_len (m : Nat) (xs : List (List Bool)) (p : List IIns) (c : Cfg) (r : Nat) :
    ((istepW m xs p c).regs r).length <= (c.regs r).length + 1 := by
  show ((Found.Pnp1237.iexecW m xs c (inthI p c.pc)).regs r).length <= _
  cases inthI p c.pc with
  | none => exact Nat.le_succ _
  | some ins =>
    cases ins with
    | base i =>
      cases i with
      | push r' b => exact upd_len c.regs r' r (b :: c.regs r') (Nat.le_refl _)
      | pop r' e z o =>
        show ((Found.Pnp20.popTo c r' e z o (c.regs r')).regs r).length <= _
        cases h : c.regs r' with
        | nil => exact Nat.le_succ _
        | cons x t =>
          have hv : t.length <= (c.regs r').length + 1 := by
            rw [h]; exact Nat.le_succ_of_le (Nat.le_succ _)
          cases x with
          | false => exact upd_len c.regs r' r t hv
          | true => exact upd_len c.regs r' r t hv
      | jmp l => exact Nat.le_succ _
    | rdx k i e z o =>
      show ((match outW m xs c.regs k i with
        | none => Cfg.mk e c.regs
        | some false => Cfg.mk z c.regs
        | some true => Cfg.mk o c.regs).regs r).length <= _
      cases outW m xs c.regs k i with
      | none => exact Nat.le_succ _
      | some v => cases v with
        | false => exact Nat.le_succ _
        | true => exact Nat.le_succ _

theorem run_len (m : Nat) (xs : List (List Bool)) (p : List IIns) (r : Nat) :
    forall (n : Nat) (c : Cfg), ((irunW m xs p n c).regs r).length <= (c.regs r).length + n
  | 0, _ => Nat.le_refl _
  | n + 1, c => by
    show ((irunW m xs p n (istepW m xs p c)).regs r).length <= _
    have a := run_len m xs p r n (istepW m xs p c)
    have b := step_len m xs p c r
    have e : (c.regs r).length + 1 + n = (c.regs r).length + (n + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 n]
    exact Nat.le_trans a (Nat.le_trans (Nat.add_le_add_right b n) (Nat.le_of_eq e))

theorem blk_len (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (r w : Nat) :
    ((St mw xw p b c (w + 1)).regs r).length <= ((St mw xw p b c w).regs r).length + b := by
  rw [st_succ]; exact run_len mw xw p r b _

theorem ble_t (a b : Nat) (h : (!(Nat.ble a b)) = false) : a <= b := by
  cases e : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true e
  | false => rw [e] at h; exact Bool.noConfusion h

/-- The last toucher of a segment at or above the window starts at most one segment below. -/
theorem src_low (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r s w w' : Nat)
    (hb : b <= sz) (h1 : 1 <= sz) (hw : lastB (touchS mw xw p b sz c r s) w = some w')
    (hs : segI sz (beta mw xw p b sz c r w) * sz <= s * sz) :
    segI sz (beta mw xw p b sz c r w) * sz <= beta mw xw p b sz c r w' + sz := by
  cases Nat.lt_or_ge (beta mw xw p b sz c r w' + sz) (segI sz (beta mw xw p b sz c r w) * sz) with
  | inr h => exact h
  | inl hlt =>
    exfalso
    have H' : ((St mw xw p b c w').regs r).length <= beta mw xw p b sz c r w' + sz := bot_add sz _
    have H1 : ((St mw xw p b c (w' + 1)).regs r).length <
        segI sz (beta mw xw p b sz c r w) * sz + sz :=
      Nat.lt_of_le_of_lt (blk_len mw xw p b c r w')
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_le_of_lt H' hlt) b) (Nat.add_le_add_left hb _))
    have ww := (lastB_some _ w w' hw).1
    cases Nat.lt_or_ge (w' + 1) w with
    | inl hl =>
      have g := lastB_gap _ w w' hw (w' + 1) (Nat.lt_succ_self w') hl
      have t : s * sz + sz <= beta mw xw p b sz c r (w' + 1) := ble_t _ _ g
      have t2 : beta mw xw p b sz c r (w' + 1) <= ((St mw xw p b c (w' + 1)).regs r).length := bot_le sz _
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right hs sz) (Nat.le_trans t t2)) H1)
    | inr hr =>
      have e : w = w' + 1 := Nat.le_antisymm hr ww
      rw [<- e] at H1
      have sp := segI_spec sz h1 (beta mw xw p b sz c r w)
      cases Nat.eq_zero_or_pos (beta mw xw p b sz c r w) with
      | inl z =>
        have z0 : segI sz 0 * sz = 0 := by rw [show segI sz 0 = 0 from rfl, Nat.zero_mul]
        rw [z, z0] at hlt
        exact Nat.not_lt_zero _ hlt
      | inr pos =>
        have q := bot_pos sz ((St mw xw p b c w).regs r) pos
        have q' : beta mw xw p b sz c r w + sz < segI sz (beta mw xw p b sz c r w) * sz + sz := by
          show (bot sz ((St mw xw p b c w).regs r)).length + sz < _
          rw [q]; exact H1
        exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt sp.1 (Nat.lt_of_add_lt_add_right q'))

end Found.Pnp1668

#print axioms Found.Pnp1668.bot_le
#print axioms Found.Pnp1668.bot_add
#print axioms Found.Pnp1668.bot_pos
#print axioms Found.Pnp1668.upd_len
#print axioms Found.Pnp1668.step_len
#print axioms Found.Pnp1668.run_len
#print axioms Found.Pnp1668.blk_len
#print axioms Found.Pnp1668.ble_t
#print axioms Found.Pnp1668.src_low
