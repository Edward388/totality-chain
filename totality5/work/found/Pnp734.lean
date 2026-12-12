/-
  T330 piece 734. found/Pnp734 -- the low cells of a node read off the previous toucher's value
  (route (a)-2, step (iv): the local rule reads predecessor values, not whole stacks).

  For block w, register r and a cell i with lowS w <= i < beta_w (the part of the segment
  s = segI beta_w below the window), let w' be the last block before w that touched s. Then i lies
  in the range of the value of w' (i = lowS w' + e with lowS w' + e < endH w') and the cell after w
  is entry e of nodeV w' (rd_low). The range bound holds because the cell exists after w (it lies
  below beta_w), and cells of s are not rewritten between w' and w.
    * nthO_none, nthO_some, bot_le, cell_some, rd_low.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp732
import found.Pnp704

namespace Found.Pnp734

open Found.Pnp20 (Ins Cfg)
open Found.Pnp671 (bot top top_bot)
open Found.Pnp672 (cellB nthO revL len_revL)
open Found.Pnp692 (lastB)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS seg_after)
open Found.Pnp704 (out_lo)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp714 (beta)
open Found.Pnp731 (nthC)
open Found.Pnp732 (lowS endH nodeV nodeV_read cover_lo le_ex2)

theorem nthO_none : forall (l : List Bool) (i : Nat), l.length <= i -> nthO l i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, i + 1, h => nthO_none l i (Nat.le_of_succ_le_succ h)

theorem nthO_some : forall (l : List Bool) (i : Nat), i < l.length -> Exists fun x => nthO l i = some x
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: l, i + 1, h => nthO_some l i (Nat.lt_of_succ_lt_succ h)

theorem bot_le (b : Nat) (u : List Bool) : (bot b u).length <= u.length := by
  have e := congrArg List.length (top_bot b u)
  rw [Found.Pnp668.len_app] at e
  rw [<- e]
  exact Nat.le_add_left _ _

/-- A cell that exists lies below the height. -/
theorem cell_some (u : List Bool) (i : Nat) (x : Bool) (h : cellB u i = some x) : i < u.length := by
  cases Nat.lt_or_ge i u.length with
  | inl hl => exact hl
  | inr hg =>
    have q : cellB u i = none := nthO_none (revL u) i (by rw [len_revL]; exact hg)
    rw [q] at h
    cases h

/-- A low cell of a node is an entry of the previous toucher's value. -/
theorem rd_low (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (r w w' i : Nat)
    (hlo : lowS p b c r w <= i) (hi : i < beta p b c r w)
    (hw : lastB (touchS p b c r (segI b (beta p b c r w))) w = some w') :
    Exists fun e => lowS p b c r w' + e = i /\
      cellB ((St p b c (w + 1)).regs r) i = nthC (nodeV p b c r w') e := by
  have sp := segI_spec b hb (beta p b c r w)
  have his : i < segI b (beta p b c r w) * b + b := Nat.lt_trans hi sp.2
  have e1 := out_lo p b c r _ w w' i his hi hw
  have cl := cover_lo p b hb c r _ w w' hw
  obtain ⟨e, he⟩ := le_ex2 (lowS p b c r w') i (Nat.le_trans cl hlo)
  refine ⟨e, he.symm, ?_⟩
  have hlen : i < ((St p b c w).regs r).length := Nat.lt_of_lt_of_le hi (bot_le b _)
  obtain ⟨x, hx⟩ := nthO_some (revL ((St p b c w).regs r)) i (by rw [len_revL]; exact hlen)
  have e2 := seg_after p b c r _ w w' hw i his
  have hx' : cellB ((St p b c (w' + 1)).regs r) i = some x := by rw [e2]; exact hx
  have hend : lowS p b c r w' + e < endH p b c r w' := by
    rw [<- he]; exact cell_some _ i x hx'
  rw [e1, nodeV_read p b c r w' e hend, he]

end Found.Pnp734

#print axioms Found.Pnp734.nthO_none
#print axioms Found.Pnp734.nthO_some
#print axioms Found.Pnp734.bot_le
#print axioms Found.Pnp734.cell_some
#print axioms Found.Pnp734.rd_low
