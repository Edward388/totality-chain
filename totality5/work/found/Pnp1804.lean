/-
  T330 piece 1804. found/Pnp1804 -- the compared source range from the goal check (route (a)-2,
  PNP_MAP note 91 progress 461, completeness step H9d1e12b): the goal check of block j + 1 compares the
  window reads rdC of the n cells from the segment bottom lowS with the claimed source cells from offset
  k (the hypothesis hsrc of goal_qc, Pnp1554). On the true skeleton and true predecessor values these
  reads are the cells of the register before the block (rdC_low, Pnp1258), which the block keeps below
  its window bottom beta (below_keep, Pnp1687; a cell of bot is the cell of the whole register,
  cell_bot). So the compared range of the source cells holds the true cells of the register after the
  block (src_true): the lower-cell hypothesis h1 of okOC_src (Pnp1803).

  cell_bot, len_bot, src_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1803
import found.Pnp1258
import found.Pnp1659

namespace Found.Pnp1804

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp671 (top bot top_bot)
open Found.Pnp672 (cellB cell_app)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp741 (prH)
open Found.Pnp743 (Val rdC)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp1251 (lowS)
open Found.Pnp1254 (skT)
open Found.Pnp1255 (valT)

theorem cell_bot (b : Nat) (u : List Bool) (i : Nat) (h : i < (bot b u).length) : cellB u i = cellB (bot b u) i := by
  have e := cell_app (top b u) (bot b u) i h
  rw [top_bot] at e
  exact e

theorem len_bot (b : Nat) (u : List Bool) : (bot b u).length <= u.length := by
  have e : (top b u ++ bot b u).length = (top b u).length + (bot b u).length := Found.Pnp1659.len_app _ _
  rw [top_bot] at e
  rw [e]
  exact Nat.le_add_left _ _

theorem src_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz)
    (c : Cfg) (k j r n kk : Nat) (hr : r < k) (L : List (Option Bool))
    (hn : lowS mw xw p b sz c r (j + 1) + n = beta mw xw p b sz c r (j + 1))
    (hsrc : forall e, e < n ->
      rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r
        (lowS mw xw p b sz c r (j + 1) + e) = nthC L (kk + e)) :
    forall e, e < n -> cellB ((St mw xw p b c (j + 1 + 1)).regs r) (lowS mw xw p b sz c r (j + 1) + e) = nthC L (kk + e) := by
  intro e he
  have hi : lowS mw xw p b sz c r (j + 1) + e < beta mw xw p b sz c r (j + 1) := by
    rw [<- hn]; exact Nat.add_lt_add_left he _
  have hlo : lowS mw xw p b sz c r (j + 1) <= lowS mw xw p b sz c r (j + 1) + e := Nat.le_add_right _ _
  have hlen : lowS mw xw p b sz c r (j + 1) + e < ((St mw xw p b c (j + 1)).regs r).length :=
    Nat.lt_of_lt_of_le hi (len_bot sz _)
  rw [Found.Pnp1687.below_keep mw xw p b sz hsz c r (j + 1) _ hi,
    <- cell_bot sz _ _ hi,
    <- Found.Pnp1258.rdC_low mw xw p b sz hsz hb c k j r _ hr hlo hi hlen]
  exact hsrc e he

end Found.Pnp1804

#print axioms Found.Pnp1804.cell_bot
#print axioms Found.Pnp1804.len_bot
#print axioms Found.Pnp1804.src_true
