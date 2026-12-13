/-
  T330 piece 1255. found/Pnp1255 -- (Pnp743 for the short-read machine of Pnp1237) a cell at the start of a block read off the guessed skeleton and
  the predecessor values (route (a)-2, step (iv): the input side of the local rule).

  A node value is the pc after the block and, for each register r < k, the list of cells nodeV
  (Pnp732); valT is the true value. rdC reads cell i of register r at the start of block w from a
  skeleton H and the values of the predecessors prH H w (Pnp741): it takes the window segment x
  (0 or 1) of i, the last toucher of that segment read off H, and entry i - lowS of that
  toucher's list, or the initial cell if there is none. On the true skeleton and the true values,
  every window cell (beta <= i < beta + b, below the height) is read correctly (rdC_ok).
    * Val, nthLL, gLL, valT, v0, rdC; gLL_len, nthLL_app_l, nthLL_app_r, nthLL_gLL, prH_len,
      seg_x, rdC_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp741
import found.Pnp1253
import found.Pnp56
import found.Pnp743
import found.Pnp1254

namespace Found.Pnp1255

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp743 (Val nthLL gLL gLL_len nthLL_app_l nthLL_app_r nthLL_gLL v0 rdC prH_len seg_x)

open Found.Pnp20 (Cfg)
open Found.Pnp671 (top)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (win_seg segI_eq)
open Found.Pnp1249 (beta)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp1251 (lowS)
open Found.Pnp1251 (nodeV)
open Found.Pnp732 (add_sub_l)
open Found.Pnp1253 (rd_seg)
open Found.Pnp1253 (rd_seg0)
open Found.Pnp740 (nthP)
open Found.Pnp740 (skL)
open Found.Pnp1254 (skT)
open Found.Pnp740 (nthP_skL)
open Found.Pnp740 (touchH)
open Found.Pnp1254 (lastH_true)
open Found.Pnp741 (dflt segT prR prH nthN nthA prR_len nth_prH nth_look bnd)

/-- The true value of block w. -/
def valT (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k w : Nat) : Val :=
  ((St mw xw p b c (w + 1)).pc, gLL (fun r => nodeV mw xw p b sz c r w) k)

/-- On the true skeleton and values, rdC reads the window cells correctly. -/
theorem rdC_ok (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k j r i : Nat) (hr : r < k)
    (h1 : beta mw xw p b sz c r (j + 1) <= i) (h2 : i < beta mw xw p b sz c r (j + 1) + sz)
    (hlen : i < ((St mw xw p b c (j + 1)).regs r).length) :
    rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r i =
      cellB ((St mw xw p b c (j + 1)).regs r) i := by
  have hn : forall w, nthP (skT mw xw p b sz c k w) r = (beta mw xw p b sz c r w, (top sz ((St mw xw p b c w).regs r)).length) :=
    fun w => nthP_skL _ k r hr
  obtain ⟨x, hx, hs, hm⟩ := seg_x sz hb _ i h1 h2
  have sp := segI_spec sz hb i
  rw [hs] at sp
  unfold rdC
  rw [hn (j + 1)]
  rw [hm, lastH_true mw xw p b sz c k r _ (j + 1) hr]
  cases hl : lastB (touchS mw xw p b sz c r (segI sz (beta mw xw p b sz c r (j + 1)) + x)) (j + 1) with
  | none => exact (rd_seg0 mw xw p b sz hsz c r _ (j + 1) i sp.2 hl).symm
  | some w' =>
    show nthC (nthLL (nthA v0 (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (r + r + x + 1)).2 r)
      (i - segI sz (nthP (skT mw xw p b sz c k w') r).1 * sz) = _
    have hi : r + r + x + 1 < (prH sz k (skT mw xw p b sz c k) (j + 1)).length := by
      rw [prH_len]; exact Nat.succ_lt_succ (bnd r k x hr hx)
    rw [nth_look v0 (valT mw xw p b sz c k) _ _ hi, nth_prH sz k _ j r x hr hx, hn w']
    have e1 : segT sz (skT mw xw p b sz c k) r x (j + 1) j = w' := by
      show dflt (lastB (touchH sz (skT mw xw p b sz c k) r (segI sz (nthP (skT mw xw p b sz c k (j + 1)) r).1 + x)) (j + 1)) j = w'
      rw [hn (j + 1), lastH_true mw xw p b sz c k r _ (j + 1) hr, hl]
      rfl
    rw [e1]
    show nthC (nthLL (gLL (fun r => nodeV mw xw p b sz c r w') k) r) (i - segI sz (beta mw xw p b sz c r w') * sz) = _
    rw [nthLL_gLL _ k r hr]
    obtain ⟨e, he, hc⟩ := rd_seg mw xw p b sz hsz hb c r _ (j + 1) w' i sp.1 sp.2 hlen hl
    rw [hc, <- he]
    show nthC (nodeV mw xw p b sz c r w') (lowS mw xw p b sz c r w' + e - lowS mw xw p b sz c r w') = _
    rw [add_sub_l]

end Found.Pnp1255

#print axioms Found.Pnp1255.rdC_ok
