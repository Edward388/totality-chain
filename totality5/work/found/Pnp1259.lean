/-
  T330 piece 1259. found/Pnp1259 -- (Pnp749 for the short-read machine of Pnp1237) the output side of the local rule (route (a)-2, step (iv)).

  For register r of block w with window bottom beta (read off the skeleton) let out be the run of
  the block on the rebuilt start (Pnp746.winCfg). outC reads cell i after the block: below beta it
  is the cell before the block (rdC), from beta on it is cell i - beta of out. outL lists the cells
  from lowS = segI beta * b to beta + |out_r| (fL). On the true skeleton and values, outL is the
  true node value nodeV (outL_ok): the window cells come from the block map (Pnp704.out_hi,
  Pnp746.blk_ok), the cells below beta are unchanged by the block (Pnp699.cell_end_lo) and read by
  rdC (Pnp747.rdC_low).
    * fL, outC, outL; fL_cells, zero_sub', sub_zero_le, blt_t, blt_f, outL_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1257
import found.Pnp1258
import found.Pnp749

namespace Found.Pnp1259

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp749 (fL fL_cells zero_sub' sub_zero_le blt_t blt_f)

open Found.Pnp20 (Cfg)
open Found.Pnp1256 (ProgOK)
open Found.Pnp671 (top bot top_bot tops)
open Found.Pnp672 (cellB)
open Found.Pnp1244 (St)
open Found.Pnp1244 (st_succ)
open Found.Pnp707 (segI)
open Found.Pnp1249 (beta)
open Found.Pnp690 (look)
open Found.Pnp731 (cellsL)
open Found.Pnp1251 (lowS)
open Found.Pnp1251 (endH)
open Found.Pnp1251 (nodeV)
open Found.Pnp732 (add_sub_l)
open Found.Pnp732 (le_ex2)
open Found.Pnp734 (bot_le)
open Found.Pnp740 (nthP)
open Found.Pnp1254 (skT)
open Found.Pnp740 (nthP_skL)
open Found.Pnp741 (prH)
open Found.Pnp743 (Val)
open Found.Pnp1255 (valT)
open Found.Pnp743 (rdC)
open Found.Pnp744 (EqvK)
open Found.Pnp746 (winCfg)
open Found.Pnp1257 (blk_ok)
open Found.Pnp746 (len_tb)
open Found.Pnp1258 (rdC_low)

/-- Cell i of register r after block w, from the skeleton and predecessor values. -/
def outC (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r i : Nat) :
    Option Bool :=
  match Nat.blt i (nthP (H w) r).1 with
  | true => rdC c sz H vals w r i
  | false => cellB ((irunW mw xw p b (winCfg c sz H vals w)).regs r) (i - (nthP (H w) r).1)

/-- The node value of register r of block w, from the skeleton and predecessor values. -/
def outL (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat) :
    List (Option Bool) :=
  fL (outC mw xw p b sz c H vals w r) (segI sz (nthP (H w) r).1 * sz)
    ((nthP (H w) r).1 + ((irunW mw xw p b (winCfg c sz H vals w)).regs r).length - segI sz (nthP (H w) r).1 * sz)

/-- On the true skeleton and values, outL is the true node value. -/
theorem outL_ok (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k j r : Nat) (hr : r < k) (hok : ProgOK mw xw p k) :
    outL mw xw p b sz c (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r =
      nodeV mw xw p b sz c r (j + 1) := by
  have hn : nthP (skT mw xw p b sz c k (j + 1)) r = (beta mw xw p b sz c r (j + 1), (top sz ((St mw xw p b c (j + 1)).regs r)).length) :=
    nthP_skL _ k r hr
  have ho : (irunW mw xw p b (winCfg c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1))).regs r =
      (blkS mw xw p b sz (St mw xw p b c (j + 1))).regs r := (blk_ok mw xw p b sz hsz hb c k j hok).2 r hr
  have hS : (St mw xw p b c (j + 1 + 1)).regs r = (blkS mw xw p b sz (St mw xw p b c (j + 1))).regs r ++ bot sz ((St mw xw p b c (j + 1)).regs r) := by
    rw [st_succ]; exact (block_runS mw xw p b sz hsz (St mw xw p b c (j + 1))).2 r
  have hlen : endH mw xw p b sz c r (j + 1) = beta mw xw p b sz c r (j + 1) + ((blkS mw xw p b sz (St mw xw p b c (j + 1))).regs r).length := by
    show ((St mw xw p b c (j + 1 + 1)).regs r).length = _
    rw [hS, Found.Pnp668.len_app, Nat.add_comm]
    rfl
  unfold outL
  rw [hn, ho]
  show fL _ (lowS mw xw p b sz c r (j + 1)) (beta mw xw p b sz c r (j + 1) + ((blkS mw xw p b sz (St mw xw p b c (j + 1))).regs r).length -
    lowS mw xw p b sz c r (j + 1)) = cellsL _ (lowS mw xw p b sz c r (j + 1)) (endH mw xw p b sz c r (j + 1) - lowS mw xw p b sz c r (j + 1))
  rw [<- hlen]
  refine fL_cells _ _ _ _ (fun e he => ?_)
  have hie : lowS mw xw p b sz c r (j + 1) + e < endH mw xw p b sz c r (j + 1) := by
    obtain ⟨d, hd⟩ := le_ex2 (lowS mw xw p b sz c r (j + 1)) (endH mw xw p b sz c r (j + 1)) (by
      cases Nat.lt_or_ge (lowS mw xw p b sz c r (j + 1)) (endH mw xw p b sz c r (j + 1)) with
      | inl q => exact Nat.le_of_lt q
      | inr q =>
        have z : endH mw xw p b sz c r (j + 1) - lowS mw xw p b sz c r (j + 1) = 0 := sub_zero_le _ _ q
        rw [z] at he; exact absurd he (Nat.not_lt_zero e))
    rw [hd, add_sub_l] at he
    rw [hd]; exact Nat.add_lt_add_left he _
  show (match Nat.blt (lowS mw xw p b sz c r (j + 1) + e) (nthP (skT mw xw p b sz c k (j + 1)) r).1 with
    | true => rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r (lowS mw xw p b sz c r (j + 1) + e)
    | false => cellB ((irunW mw xw p b (winCfg c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1))).regs r)
        (lowS mw xw p b sz c r (j + 1) + e - (nthP (skT mw xw p b sz c k (j + 1)) r).1)) = _
  rw [hn, ho]
  cases Nat.lt_or_ge (lowS mw xw p b sz c r (j + 1) + e) (beta mw xw p b sz c r (j + 1)) with
  | inl hl =>
    rw [blt_t _ _ hl]
    show rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r (lowS mw xw p b sz c r (j + 1) + e) = _
    have hlen2 : lowS mw xw p b sz c r (j + 1) + e < ((St mw xw p b c (j + 1)).regs r).length :=
      Nat.lt_of_lt_of_le hl (bot_le sz _)
    rw [rdC_low mw xw p b sz hsz hb c k j r _ hr (Nat.le_add_right _ e) hl hlen2,
      show St mw xw p b c (j + 1 + 1) = irunW mw xw p b (St mw xw p b c (j + 1)) from st_succ mw xw p b c (j + 1)]
    exact (Found.Pnp1243.cell_end_lo mw xw p b sz hsz _ r _ hl).symm
  | inr hg =>
    rw [blt_f _ _ hg]
    obtain ⟨e', he'⟩ := le_ex2 (beta mw xw p b sz c r (j + 1)) (lowS mw xw p b sz c r (j + 1) + e) hg
    show cellB ((blkS mw xw p b sz (St mw xw p b c (j + 1))).regs r) (lowS mw xw p b sz c r (j + 1) + e - beta mw xw p b sz c r (j + 1)) = _
    rw [he', add_sub_l]
    exact (Found.Pnp1246.out_hi mw xw p b sz hsz c r (j + 1) e').symm

end Found.Pnp1259

#print axioms Found.Pnp1259.outL_ok
