/-
  T330 piece 1257. found/Pnp1257 -- (Pnp746 for the short-read machine of Pnp1237) the block map fed with the rebuilt windows (route (a)-2,
  step (iv): the computing part of the local rule).

  winCfg builds the start configuration of block w from the skeleton H and the predecessor values:
  the pc after the previous block, and for each register r the window of length tl rebuilt
  (Pnp738.mkL) from the cells beta + e read by rdC (Pnp743). On the true skeleton and true values it
  agrees with tops b of the true start configuration on the pc and the registers r < k (win_ok), so
  under ProgOK mw xw p k running the block on it agrees with the block map of the true run (blk_ok,
  Pnp744).
    * winCfg; top_le, len_tb, mkL_congr, win_ok, blk_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1255
import found.Pnp738
import found.Pnp1256
import found.Pnp746

namespace Found.Pnp1257

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp746 (winCfg top_le len_tb mkL_congr)

open Found.Pnp20 (Cfg)
open Found.Pnp1256 (ProgOK)
open Found.Pnp671 (top bot top_bot tops)
open Found.Pnp672 (cellB)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp690 (look)
open Found.Pnp738 (mkL top_mkL)
open Found.Pnp740 (nthP)
open Found.Pnp1254 (skT)
open Found.Pnp740 (nthP_skL)
open Found.Pnp741 (prH nthA)
open Found.Pnp743 (Val)
open Found.Pnp1255 (valT)
open Found.Pnp743 (v0)
open Found.Pnp743 (rdC)
open Found.Pnp1255 (rdC_ok)
open Found.Pnp744 (EqvK)
open Found.Pnp1256 (run_eqvK)

/-- On the true skeleton and values the rebuilt start agrees with the true windows. -/
theorem win_ok (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k j : Nat) :
    EqvK k (winCfg c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1))
      (tops sz (St mw xw p b c (j + 1))) := by
  refine And.intro rfl (fun r hr => ?_)
  show mkL (fun e => rdC c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1) r
      ((nthP (skT mw xw p b sz c k (j + 1)) r).1 + e)) (nthP (skT mw xw p b sz c k (j + 1)) r).2 = top sz ((St mw xw p b c (j + 1)).regs r)
  have hn : nthP (skT mw xw p b sz c k (j + 1)) r =
      (beta mw xw p b sz c r (j + 1), (top sz ((St mw xw p b c (j + 1)).regs r)).length) := nthP_skL _ k r hr
  rw [hn]
  refine Eq.trans ?_ (top_mkL sz ((St mw xw p b c (j + 1)).regs r)).symm
  refine mkL_congr _ _ _ (fun e he => ?_)
  have hle := top_le sz ((St mw xw p b c (j + 1)).regs r)
  refine rdC_ok mw xw p b sz hsz hb c k j r _ hr (Nat.le_add_right _ e)
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le he hle) _) ?_
  rw [len_tb sz ((St mw xw p b c (j + 1)).regs r), Nat.add_comm (top sz _).length]
  exact Nat.add_lt_add_left he _

/-- Under ProgOK mw xw p k the block run on the rebuilt start agrees with the block map. -/
theorem blk_ok (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (hb : 1 <= sz) (c : Cfg) (k j : Nat) (hok : ProgOK mw xw p k) :
    EqvK k (irunW mw xw p b (winCfg c sz (skT mw xw p b sz c k) (look (valT mw xw p b sz c k) (prH sz k (skT mw xw p b sz c k) (j + 1))) (j + 1)))
      (blkS mw xw p b sz (St mw xw p b c (j + 1))) :=
  run_eqvK mw xw p k hok b _ _ (win_ok mw xw p b sz hsz hb c k j)

end Found.Pnp1257

#print axioms Found.Pnp1257.win_ok
#print axioms Found.Pnp1257.blk_ok
