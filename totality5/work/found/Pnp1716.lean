/-
  T330 piece 1716. found/Pnp1716 -- the block output of the true run (route (a)-2, PNP_MAP note 91
  progress 365, completeness step H6t-1): block v of the IRM run starts at St v (Pnp1244) and St (v + 1)
  is b more steps (st_succ); by block_runS (Pnp1240) each register of St (v + 1) is the block map
  blkS on the top sz cells followed by the untouched bottom bot sz of St v (blk_hR). The block map is
  the run of the program for b steps from the top part tops sz (St v), so the item's simulated run
  with configuration tops sz (St v) has exactly these registers (blk_hRG, by definition) and the same pc.
  These are the hypotheses hR and hRG of hon_item_full (Pnp1715) with RG r = (blkS (St v)).regs r.

  blk_hR, blk_hRG, blk_pc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1240
import found.Pnp1244

namespace Found.Pnp1716

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns)
open Found.Pnp671 (bot tops)
open Found.Pnp1237 (irunW)
open Found.Pnp1240 (blkS)
open Found.Pnp1244 (St)

theorem blk_hR (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (v r : Nat) :
    (St mw xw p b c (v + 1)).regs r = (blkS mw xw p b sz (St mw xw p b c v)).regs r ++ bot sz ((St mw xw p b c v).regs r) := by
  rw [Found.Pnp1244.st_succ]
  exact (Found.Pnp1240.block_runS mw xw p b sz hsz (St mw xw p b c v)).2 r

theorem blk_hRG (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (v r : Nat) :
    (irunW mw xw p b (tops sz (St mw xw p b c v))).regs r = (blkS mw xw p b sz (St mw xw p b c v)).regs r := rfl

theorem blk_pc (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (hsz : mw + b <= sz) (c : Cfg) (v : Nat) :
    (St mw xw p b c (v + 1)).pc = (irunW mw xw p b (tops sz (St mw xw p b c v))).pc := by
  rw [Found.Pnp1244.st_succ]
  exact (Found.Pnp1240.block_runS mw xw p b sz hsz (St mw xw p b c v)).1

end Found.Pnp1716

#print axioms Found.Pnp1716.blk_hR
#print axioms Found.Pnp1716.blk_hRG
#print axioms Found.Pnp1716.blk_pc
