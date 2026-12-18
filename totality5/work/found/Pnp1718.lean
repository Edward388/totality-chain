/-
  T330 piece 1718. found/Pnp1718 -- the honest pc function (route (a)-2, PNP_MAP note 91 progress 367,
  completeness step H6t-3): node w stands for block w, which runs from St w to St (w + 1) (F2 of Pnp1261:
  node j + 1 runs the program from its window and gives the skeleton of j + 2), so its pc cell holds the
  capped pc after the block, PCt w = mnL (St (w + 1)).pc |p|. It is at most the program length
  (pct_le, through mn_leL of Pnp1506), and with |p| < 2^W its cell decodes to the capped end pc of the
  block simulation from tops sz (St w) (pct_end, through blk_pc of Pnp1716): the hypotheses hle and hE
  of hon_item_full (Pnp1715) for the item at node w, whose start pc is PCt of its predecessor.

  PCt, pct_le, pct_end.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1716
import found.Pnp1717
import found.Pnp1506

namespace Found.Pnp1718

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp671 (tops)
open Found.Pnp1237 (irunW)
open Found.Pnp1244 (St)
open Found.Pnp1304 (mnL)
open Found.Pnp1385 (bitsW)

/-- The capped pc after block w. -/
def PCt (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat) : Nat :=
  mnL (St mw xw p b c (w + 1)).pc p.length

theorem pct_le (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat) :
    PCt mw xw p b c w <= p.length := Found.Pnp1506.mn_leL _ _

theorem pct_end (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz W : Nat) (hsz : mw + b <= sz) (c : Cfg) (w : Nat)
    (hp : p.length < pw 2 W) :
    binV (bitsW W (PCt mw xw p b c w)) = mnL (irunW mw xw p b (tops sz (St mw xw p b c w))).pc p.length := by
  rw [Found.Pnp1385.binV_bitsW W _ (Nat.lt_of_le_of_lt (pct_le mw xw p b c w) hp)]
  show mnL (St mw xw p b c (w + 1)).pc p.length = _
  rw [Found.Pnp1716.blk_pc mw xw p b sz hsz c w]

end Found.Pnp1718

#print axioms Found.Pnp1718.pct_le
#print axioms Found.Pnp1718.pct_end
