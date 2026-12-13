/-
  T330 piece 1254. found/Pnp1254 -- (Pnp740 for the short-read machine of Pnp1237) the skeleton of the block graph as data (route (a)-2, step (v'):
  the guessed heights that fix the predecessors).

  A skeleton entry is a list of pairs (beta, tl) for the registers r < k: the bottom of the window
  of register r at the start of the block and the length of the window. skT gives the true entry of
  block w (beta_w and |top b u_w|), as a list so that skeletons are compared without function
  extensionality. touchH reads "block m touched segment s" off a skeleton; on the true skeleton it
  is touchS (touchH_true). lastB depends only on its predicate below j (lastB_congr), so the last
  toucher computed from a skeleton depends only on the skeleton before w (lastH_loc).
    * nthP, skL, skT, touchH; nthP_skL, touchH_true, lastB_congr, lastH_loc, lastH_true.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1249
import found.Pnp740
import found.Pnp1253

namespace Found.Pnp1254

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp740 (nthP skL nthP_app_l nthP_app_r skL_len nthP_skL touchH lastB_congr lastH_loc)

open Found.Pnp20 (Cfg)
open Found.Pnp671 (top)
open Found.Pnp692 (lastB)
open Found.Pnp1244 (St)
open Found.Pnp1245 (touchS)
open Found.Pnp1249 (beta)

/-- The true skeleton entry of block w. -/
def skT (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k w : Nat) : List (Prod Nat Nat) :=
  skL (fun r => (beta mw xw p b sz c r w, (top sz ((St mw xw p b c w).regs r)).length)) k

theorem touchH_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k r s m : Nat) (hr : r < k) :
    touchH sz (skT mw xw p b sz c k) r s m = touchS mw xw p b sz c r s m := by
  show (!(Nat.ble (s * sz + sz) (nthP (skT mw xw p b sz c k m) r).1)) = _
  rw [show skT mw xw p b sz c k m = skL _ k from rfl, nthP_skL _ k r hr]
  rfl

theorem lastH_true (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k r s w : Nat) (hr : r < k) :
    lastB (touchH sz (skT mw xw p b sz c k) r s) w = lastB (touchS mw xw p b sz c r s) w :=
  lastB_congr _ _ w (fun i _ => touchH_true mw xw p b sz c k r s i hr)

end Found.Pnp1254

#print axioms Found.Pnp1254.touchH_true
#print axioms Found.Pnp1254.lastH_true
