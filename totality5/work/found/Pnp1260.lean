/-
  T330 piece 1260. found/Pnp1260 -- (Pnp750 for the short-read machine of Pnp1237) the skeleton entry from the heights (route (a)-2, step (v'): the
  skeleton of block w + 1 is computed from the heights after block w).

  The bottom of the window of a stack of height h is h - b (bot_len) and the window has length
  h - (h - b) (top_len'). skN b hgt k lists, for the registers r < k, the pair
  (hgt r - b, hgt r - (hgt r - b)); with the true heights at the start of block w it is the true
  skeleton entry skT w (skN_ok). The local rule therefore outputs, with the node value, the
  skeleton entry of the next block, and the skeleton check H (j + 1) = sk (u j) of Pnp737 compares
  lists of numbers.
    * skN; bot_len, top_len', skL_congr, skN_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1259
import found.Pnp750

namespace Found.Pnp1260

open Found.Pnp774 (IIns)
open Found.Pnp1237 (istepW irunW)
open Found.Pnp1238 (irunW_add)
open Found.Pnp1239 (cells_stayW cells_fromW)
open Found.Pnp1240 (blkS block_runS)
open Found.Pnp1238 (blocks_runW)
open Found.Pnp750 (bot_len top_len' skL_congr skN)

open Found.Pnp20 (Cfg)
open Found.Pnp671 (top bot)
open Found.Pnp1244 (St)
open Found.Pnp1249 (beta)
open Found.Pnp732 (add_sub_l)
open Found.Pnp732 (sub_ss)
open Found.Pnp740 (skL)
open Found.Pnp1254 (skT)
open Found.Pnp746 (len_tb)
open Found.Pnp749 (zero_sub')

theorem skN_ok (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (k w : Nat) (hgt : Nat -> Nat)
    (hh : forall r, r < k -> hgt r = ((St mw xw p b c w).regs r).length) :
    skN sz hgt k = skT mw xw p b sz c k w :=
  skL_congr _ _ k (fun r hr => by
    show (hgt r - sz, hgt r - (hgt r - sz)) = (beta mw xw p b sz c r w, (top sz ((St mw xw p b c w).regs r)).length)
    rw [hh r hr, top_len']
    show (_, _) = ((bot sz ((St mw xw p b c w).regs r)).length, _)
    rw [bot_len])

end Found.Pnp1260

#print axioms Found.Pnp1260.skN_ok
