/-
  T330 piece 1817. found/Pnp1817 -- the skeleton cells read through any key of the node (route (a)-2,
  PNP_MAP note 91 progress 474, completeness step H9d1e20-1): the record checks read the start cells
  of register r of a node through a key list l of the node (the own node bits bitsW W w, or the decoded
  claim sdec V of a claim, Pnp1709). A pointer rA (psK r) l has the value cPos psK (binV l) r
  (cPos_rA, Pnp1415), so only the number binV l of the key matters: when binV l = w and the table
  skeleton equals the true skeleton at w, the low and high start cells read through l are the honest
  chunks skLo and skHi of the true window start (sk_key, from sk_cells of Pnp1815). With the high chunk
  of the claimed node this is the reading h0v, h1v of honI_item3 (Pnp1712), and with the own node bits
  the readings lowv, hiv.

  sk_key.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1815

namespace Found.Pnp1817

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1703 (skLo skHi)

theorem sk_key (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W L K : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w r : Nat) (l : List Bool) (hr : r < K)
    (hlw : binV l = w) (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c r w < pw 2 (s + W))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W L) w = Found.Pnp1254.skT mw xw p b (pw 2 s) c K w) :
    rdL xs k (binV (rA (psK r) l)) s [] = skLo s W (beta mw xw p b (pw 2 s) c r w) /\
      rdL xs k (binV (rA (psK r) l) + s) W [] = skHi s W (beta mw xw p b (pw 2 s) c r w) := by
  rw [Found.Pnp1415.cPos_rA psK r l, hlw]
  exact Found.Pnp1815.sk_cells xs k psK s W L K mw xw p b c w r hr h1 hB hH

end Found.Pnp1817

#print axioms Found.Pnp1817.sk_key
