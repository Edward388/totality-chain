/-
  T330 piece 1820. found/Pnp1820 -- the three start slots of a node read the true skeleton (route (a)-2,
  PNP_MAP note 91 progress 477, completeness step H9d1e23-1): in the honest node layout the start cells
  of register i sit in the slots bin Lp (i B) (low, s bits), bin Lp (i B + s) (high chunk, W bits) and
  bin Lp (i B + s + W) (window length, W bits) (honI_item3, Pnp1712). With the table key
  psK i = bin Lp (i B) these are the three cells of tbT (Pnp1415) at cPos, cPos + s and cPos + s + W
  (cPos_rA, slot_shift of Pnp1818). So for a key l of node w (binV l = w) with the table skeleton
  equal to the true skeleton at w, the three slots read skLo and skHi of the true window start and the
  W-bit window length (slot_cells; sk_cells of Pnp1815, len_cell of Pnp1819). With l the own node bits
  this gives the readings lowv, hiv, lbv of HR, with l the decoded claim the high chunks h0v, h1v.

  slot_cells.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1818
import found.Pnp1819

namespace Found.Pnp1820

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp676 (p2)
open Found.Pnp686 (bin)

theorem slot_cells (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W K Lp B : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w i : Nat) (l : List Bool) (hi : i < K)
    (hK : psK i = bin Lp (i * B)) (hfit : i * B + s + W < p2 Lp)
    (hlw : binV l = w) (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c i w < pw 2 (s + W))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) w = Found.Pnp1254.skT mw xw p b (pw 2 s) c K w) :
    rdL xs k (binV (rA (bin Lp (i * B)) l)) s [] = skLo s W (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (bin Lp (i * B + s)) l)) W [] = skHi s W (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (bin Lp (i * B + s + W)) l)) W [] =
        bitsW W (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w) := by
  have h2 : i * B + s < p2 Lp := Nat.lt_of_le_of_lt (Nat.le_add_right _ W) hfit
  have p0 : binV (rA (bin Lp (i * B)) l) = Found.Pnp1415.cPos psK w i := by
    rw [<- hK, Found.Pnp1415.cPos_rA psK i l, hlw]
  have p1 : binV (rA (bin Lp (i * B + s)) l) = Found.Pnp1415.cPos psK w i + s := by
    rw [Found.Pnp1818.slot_shift Lp (i * B) s l h2, p0]
  have p3 : binV (rA (bin Lp (i * B + s + W)) l) = Found.Pnp1415.cPos psK w i + s + W := by
    rw [Found.Pnp1818.slot_shift Lp (i * B + s) W l hfit, p1]
  have sc := Found.Pnp1815.sk_cells xs k psK s W W K mw xw p b c w i hi h1 hB hH
  refine ⟨?_, ?_, ?_⟩
  · rw [p0]; exact sc.1
  · rw [p1]; exact sc.2
  · rw [p3]; exact Found.Pnp1819.len_cell xs k psK s W K mw xw p b c w i hi hH

end Found.Pnp1820

#print axioms Found.Pnp1820.slot_cells
