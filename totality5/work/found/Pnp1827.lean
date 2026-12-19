/-
  T330 piece 1827. found/Pnp1827 -- the start slots of a node read the true skeleton, for pointers given
  by values (route (a)-2, PNP_MAP note 91 progress 484, completeness step H9d1e25-4a): in the soundness
  step the slot pointers are not the honest constants bin Lp (i B + ...) but pointers psK, P1, P2 that the
  checker relates by length and value (P1 and P2 as long as psK, val P1 = val psK + s, val P2 = val psK +
  s + W; Pnp1528). A pointer y as long as x with val y = val x + d reads d cells further for every key
  (ptr_shift, from binV_rA of Pnp1343). So slot_cells (Pnp1820) holds with these pointers: for a key l of
  node w with the table skeleton true at w, psK i, P1 i and P2 i read skLo, skHi of the true window start
  and the W-bit window length (slot_cellsV; sk_cells of Pnp1815, len_cell of Pnp1819).

  ptr_shift, slot_cellsV.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1820

namespace Found.Pnp1827

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1703 (skLo skHi)

theorem ptr_shift (x y l : List Bool) (d : Nat) (hl : y.length = x.length)
    (hv : Found.Pnp676.val y = Found.Pnp676.val x + d) : binV (rA y l) = binV (rA x l) + d := by
  rw [Found.Pnp1343.binV_rA, Found.Pnp1343.binV_rA, hl, hv, Nat.add_right_comm]

theorem slot_cellsV (xs : List (List Bool)) (k : Nat) (psK P1 P2 : Nat -> List Bool) (s W K : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w i : Nat) (l : List Bool) (hi : i < K)
    (hl1 : (P1 i).length = (psK i).length) (hl2 : (P2 i).length = (psK i).length)
    (hv1 : Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + W)
    (hlw : binV l = w) (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c i w < pw 2 (s + W))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W W) w = Found.Pnp1254.skT mw xw p b (pw 2 s) c K w) :
    rdL xs k (binV (rA (psK i) l)) s [] = skLo s W (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (P1 i) l)) W [] = skHi s W (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (P2 i) l)) W [] =
        bitsW W (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w) := by
  have p0 : binV (rA (psK i) l) = Found.Pnp1415.cPos psK w i := by
    rw [Found.Pnp1415.cPos_rA psK i l, hlw]
  have p1 : binV (rA (P1 i) l) = Found.Pnp1415.cPos psK w i + s := by
    rw [ptr_shift (psK i) (P1 i) l s hl1 hv1, p0]
  have p3 : binV (rA (P2 i) l) = Found.Pnp1415.cPos psK w i + s + W := by
    rw [ptr_shift (psK i) (P2 i) l (s + W) hl2 (hv2.trans (Nat.add_assoc _ _ _)), p0, Nat.add_assoc]
  have sc := Found.Pnp1815.sk_cells xs k psK s W W K mw xw p b c w i hi h1 hB hH
  refine ⟨?_, ?_, ?_⟩
  · rw [p0]; exact sc.1
  · rw [p1]; exact sc.2
  · rw [p3]; exact Found.Pnp1819.len_cell xs k psK s W K mw xw p b c w i hi hH

end Found.Pnp1827

#print axioms Found.Pnp1827.ptr_shift
#print axioms Found.Pnp1827.slot_cellsV
