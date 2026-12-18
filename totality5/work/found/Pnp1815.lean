/-
  T330 piece 1815. found/Pnp1815 -- the skeleton cells of a node are forced by its value (route (a)-2,
  PNP_MAP note 91 progress 472, completeness step H9d1e18-1): a low cell of width s and a high cell of
  width W whose value lo + 2^s hi is st < 2^(s+W) are exactly the honest chunks skLo s W st and
  skHi s W st (Pnp1703) (split_cells: the high value is the segment index segI, as for skHi in sk_seg,
  the low value follows by cancelling, and cells of fixed width are fixed by their values, cell_exact
  of Pnp1813). With the table skeleton skH (Pnp1387) of tbT (Pnp1415) equal at node w to the true
  skeleton skT (Pnp1254), the start cells of register r at w are the honest chunks of the true window
  start beta (sk_cells): the skeleton hypotheses (hiv, lowv) of honI_item3 (Pnp1712) at true nodes.

  split_cells, sk_cells.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1813
import found.Pnp1703
import found.Pnp1415
import found.Pnp101

namespace Found.Pnp1815

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1703 (skLo skHi)

theorem hi_seg (s st : Nat) (h1 : 1 <= pw 2 s) (lo hi : Nat) (hlo : lo < pw 2 s) (e : lo + pw 2 s * hi = st) :
    Found.Pnp707.segI (pw 2 s) st = hi := by
  apply Found.Pnp713.segI_eq (pw 2 s) h1 st
  · have q : hi * pw 2 s <= lo + pw 2 s * hi := by
      rw [Nat.mul_comm]; exact Nat.le_add_left _ _
    exact Nat.le_trans q (Nat.le_of_eq e)
  · have q : lo + pw 2 s * hi < hi * pw 2 s + pw 2 s := by
      rw [Nat.mul_comm hi, Nat.add_comm (pw 2 s * hi)]
      exact Nat.add_lt_add_right hlo _
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) q

theorem split_cells (s W st : Nat) (h1 : 1 <= pw 2 s) (hst : st < pw 2 (s + W)) (lo hi : List Bool)
    (hl : lo.length = s) (hh : hi.length = W) (e : binV lo + pw 2 s * binV hi = st) :
    lo = skLo s W st /\ hi = skHi s W st := by
  have llt : binV lo < pw 2 s := by
    have q := Found.Pnp1373.binV_lt lo
    rw [hl] at q; exact q
  have slt : binV (skLo s W st) < pw 2 s := by
    have q := Found.Pnp1373.binV_lt (skLo s W st)
    rw [Found.Pnp1703.len_skLo] at q; exact q
  have d := Found.Pnp1703.sk_dec s W st hst
  have eh : binV hi = binV (skHi s W st) :=
    (hi_seg s st h1 _ _ llt e).symm.trans (hi_seg s st h1 _ _ slt d.symm)
  have el : binV lo = binV (skLo s W st) := by
    have e' : binV lo + pw 2 s * binV (skHi s W st) = st := by
      rw [<- eh]; exact e
    have e2 : binV lo + pw 2 s * binV (skHi s W st) = binV (skLo s W st) + pw 2 s * binV (skHi s W st) :=
      e'.trans d
    rw [Nat.add_comm (binV lo), Nat.add_comm (binV (skLo s W st))] at e2
    exact Found.Pnp101.add_cancel_l_eq e2
  constructor
  · exact (Found.Pnp1813.cell_exact s _ lo hl el).trans
      (Found.Pnp1813.cell_exact s _ (skLo s W st) (Found.Pnp1703.len_skLo s W st) rfl).symm
  · exact (Found.Pnp1813.cell_exact W _ hi hh eh).trans
      (Found.Pnp1813.cell_exact W _ (skHi s W st) (Found.Pnp1703.len_skHi s W st) rfl).symm

theorem sk_cells (xs : List (List Bool)) (k : Nat) (psK : Nat -> List Bool) (s W L K : Nat)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w r : Nat) (hr : r < K)
    (h1 : 1 <= pw 2 s) (hB : beta mw xw p b (pw 2 s) c r w < pw 2 (s + W))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W L) w = Found.Pnp1254.skT mw xw p b (pw 2 s) c K w) :
    rdL xs k (Found.Pnp1415.cPos psK w r) s [] = skLo s W (beta mw xw p b (pw 2 s) c r w) /\
      rdL xs k (Found.Pnp1415.cPos psK w r + s) W [] = skHi s W (beta mw xw p b (pw 2 s) c r w) := by
  have t := Found.Pnp1415.tbT_H xs k psK s W L K w r hr
  have e1 : (Found.Pnp740.nthP (Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s W L) w) r).1 =
      beta mw xw p b (pw 2 s) c r w := by
    rw [hH, show Found.Pnp1254.skT mw xw p b (pw 2 s) c K w = Found.Pnp740.skL _ K from rfl,
      Found.Pnp740.nthP_skL _ K r hr]
  have e := t.1.symm.trans e1
  rw [t.2.2] at e
  exact split_cells s W _ h1 hB _ _ t.2.2 (Found.Pnp1339.len_rdL xs k _ W) e

end Found.Pnp1815

#print axioms Found.Pnp1815.hi_seg
#print axioms Found.Pnp1815.split_cells
#print axioms Found.Pnp1815.sk_cells
