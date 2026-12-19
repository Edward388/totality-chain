/-
  T330 piece 1823. found/Pnp1823 -- the record hypothesis HR of honI_item3 at an item whose own node key
  is the node w (route (a)-2, PNP_MAP note 91 progress 480, completeness step H9d1e24-3): with the item
  width V + 1, the own key fN xs k Q (V + 1) 0 equal to bitsW (V + 1) w, the claim pointers C0 i and C1 i
  the claim cell pointers psC (2 i + e) of the claim check, the skeleton slot pointers K0, P1, P2 the
  slots bin Lp (i B), bin Lp (i B + s), bin Lp (i B + s + V + 1) of the honest node layout, the claim
  checks passed (optB of fixC and LCk of the claims read from the table), the table skeleton true at w,
  the item fields equal to a record list recs whose RecOk holds on the honest values (hr_recs, Pnp1822)
  and okRC accepted, every conjunct of HR holds for every register i < T (hr_tab): the claim cells are
  clmB V of the true claims cl0, cl1 (clm_cell, Pnp1816), they decode to sdec (fixC_sdec, Pnp1709), the
  own slots read skHi, skLo of the true window start and the W-bit window length (slot_cells, Pnp1820).

  hr_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1822
import found.Pnp1816
import found.Pnp1712

namespace Found.Pnp1823

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1471 (Cof)
open Found.Pnp1286 (LCk)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (okRC)
open Found.Pnp1653 (nthL)
open Found.Pnp1676 (RecOk)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1709 (sdec)
open Found.Pnp692 (lastB)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)

theorem hr_tab (xs : List (List Bool)) (k s V T K Lp B Q : Nat)
    (C0 C1 Ps K0 P1 P2 Hh psK psC : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat) (recs : List (List Bool))
    (hkey : fN xs k Q (V + 1) 0 = bitsW (V + 1) w) (hwW : w < pw 2 (V + 1))
    (hTK : forall i, i < T -> i < K) (hK : forall i, psK i = bin Lp (i * B))
    (hK0 : forall i, K0 i = bin Lp (i * B)) (hP1 : forall i, P1 i = bin Lp (i * B + s))
    (hP2 : forall i, P2 i = bin Lp (i * B + s + (V + 1)))
    (hfit : forall i, i < T -> i * B + s + (V + 1) < p2 Lp)
    (h1 : 1 <= pw 2 s) (hB : forall i v, beta mw xw p b (pw 2 s) c i v < pw 2 (s + (V + 1)))
    (hH : Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) w =
      Found.Pnp1254.skT mw xw p b (pw 2 s) c K w)
    (hC0 : forall i, C0 i = psC (2 * i + 0)) (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) w))) (V + 1) [])) = true)
    (hf1 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) w))) (V + 1) [])) = true)
    (hl0 : forall i, i < T -> forall w',
      LCk (touchS mw xw p b (pw 2 s) c i (segI (pw 2 s) (beta mw xw p b (pw 2 s) c i w))) w
        (Cof xs k (V + 1) (V + 1) psC w i 0).1 (Cof xs k (V + 1) (V + 1) psC w i 0).2 w')
    (hl1 : forall i, i < T -> forall w',
      LCk (touchS mw xw p b (pw 2 s) c i (segI (pw 2 s) (beta mw xw p b (pw 2 s) c i w) + 1)) w
        (Cof xs k (V + 1) (V + 1) psC w i 1).1 (Cof xs k (V + 1) (V + 1) psC w i 1).2 w')
    (hfld : forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j))
    (hrec : forall i, i < T ->
      RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (bitsW (V + 1) (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w))
        (fun j => nthL recs (8 * i + j)))
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true) :
    forall i, i < T ->
      rdL xs k (binV (rA (C0 i) (fN xs k Q (V + 1) 0))) (V + 1) [] = clmB V (cl0 mw xw p b (pw 2 s) c w i) /\
      rdL xs k (binV (rA (C1 i) (fN xs k Q (V + 1) 0))) (V + 1) [] = clmB V (cl1 mw xw p b (pw 2 s) c w i) /\
      fixC (clmB V (cl0 mw xw p b (pw 2 s) c w i)) = some (sdec V (cl0 mw xw p b (pw 2 s) c w i)) /\
      fixC (clmB V (cl1 mw xw p b (pw 2 s) c w i)) = some (sdec V (cl1 mw xw p b (pw 2 s) c w i)) /\
      rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [] =
        rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [] /\
      rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [] =
        rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [] /\
      rdL xs k (binV (rA (P1 i) (fN xs k Q (V + 1) 0))) (V + 1) [] = skHi s (V + 1) (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (K0 i) (fN xs k Q (V + 1) 0))) s [] = skLo s (V + 1) (beta mw xw p b (pw 2 s) c i w) /\
      rdL xs k (binV (rA (P2 i) (fN xs k Q (V + 1) 0))) (V + 1) [] =
        bitsW (V + 1) (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w) /\
      (forall j, j < 8 -> fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) /\
      RecOk (clmB V (cl0 mw xw p b (pw 2 s) c w i)) (clmB V (cl1 mw xw p b (pw 2 s) c w i))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw p b (pw 2 s) c i w))
        (bitsW (V + 1) (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w))
        (fun j => nthL recs (8 * i + j)) /\
      okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true := by
  intro i hi
  have hlw : binV (bitsW (V + 1) w) = w := Found.Pnp1385.binV_bitsW (V + 1) w hwW
  have sc := Found.Pnp1820.slot_cells xs k psK s (V + 1) K Lp B mw xw p b c w i (bitsW (V + 1) w) (hTK i hi)
    (hK i) (hfit i hi) hlw h1 (hB i w) hH
  refine ⟨?_, ?_, Found.Pnp1709.fixC_sdec V _, Found.Pnp1709.fixC_sdec V _, rfl, rfl, ?_, ?_, ?_,
    hfld i hi, hrec i hi, hok i hi⟩
  · rw [hkey, hC0]
    exact Found.Pnp1816.clm_cell xs k (V + 1) V psC w i 0 _ w (hf0 i hi) (hl0 i hi)
  · rw [hkey, hC1]
    exact Found.Pnp1816.clm_cell xs k (V + 1) V psC w i 1 _ w (hf1 i hi) (hl1 i hi)
  · rw [hkey, hP1]; exact sc.2.1
  · rw [hkey, hK0]; exact sc.1
  · rw [hkey, hP2]; exact sc.2.2

end Found.Pnp1823

#print axioms Found.Pnp1823.hr_tab
