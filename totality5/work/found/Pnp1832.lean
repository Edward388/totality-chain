/-
  T330 piece 1832. found/Pnp1832 -- the record answer of an item from the table facts (route (a)-2,
  PNP_MAP note 91 progress 489, completeness step H9d1e25-6a): the honest cell condition HonI (Pnp1650)
  asks for the record answer allA ... T = true of the item, beside its pc, predecessor, end pc, pre-check
  (coRd) and readout (okOC) facts that honI_of (Pnp1656) takes directly; item_ok (Pnp1812) gives okOC
  from the table fact. allA_of (Pnp1677) gives the record answer from the record hypothesis HR, and
  hr_tabV (Pnp1828) builds HR from the table facts with the soundness step's value pointers (allA_tab).

  allA_tab.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1828
import found.Pnp1677

namespace Found.Pnp1832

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
open Found.Pnp1359 (okRC lstC)
open Found.Pnp1350 (ownO)
open Found.Pnp1346 (okCP)
open Found.Pnp1318 (dropC)
open Found.Pnp1317 (encC)
open Found.Pnp1237 (irunW)
open Found.Pnp1653 (nthL)
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0 cl1)
open Found.Pnp1709 (sdec)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp686 (bin)
open Found.Pnp676 (p2)

theorem allA_tab (xs : List (List Bool)) (k s V T K Q : Nat)
    (C0 C1 Ps K0 P1 P2 Hh psK psC : Nat -> List Bool)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (w : Nat) (recs : List (List Bool))
    (hkey : fN xs k Q (V + 1) 0 = bitsW (V + 1) w) (hwW : w < pw 2 (V + 1))
    (hTK : forall i, i < T -> i < K) (hK0 : forall i, K0 i = psK i)
    (hn1 : forall i, (P1 i).length = (psK i).length) (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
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
    Found.Pnp1431.allA xs k s (V + 1) (fN xs k Q (V + 1) 0) (itemP Q (V + 1)) C0 C1 Ps K0 P1 P2 Hh T = true :=
  Found.Pnp1677.allA_of xs k s (V + 1) _ (itemP Q (V + 1)) C0 C1 Ps K0 P1 P2 Hh recs
    (fun i => clmB V (cl0 mw xw p b (pw 2 s) c w i)) (fun i => clmB V (cl1 mw xw p b (pw 2 s) c w i))
    (fun i => sdec V (cl0 mw xw p b (pw 2 s) c w i)) (fun i => sdec V (cl1 mw xw p b (pw 2 s) c w i))
    (fun i => rdL xs k (binV (rA (Hh i) (sdec V (cl0 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
    (fun i => rdL xs k (binV (rA (Hh i) (sdec V (cl1 mw xw p b (pw 2 s) c w i)))) (V + 1) [])
    (fun i => skHi s (V + 1) (beta mw xw p b (pw 2 s) c i w))
    (fun i => skLo s (V + 1) (beta mw xw p b (pw 2 s) c i w))
    (fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw p b c w).regs i).length - beta mw xw p b (pw 2 s) c i w))
    T (Found.Pnp1828.hr_tabV xs k s V T K Q C0 C1 Ps K0 P1 P2 Hh psK psC mw xw p b c w recs hkey hwW hTK hK0 hn1 hn2 hv1 hv2 h1 hB hH hC0 hC1 hf0 hf1 hl0 hl1 hfld hrec hok)

end Found.Pnp1832

#print axioms Found.Pnp1832.allA_tab
