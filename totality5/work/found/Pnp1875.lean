/-
  T330 piece 1875. found/Pnp1875 -- the cone items from the honest key table fact (route (a)-2,
  PNP_MAP note 91 progress 538, completeness step H9d1e25-8q): Pnp1855 and Pnp1861 brought the key
  table fact of an item's node in as the table facts (TabS) that the goal check of that node left at
  its own goal item readouts (Fn, Qg). Those readouts lie in the witness of another goal block, so they
  cannot be carried by the induction over the goal block. Here the cone stages are redone from
  honI_pdR (Pnp1855) keeping the honest key table fact TabH (Pnp1812: TabS at the node bits with the
  honest offset kk, a fact of the table alone): all cone items (honI_coneH), the size conditions
  (honI_coneHB), the semantics on the witness-free input list xs0 (honI_coneHS), the induction facts
  with TabH of every node up to J (honI_coneHI), the width 2 (h + 1) (honI_coneHW), and the item fields
  read back from the witness with the true records (honI_coneHZ).

  honI_coneH, honI_coneHB, honI_coneHS, honI_coneHI, honI_coneHW, honI_coneHZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1855
import found.Pnp1853
import found.Pnp1857
import found.Pnp1373
import found.Pnp1860
import found.Pnp1861

namespace Found.Pnp1875

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp1179 (pw)
open Found.Pnp1249 (beta)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW binV_bitsW)
open Found.Pnp1430 (fN)
open Found.Pnp1437 (itemP)
open Found.Pnp1438 (itemL)
open Found.Pnp1471 (Cof)
open Found.Pnp1286 (LCk)
open Found.Pnp1357 (fixC)
open Found.Pnp1702 (clmB)
open Found.Pnp1703 (skLo skHi)
open Found.Pnp1705 (cl0)
open Found.Pnp1709 (cn)
open Found.Pnp707 (segI)
open Found.Pnp1245 (touchS)
open Found.Pnp1713 (kk)
open Found.Pnp1237 (irunW)
open Found.Pnp1653 (nthL)
open Found.Pnp1849 (itemF)
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)
open Found.Pnp1359 (okRC)
open Found.Pnp1709 (sdec)
open Found.Pnp1705 (cl1)

open Found.Pnp1861 (roZ)

theorem honI_coneH (xs : List (List Bool))
    (k s V T K : Nat)
    (L : List Nat)
    (Q0 : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (mw : Nat)
    (xw : List (List Bool))
    (pg : List IIns)
    (bw : Nat)
    (cw : Cfg)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (hu : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 (V + 1))
    (hj : forall ix, ix < L.length -> fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0 = bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1))
    (hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (htv : forall ix, ix < L.length -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk (Found.Pnp1726.nthN L ix))
      (Found.Pnp1261.v2 mw xw pg bw (pw 2 s) cw K (Found.Pnp1726.nthN L ix)))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = true)
    (hsk : forall ix, ix < L.length -> forall v, v <= (Found.Pnp1726.nthN L ix) + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K v)
    (hwV : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 V)
    (hb : bw <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkv : forall ix, ix < L.length -> forall r, r < T -> kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (hT : forall ix, ix < L.length -> Found.Pnp1812.TabH xs k (V + 1) K C0 Ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) mw xw pg bw s cw ((Found.Pnp1726.nthN L ix) + 1))
    (hRo : forall ix, ix < L.length -> forall r, r < T -> (Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1 + 1)).regs r =
      (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1)))).regs r ++ Found.Pnp671.bot (pw 2 s) ((Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1)).regs r))
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB V (cl1 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1))) :=
  fun ix hi => Found.Pnp1855.honI_pdR xs k s V T K (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) C0 C1 Ps P1 P2 psK psC mw xw pg bw cw (Found.Pnp1726.nthN L ix) m b ps psPd Pg (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1))) (hu ix hi) (hj ix hi) (hdd ix hi) sk (htv ix hi) (hzpc ix hi) (hle ix hi) (hE ix hi) hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 (hf0 ix hi) (hf1 ix hi) (hl0 ix hi) (hl1 ix hi) (hok ix hi) (hsk ix hi) (hwV ix hi) hb (ff ix) (h0f ix hi) (hkv ix hi) (h1f ix hi) (hff ix hi) (hT ix hi) (hRo ix hi) (R ix) (hrec ix hi) (hfld ix hi)

theorem honI_coneHB (xs : List (List Bool))
    (k s V T K : Nat)
    (L : List Nat)
    (Q0 : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (mw : Nat)
    (xw : List (List Bool))
    (pg : List IIns)
    (bw : Nat)
    (cw : Cfg)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (hj : forall ix, ix < L.length -> fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0 = bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1))
    (hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (htv : forall ix, ix < L.length -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk (Found.Pnp1726.nthN L ix))
      (Found.Pnp1261.v2 mw xw pg bw (pw 2 s) cw K (Found.Pnp1726.nthN L ix)))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = true)
    (hsk : forall ix, ix < L.length -> forall v, v <= (Found.Pnp1726.nthN L ix) + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 V)
    (hb : bw <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkv : forall ix, ix < L.length -> forall r, r < T -> kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (hT : forall ix, ix < L.length -> Found.Pnp1812.TabH xs k (V + 1) K C0 Ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) mw xw pg bw s cw ((Found.Pnp1726.nthN L ix) + 1))
    (hRo : forall ix, ix < L.length -> forall r, r < T -> (Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1 + 1)).regs r =
      (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1)))).regs r ++ Found.Pnp671.bot (pw 2 s) ((Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1)).regs r))
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB V (cl1 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta mw xw pg bw (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneH xs k s V T K L Q0 C0 C1 Ps P1 P2 psK psC mw xw pg bw cw m b ps psPd Pg (fun ix hi => Nat.lt_of_lt_of_le (hN ix hi) (Found.Pnp1481.pw_succ_le V)) hj hdd sk htv hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hN hb ff h0f hkv h1f hff hT hRo R hrec hfld

theorem honI_coneHS (xs : List (List Bool))
    (xs0 : List (List Bool))
    (k s V T K : Nat)
    (L : List Nat)
    (Q0 : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (cw : Cfg)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (hj : forall ix, ix < L.length -> fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0 = bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1))
    (hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (htv : forall ix, ix < L.length -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk (Found.Pnp1726.nthN L ix))
      (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) cw K (Found.Pnp1726.nthN L ix)))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St m xs0 Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = true)
    (hsk : forall ix, ix < L.length -> forall v, v <= (Found.Pnp1726.nthN L ix) + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT m xs0 Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 V)
    (hb : b <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkv : forall ix, ix < L.length -> forall r, r < T -> kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (V + 1) (beta m xs0 Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (hT : forall ix, ix < L.length -> Found.Pnp1812.TabH xs k (V + 1) K C0 Ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) m xs0 Pg b s cw ((Found.Pnp1726.nthN L ix) + 1))
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB V (cl1 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St m xs0 Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneHB xs k s V T K L Q0 C0 C1 Ps P1 P2 psK psC m xs0 Pg b cw m b ps psPd Pg hj hdd sk htv hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hN hb ff h0f hkv h1f hff hT (fun ix _ r _ => by rw [Found.Pnp1844.ro_eq m xs0 Pg b s cw hsz (Found.Pnp1726.nthN L ix) r, Found.Pnp1860.run_congr m Pg xs xs0 hrk b]) R hrec hfld

theorem honI_coneHI (xs : List (List Bool))
    (xs0 : List (List Bool))
    (k s V T K : Nat)
    (L : List Nat)
    (Q0 : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (cw : Cfg)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (hj : forall ix, ix < L.length -> fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0 = bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1))
    (hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (J : Nat)
    (hLe : forall ix, ix < L.length -> Found.Pnp1726.nthN L ix + 1 <= J)
    (hTt : forall v, v < J -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk v)
      (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) cw K v))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St m xs0 Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = true)
    (hHt : forall v, v <= J -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT m xs0 Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 V)
    (hb : b <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkv : forall ix, ix < L.length -> forall r, r < T -> kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (V + 1) (beta m xs0 Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (hTH : forall v, 1 <= v -> v <= J -> Found.Pnp1812.TabH xs k (V + 1) K C0 Ps (bitsW (V + 1) v) m xs0 Pg b s cw v)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB V (cl1 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St m xs0 Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneHS xs xs0 k s V T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg hj hdd sk (fun ix hi => hTt _ (Nat.lt_of_succ_le (hLe ix hi))) hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok (fun ix hi v hv => hHt v (Nat.le_trans hv (hLe ix hi))) hN hb ff h0f hkv h1f hff (fun ix hi => by rw [hj ix hi]; exact hTH _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi)) hrk hsz R hrec hfld

theorem honI_coneHW (xs : List (List Bool))
    (xs0 : List (List Bool))
    (h : Nat)
    (k s T K : Nat)
    (L : List Nat)
    (Q0 : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (cw : Cfg)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (hj : forall ix, ix < L.length -> fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) ((Found.Pnp1726.nthN L ix) + 1))
    (hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (J : Nat)
    (hLe : forall ix, ix < L.length -> Found.Pnp1726.nthN L ix + 1 <= J)
    (hTt : forall v, v < J -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (2 * (h + 1)) K Ps (Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps) sk v)
      (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) cw K v))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) (Found.Pnp1244.St m xs0 Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (2 * (h + 1)))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) cw i v < pw 2 (s + (2 * (h + 1))))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (2 * (h + 1)) ((Found.Pnp1726.nthN L ix) + 1)))) (2 * (h + 1)) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (2 * (h + 1)) ((Found.Pnp1726.nthN L ix) + 1)))) (2 * (h + 1)) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (2 * (h + 1)) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = true)
    (hHt : forall v, v <= J -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) v =
      Found.Pnp1254.skT m xs0 Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 (2 * h + 1))
    (hb : b <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + (2 + 8 * T + 2 * r + 0) * (2 * (h + 1))) (2 * (h + 1)) [] =
      bitsW (2 * (h + 1)) (kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkv : forall ix, ix < L.length -> forall r, r < T -> kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (2 * (h + 1)))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + (2 + 8 * T + 2 * r + 1) * (2 * (h + 1))) (2 * (h + 1)) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (2 * (h + 1)) (beta m xs0 Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (hTH : forall v, 1 <= v -> v <= J -> Found.Pnp1812.TabH xs k (2 * (h + 1)) K C0 Ps (bitsW (2 * (h + 1)) v) m xs0 Pg b s cw v)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB (2 * h + 1) (cl0 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB (2 * h + 1) (cl1 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec (2 * h + 1) (cl0 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (2 * (h + 1)) [])
        (skHi s (2 * (h + 1)) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec (2 * h + 1) (cl1 m xs0 Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (2 * (h + 1)) [])
        (skLo s (2 * (h + 1)) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs0 Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * i) (2 * (h + 1)) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneHI xs xs0 k s (2 * h + 1) T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg hj hdd sk J hLe hTt hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hHt hN hb ff h0f hkv h1f hff hTH hrk hsz R hrec hfld

theorem honI_coneHZ (xs : List (List Bool))
    (xs0 : List (List Bool))
    (h : Nat)
    (k s T K : Nat)
    (L : List Nat)
    (Q0 : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (cw : Cfg)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (J : Nat)
    (hLe : forall ix, ix < L.length -> Found.Pnp1726.nthN L ix + 1 <= J)
    (hTt : forall v, v < J -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (2 * (h + 1)) K Ps (Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps) sk v)
      (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) cw K v))
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (2 * (h + 1)))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) cw i v < pw 2 (s + (2 * (h + 1))))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (2 * (h + 1)) ((Found.Pnp1726.nthN L ix) + 1)))) (2 * (h + 1)) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (2 * (h + 1)) ((Found.Pnp1726.nthN L ix) + 1)))) (2 * (h + 1)) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (2 * (h + 1)) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = true)
    (hHt : forall v, v <= J -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) v =
      Found.Pnp1254.skT m xs0 Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 (2 * h + 1))
    (hb : b <= pw 2 s)
    (hkv : forall ix, ix < L.length -> forall r, r < T -> kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (2 * (h + 1)))
    (hTH : forall v, 1 <= v -> v <= J -> Found.Pnp1812.TabH xs k (2 * (h + 1)) K C0 Ps (bitsW (2 * (h + 1)) v) m xs0 Pg b s cw v)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hS : pw 2 s < pw 2 (2 * (h + 1)))
    (hR : forall ix, (R ix).length = 8 * T)
    (hRT : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1857.RecT m xs0 Pg b s (2 * (h + 1)) (2 * h + 1) cw (Found.Pnp1726.nthN L ix + 1)
      (fun i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).regs i).length - beta m xs0 Pg b (pw 2 s) cw i (Found.Pnp1726.nthN L ix + 1))) (R ix) i)
    (Z : forall ix t, ix < L.length -> t < 2 + 10 * T -> rdL xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T + t * (2 * (h + 1))) (2 * (h + 1)) [] =
      nthL (itemF (2 * (h + 1)) (Found.Pnp1726.nthN L ix) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc (R ix) (roZ h s m xs0 Pg b cw L ix) T) t) :
    forall ix, ix < L.length -> HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneHW xs xs0 h k s T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg (fun ix hi => Found.Pnp1853.z_node xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0 Z ix hi) hdd sk J hLe hTt (fun ix hi => Found.Pnp1853.z_pc xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0 Z ix hi) hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hHt hN hb (fun ix r => bitsW (2 * (h + 1)) (binV (skLo s (2 * (h + 1)) (beta m xs0 Pg b (pw 2 s) cw r (Found.Pnp1726.nthN L ix + 1))))) (fun ix hi r hr => Found.Pnp1853.z_ro xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0 Z hR ix hi r 0 hr (Nat.zero_lt_succ 1)) hkv (fun ix hi r hr => Found.Pnp1853.z_ro xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0 Z hR ix hi r 1 hr (Nat.lt_succ_self 1)) (fun ix _ r _ => binV_bitsW (2 * (h + 1)) _ (Nat.lt_of_lt_of_le (Found.Pnp1373.binV_lt _) (by rw [Found.Pnp1703.len_skLo]; exact Nat.le_of_lt hS))) hTH hrk hsz R (fun ix hi i hiT => Found.Pnp1857.rec_tab xs k psK P1 P2 s (2 * (h + 1)) K (2 * h + 1) m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1) _ (R ix) i (hTK i hiT) (hn1 i) (hn2 i) (hv1 i) (hv2 i) h1 (hB i) (hN ix hi) (fun v hv => hHt v (Nat.le_trans hv (hLe ix hi))) (hRT ix hi i hiT)) (fun ix hi => Found.Pnp1853.z_rec xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0 Z hR ix hi)


end Found.Pnp1875

#print axioms Found.Pnp1875.honI_coneH
#print axioms Found.Pnp1875.honI_coneHB
#print axioms Found.Pnp1875.honI_coneHS
#print axioms Found.Pnp1875.honI_coneHI
#print axioms Found.Pnp1875.honI_coneHW
#print axioms Found.Pnp1875.honI_coneHZ
