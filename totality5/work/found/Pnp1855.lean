/-
  T330 piece 1855. found/Pnp1855 -- all cone items with their record lists given (route (a)-2, PNP_MAP
  note 91 progress 513, completeness step H9d1e25-7t): the steps of Pnp1837-1848 redone over honI_oneR
  (Pnp1854), where each item takes its record list as a hypothesis: the pc fact from read agreement
  (honI_pcRR), the predecessor fact from the checker comparison (honI_pdR), the table fact from the goal
  check of the node (honI_goalR), all cone items with the record lists a family R (honI_coneR), the
  size side conditions (honI_coneRB), the block output equation (honI_coneRS), the induction facts and
  goal checks of the cone nodes (honI_coneRI), and the checker's width 2 (h + 1) (honI_coneRW).

  honI_pcRR, honI_pdR, honI_goalR, honI_coneR, honI_coneRB, honI_coneRS, honI_coneRI, honI_coneRW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1854
import found.Pnp1838
import found.Pnp1839
import found.Pnp1844
import found.Pnp1726

namespace Found.Pnp1855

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
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)
open Found.Pnp1359 (okRC)
open Found.Pnp1709 (sdec)
open Found.Pnp1705 (cl1)

theorem honI_pcRR (xs : List (List Bool))
    (k s V T K Q : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (mw : Nat)
    (xw : List (List Bool))
    (pg : List IIns)
    (bw : Nat)
    (cw : Cfg)
    (u : Nat)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (c : Cfg)
    (hu : u + 1 < pw 2 (V + 1))
    (hj : fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1))
    (hd : rdL xs k (binV (rA psPd (bitsW (V + 1) (u + 1)))) (V + 1) [] = bitsW (V + 1) u)
    (sk : Nat -> List (Prod Nat Nat))
    (htv : Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk u)
      (Found.Pnp1261.v2 mw xw pg bw (pw 2 s) cw K u))
    (hzpc : fN xs k (Q + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St mw xw pg bw cw (u + 1)).pc)
    (hle : binV (fN xs k (Q + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hf1 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hl0 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).2 w')
    (hl1 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)) + 1)) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).2 w')
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true)
    (hsk : forall v, v <= u + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K v)
    (hwV : u + 1 < pw 2 V)
    (hb : bw <= pw 2 s)
    (ff : Nat -> List Bool)
    (h0f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk mw xw pg bw s cw r (u + 1)))
    (hkv : forall r, r < T -> kk mw xw pg bw s cw r (u + 1) < pw 2 (V + 1))
    (h1f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = ff r)
    (hff : forall r, r < T -> binV (ff r) = binV (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw r (u + 1))))
    (hT : Found.Pnp1812.TabH xs k (V + 1) K C0 Ps (fN xs k Q (V + 1) 0) mw xw pg bw s cw (u + 1))
    (hRo : forall r, r < T -> (Found.Pnp1244.St mw xw pg bw cw (u + 1 + 1)).regs r =
      (irunW m xs Pg b c).regs r ++ Found.Pnp671.bot (pw 2 s) ((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs r))
    (recs : List (List Bool))
    (hrec : forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i))
        (clmB V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length - beta mw xw pg bw (pw 2 s) cw i (u + 1))) i)
        (fun j => nthL recs (8 * i + j)))
    (hfld : forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) :
    HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg Q c :=
  Found.Pnp1854.honI_oneR xs k s V T K Q C0 C1 Ps P1 P2 psK psC mw xw pg bw cw u m b ps psPd Pg c hu hj hd ((Found.Pnp1838.pc_cellR xs k (V + 1) K Ps ps sk mw xw pg bw (pw 2 s) cw u htv).trans hzpc.symm) hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hwV hb ff h0f hkv h1f hff hT hRo recs hrec hfld

theorem honI_pdR (xs : List (List Bool))
    (k s V T K Q : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (mw : Nat)
    (xw : List (List Bool))
    (pg : List IIns)
    (bw : Nat)
    (cw : Cfg)
    (u : Nat)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (c : Cfg)
    (hu : u + 1 < pw 2 (V + 1))
    (hj : fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1))
    (hdd : binV (fN xs k Q (V + 1) 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q (V + 1) 0))) (V + 1) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (htv : Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk u)
      (Found.Pnp1261.v2 mw xw pg bw (pw 2 s) cw K u))
    (hzpc : fN xs k (Q + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St mw xw pg bw cw (u + 1)).pc)
    (hle : binV (fN xs k (Q + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hf1 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hl0 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).2 w')
    (hl1 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)) + 1)) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).2 w')
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true)
    (hsk : forall v, v <= u + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K v)
    (hwV : u + 1 < pw 2 V)
    (hb : bw <= pw 2 s)
    (ff : Nat -> List Bool)
    (h0f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk mw xw pg bw s cw r (u + 1)))
    (hkv : forall r, r < T -> kk mw xw pg bw s cw r (u + 1) < pw 2 (V + 1))
    (h1f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = ff r)
    (hff : forall r, r < T -> binV (ff r) = binV (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw r (u + 1))))
    (hT : Found.Pnp1812.TabH xs k (V + 1) K C0 Ps (fN xs k Q (V + 1) 0) mw xw pg bw s cw (u + 1))
    (hRo : forall r, r < T -> (Found.Pnp1244.St mw xw pg bw cw (u + 1 + 1)).regs r =
      (irunW m xs Pg b c).regs r ++ Found.Pnp671.bot (pw 2 s) ((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs r))
    (recs : List (List Bool))
    (hrec : forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i))
        (clmB V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length - beta mw xw pg bw (pw 2 s) cw i (u + 1))) i)
        (fun j => nthL recs (8 * i + j)))
    (hfld : forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) :
    HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg Q c :=
  honI_pcRR xs k s V T K Q C0 C1 Ps P1 P2 psK psC mw xw pg bw cw u m b ps psPd Pg c hu hj (Found.Pnp1814.pd_cell xs k (V + 1) Q u psPd ((congrArg binV hj).trans (binV_bitsW (V + 1) (u + 1) hu)) hdd) sk htv hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hwV hb ff h0f hkv h1f hff hT hRo recs hrec hfld

theorem honI_goalR (xs : List (List Bool))
    (k s V T K Q : Nat)
    (C0 C1 Ps P1 P2 psK psC : Nat -> List Bool)
    (mw : Nat)
    (xw : List (List Bool))
    (pg : List IIns)
    (bw : Nat)
    (cw : Cfg)
    (u : Nat)
    (m b : Nat)
    (ps psPd : List Bool)
    (Pg : List IIns)
    (c : Cfg)
    (hu : u + 1 < pw 2 (V + 1))
    (hj : fN xs k Q (V + 1) 0 = bitsW (V + 1) (u + 1))
    (hdd : binV (fN xs k Q (V + 1) 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q (V + 1) 0))) (V + 1) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (htv : Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (V + 1) K Ps (Found.Pnp1502.pcTab xs k (V + 1) ps) sk u)
      (Found.Pnp1261.v2 mw xw pg bw (pw 2 s) cw K u))
    (hzpc : fN xs k (Q + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St mw xw pg bw cw (u + 1)).pc)
    (hle : binV (fN xs k (Q + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : binV (rdL xs k (binV (rA ps (fN xs k Q (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b c).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta mw xw pg bw (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hf1 : forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) (u + 1)))) (V + 1) [])) = true)
    (hl0 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 0).2 w')
    (hl1 : forall i, i < T -> forall w',
      LCk (touchS mw xw pg bw (pw 2 s) cw i (segI (pw 2 s) (beta mw xw pg bw (pw 2 s) cw i (u + 1)) + 1)) (u + 1)
        (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC (u + 1) i 1).2 w')
    (hok : forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k Q (V + 1) 0) = true)
    (hsk : forall v, v <= u + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT mw xw pg bw (pw 2 s) cw K v)
    (hwV : u + 1 < pw 2 V)
    (hb : bw <= pw 2 s)
    (ff : Nat -> List Bool)
    (h0f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk mw xw pg bw s cw r (u + 1)))
    (hkv : forall r, r < T -> kk mw xw pg bw s cw r (u + 1) < pw 2 (V + 1))
    (h1f : forall r, r < T -> rdL xs k (Q + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = ff r)
    (hff : forall r, r < T -> binV (ff r) = binV (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw r (u + 1))))
    (F : Nat -> Nat -> List Bool)
    (hG : forall r, r < K -> Found.Pnp1807.TabS xs k (V + 1) (C0 r) (Ps r) (fN xs k Q (V + 1) 0) mw xw pg bw (pw 2 s) cw r (u + 1)
      (binV (F r 1)) (binV (F r 0)))
    (hfk : forall r, r < K -> F r 0 = bitsW (V + 1) (kk mw xw pg bw s cw r (u + 1)))
    (hkk : forall r, r < K -> kk mw xw pg bw s cw r (u + 1) < pw 2 (V + 1))
    (hRo : forall r, r < T -> (Found.Pnp1244.St mw xw pg bw cw (u + 1 + 1)).regs r =
      (irunW m xs Pg b c).regs r ++ Found.Pnp671.bot (pw 2 s) ((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs r))
    (recs : List (List Bool))
    (hrec : forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i))
        (clmB V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 mw xw pg bw (pw 2 s) cw (u + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw i (u + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length - beta mw xw pg bw (pw 2 s) cw i (u + 1))) i)
        (fun j => nthL recs (8 * i + j)))
    (hfld : forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) :
    HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg Q c :=
  honI_pdR xs k s V T K Q C0 C1 Ps P1 P2 psK psC mw xw pg bw cw u m b ps psPd Pg c hu hj hdd sk htv hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hwV hb ff h0f hkv h1f hff (Found.Pnp1839.tabH_goal xs k (V + 1) K C0 Ps (fN xs k Q (V + 1) 0) mw xw pg bw s cw (u + 1) F hG hfk hkk) hRo recs hrec hfld

theorem honI_coneR (xs : List (List Bool))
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
    (F : Nat -> Nat -> Nat -> List Bool)
    (hG : forall ix, ix < L.length -> forall r, r < K -> Found.Pnp1807.TabS xs k (V + 1) (C0 r) (Ps r) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) mw xw pg bw (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1)
      (binV ((F ix) r 1)) (binV ((F ix) r 0)))
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (F ix) r 0 = bitsW (V + 1) (kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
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
  fun ix hi => honI_goalR xs k s V T K (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) C0 C1 Ps P1 P2 psK psC mw xw pg bw cw (Found.Pnp1726.nthN L ix) m b ps psPd Pg (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St mw xw pg bw cw (Found.Pnp1726.nthN L ix + 1))) (hu ix hi) (hj ix hi) (hdd ix hi) sk (htv ix hi) (hzpc ix hi) (hle ix hi) (hE ix hi) hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 (hf0 ix hi) (hf1 ix hi) (hl0 ix hi) (hl1 ix hi) (hok ix hi) (hsk ix hi) (hwV ix hi) hb (ff ix) (h0f ix hi) (hkv ix hi) (h1f ix hi) (hff ix hi) (F ix) (hG ix hi) (hfk ix hi) (hkk ix hi) (hRo ix hi) (R ix) (hrec ix hi) (hfld ix hi)

theorem honI_coneRB (xs : List (List Bool))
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
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (V + 1) (beta mw xw pg bw (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (F : Nat -> Nat -> Nat -> List Bool)
    (hG : forall ix, ix < L.length -> forall r, r < K -> Found.Pnp1807.TabS xs k (V + 1) (C0 r) (Ps r) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) mw xw pg bw (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1)
      (binV ((F ix) r 1)) (binV ((F ix) r 0)))
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (F ix) r 0 = bitsW (V + 1) (kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk mw xw pg bw s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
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
  honI_coneR xs k s V T K L Q0 C0 C1 Ps P1 P2 psK psC mw xw pg bw cw m b ps psPd Pg (fun ix hi => Nat.lt_of_lt_of_le (hN ix hi) (Found.Pnp1481.pw_succ_le V)) hj hdd sk htv hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hN hb ff h0f (fun ix hi r hr => hkk ix hi r (hTK r hr)) h1f hff F hG hfk hkk hRo R hrec hfld

theorem honI_coneRS (xs : List (List Bool))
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
      (Found.Pnp1261.v2 m xs Pg b (pw 2 s) cw K (Found.Pnp1726.nthN L ix)))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs Pg b (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = true)
    (hsk : forall ix, ix < L.length -> forall v, v <= (Found.Pnp1726.nthN L ix) + 1 -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT m xs Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 V)
    (hb : b <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (V + 1) (beta m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (F : Nat -> Nat -> Nat -> List Bool)
    (hG : forall ix, ix < L.length -> forall r, r < K -> Found.Pnp1807.TabS xs k (V + 1) (C0 r) (Ps r) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1)
      (binV ((F ix) r 1)) (binV ((F ix) r 0)))
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (F ix) r 0 = bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB V (cl1 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneRB xs k s V T K L Q0 C0 C1 Ps P1 P2 psK psC m xs Pg b cw m b ps psPd Pg hj hdd sk htv hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hN hb ff h0f h1f hff F hG hfk hkk (fun ix _ r _ => Found.Pnp1844.ro_eq m xs Pg b s _ hsz (Found.Pnp1726.nthN L ix) r) R hrec hfld

theorem honI_coneRI (xs : List (List Bool))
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
      (Found.Pnp1261.v2 m xs Pg b (pw 2 s) cw K v))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0 = bitsW (V + 1) (Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + 1 * (V + 1)) (V + 1) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0))) (V + 1) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (V + 1))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs Pg b (pw 2 s) cw i v < pw 2 (s + (V + 1)))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (V + 1) ((Found.Pnp1726.nthN L ix) + 1)))) (V + 1) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (V + 1) (V + 1) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (V + 1) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) 0) = true)
    (hHt : forall v, v <= J -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (V + 1) (V + 1)) v =
      Found.Pnp1254.skT m xs Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 V)
    (hb : b <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (V + 1) (beta m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (Fn : Nat -> Nat -> Nat -> List Bool)
    (Qg : Nat -> Nat)
    (hGQ : forall v, 1 <= v -> v <= J -> forall r, r < K -> Found.Pnp1807.TabS xs k (V + 1) (C0 r) (Ps r) (fN xs k (Qg v) (V + 1) 0) m xs Pg b (pw 2 s) cw r v
      (binV (Fn v r 1)) (binV (Fn v r 0)))
    (hjg : forall v, 1 <= v -> v <= J -> fN xs k (Qg v) (V + 1) 0 = bitsW (V + 1) v)
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (Fn (Found.Pnp1726.nthN L ix + 1)) r 0 = bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB V (cl0 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB V (cl1 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl0 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skHi s (V + 1) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec V (cl1 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (V + 1) [])
        (skLo s (V + 1) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (V + 1) (((Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneRS xs k s V T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg hj hdd sk (fun ix hi => hTt _ (Nat.lt_of_succ_le (hLe ix hi))) hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok (fun ix hi v hv => hHt v (Nat.le_trans hv (hLe ix hi))) hN hb ff h0f h1f hff (fun ix => Fn (Found.Pnp1726.nthN L ix + 1)) (fun ix hi r hr => by rw [hj ix hi, <- hjg _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi)]; exact hGQ _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi) r hr) hfk hkk hsz R hrec hfld

theorem honI_coneRW (xs : List (List Bool))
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
      (Found.Pnp1261.v2 m xs Pg b (pw 2 s) cw K v))
    (hzpc : forall ix, ix < L.length -> fN xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) (Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).pc)
    (hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length)
    (hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (2 * (h + 1)))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs Pg b (pw 2 s) cw i v < pw 2 (s + (2 * (h + 1))))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hf0 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (2 * (h + 1)) ((Found.Pnp1726.nthN L ix) + 1)))) (2 * (h + 1)) [])) = true)
    (hf1 : forall ix, ix < L.length -> forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (2 * (h + 1)) ((Found.Pnp1726.nthN L ix) + 1)))) (2 * (h + 1)) [])) = true)
    (hl0 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 0).2 w')
    (hl1 : forall ix, ix < L.length -> forall i, i < T -> forall w',
      LCk (touchS m xs Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)) + 1)) ((Found.Pnp1726.nthN L ix) + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC ((Found.Pnp1726.nthN L ix) + 1) i 1).2 w')
    (hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (2 * (h + 1)) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = true)
    (hHt : forall v, v <= J -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) v =
      Found.Pnp1254.skT m xs Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 (2 * h + 1))
    (hb : b <= pw 2 s)
    (ff : Nat -> Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + (2 + 8 * T + 2 * r + 0) * (2 * (h + 1))) (2 * (h + 1)) [] =
      bitsW (2 * (h + 1)) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + (2 + 8 * T + 2 * r + 1) * (2 * (h + 1))) (2 * (h + 1)) [] = (ff ix) r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV ((ff ix) r) = binV (skLo s (2 * (h + 1)) (beta m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (Fn : Nat -> Nat -> Nat -> List Bool)
    (Qg : Nat -> Nat)
    (hGQ : forall v, 1 <= v -> v <= J -> forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (C0 r) (Ps r) (fN xs k (Qg v) (2 * (h + 1)) 0) m xs Pg b (pw 2 s) cw r v
      (binV (Fn v r 1)) (binV (Fn v r 0)))
    (hjg : forall v, 1 <= v -> v <= J -> fN xs k (Qg v) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) v)
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (Fn (Found.Pnp1726.nthN L ix + 1)) r 0 = bitsW (2 * (h + 1)) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (2 * (h + 1)))
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hrec : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1676.RecOk (clmB (2 * h + 1) (cl0 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (clmB (2 * h + 1) (cl1 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i))
        (rdL xs k (binV (rA (P1 i) (sdec (2 * h + 1) (cl0 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (2 * (h + 1)) [])
        (skHi s (2 * (h + 1)) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1)))
        (rdL xs k (binV (rA (P1 i) (sdec (2 * h + 1) (cl1 m xs Pg b (pw 2 s) cw ((Found.Pnp1726.nthN L ix) + 1) i)))) (2 * (h + 1)) [])
        (skLo s (2 * (h + 1)) (beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) ((fun i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs Pg b cw ((Found.Pnp1726.nthN L ix) + 1)).regs i).length - beta m xs Pg b (pw 2 s) cw i ((Found.Pnp1726.nthN L ix) + 1))) i)
        (fun j => nthL (R ix) (8 * i + j)))
    (hfld : forall ix, ix < L.length -> forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * i) (2 * (h + 1)) j = nthL (R ix) (8 * i + j)) :
    forall ix, ix < L.length -> HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  honI_coneRI xs k s (2 * h + 1) T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg hj hdd sk J hLe hTt hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hHt hN hb ff h0f h1f hff Fn Qg hGQ hjg hfk hkk hsz R hrec hfld

end Found.Pnp1855

#print axioms Found.Pnp1855.honI_pcRR
#print axioms Found.Pnp1855.honI_pdR
#print axioms Found.Pnp1855.honI_goalR
#print axioms Found.Pnp1855.honI_coneR
#print axioms Found.Pnp1855.honI_coneRB
#print axioms Found.Pnp1855.honI_coneRS
#print axioms Found.Pnp1855.honI_coneRI
#print axioms Found.Pnp1855.honI_coneRW
