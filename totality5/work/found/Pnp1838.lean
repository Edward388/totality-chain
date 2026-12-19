/-
  T330 piece 1838. found/Pnp1838 -- the pc fact of an item from read agreement of its predecessor
  (route (a)-2, PNP_MAP note 91 progress 495, completeness step H9d1e25-7c): the induction over the goal
  block carries for the nodes below only read agreement RdV (Pnp1786) of the table value with the true
  value, not equality. The first component of RdV is the pc, so the pc cell of node u already reads the
  true pc after block u (pc_cellR), and honI_pc (Pnp1837) holds with RdV in place of equality (honI_pcR).

  pc_cellR, honI_pcR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1837
import found.Pnp1786

namespace Found.Pnp1838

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

theorem pc_cellR (xs : List (List Bool)) (kk W K : Nat) (Ps : Nat -> List Bool) (ps : List Bool)
    (sk : Nat -> List (Prod Nat Nat)) (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg)
    (u : Nat) (h : Found.Pnp1786.RdV K (Found.Pnp1479.tv xs kk W K Ps (Found.Pnp1502.pcTab xs kk W ps) sk u)
      (Found.Pnp1261.v2 mw xw p b sz c K u)) :
    rdL xs kk (binV (rA ps (bitsW W u))) W [] = bitsW W (Found.Pnp1244.St mw xw p b c (u + 1)).pc :=
  Found.Pnp1813.cell_exact W _ _ (Found.Pnp1339.len_rdL xs kk _ W) h.1

theorem honI_pcR (xs : List (List Bool))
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
    (hW : s + 2 <= V + 1)
    (hS : pw 2 s < pw 2 (V + 1))
    (hL : forall i, i < T -> binV (bitsW (V + 1) (((Found.Pnp1244.St mw xw pg bw cw (u + 1)).regs i).length -
      beta mw xw pg bw (pw 2 s) cw i (u + 1))) <= pw 2 s) :
    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ Found.Pnp1653.AllW (V + 1) recs /\
      ((forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP Q (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) ->
      HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg Q c) :=
  Found.Pnp1836.honI_one xs k s V T K Q C0 C1 Ps P1 P2 psK psC mw xw pg bw cw u m b ps psPd Pg c hu hj hd ((pc_cellR xs k (V + 1) K Ps ps sk mw xw pg bw (pw 2 s) cw u htv).trans hzpc.symm) hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hsk hwV hb ff h0f hkv h1f hff hT hRo hW hS hL

end Found.Pnp1838

#print axioms Found.Pnp1838.pc_cellR
#print axioms Found.Pnp1838.honI_pcR
