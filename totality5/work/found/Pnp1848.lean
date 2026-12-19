/-
  T330 piece 1848. found/Pnp1848 -- the cone items at the checker's width (route (a)-2, PNP_MAP note 91
  progress 505, completeness step H9d1e25-7m): the soundness step reads cells of width 2 h. With
  h = h' + 1 the width 2 (h' + 1) is (2 h' + 1) + 1 by computation, so honI_coneG (Pnp1847) at
  V = 2 h' + 1 is the statement at width 2 (h' + 1) (honI_coneW).

  honI_coneW.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1847

namespace Found.Pnp1848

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

theorem honI_coneW (xs : List (List Bool))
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
    (ff : Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + (2 + 8 * T + 2 * r + 0) * (2 * (h + 1))) (2 * (h + 1)) [] =
      bitsW (2 * (h + 1)) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + (2 + 8 * T + 2 * r + 1) * (2 * (h + 1))) (2 * (h + 1)) [] = ff r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV (ff r) = binV (skLo s (2 * (h + 1)) (beta m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (Fn : Nat -> Nat -> Nat -> List Bool)
    (Qg : Nat -> Nat)
    (hGQ : forall v, 1 <= v -> v <= J -> forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (C0 r) (Ps r) (fN xs k (Qg v) (2 * (h + 1)) 0) m xs Pg b (pw 2 s) cw r v
      (binV (Fn v r 1)) (binV (Fn v r 0)))
    (hjg : forall v, 1 <= v -> v <= J -> fN xs k (Qg v) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) v)
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (Fn (Found.Pnp1726.nthN L ix + 1)) r 0 = bitsW (2 * (h + 1)) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (2 * (h + 1)))
    (hsz : m + b <= pw 2 s)
    (hW : s + 2 <= 2 * (h + 1))
    (hS : pw 2 s < pw 2 (2 * (h + 1))) :
    forall ix, ix < L.length ->    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ Found.Pnp1653.AllW (2 * (h + 1)) recs /\
      ((forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * i) (2 * (h + 1)) j = nthL recs (8 * i + j)) ->
      HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)))) :=
  Found.Pnp1847.honI_coneG xs k s (2 * h + 1) T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg hj hdd sk J hLe hTt hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hHt hN hb ff h0f h1f hff Fn Qg hGQ hjg hfk hkk hsz hW hS

end Found.Pnp1848

#print axioms Found.Pnp1848.honI_coneW
