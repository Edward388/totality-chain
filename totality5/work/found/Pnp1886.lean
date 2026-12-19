/-
  T330 piece 1886. found/Pnp1886 -- the honest cone from the table facts for given records (route
  (a)-2, PNP_MAP note 91 progress 549, completeness step H9d1e25-9b): as honI_coneHT (Pnp1877) over
  honI_coneHNR (Pnp1885): with the records R fixed beforehand, the table facts TFH of every node up to
  J make the placed cone items honest (honI_coneHTR).

  honI_coneHTR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1885
import found.Pnp1877

namespace Found.Pnp1886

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
open Found.Pnp1653 (nthL AllW putFs)
open Found.Pnp1654 (putAll AllOut)
open Found.Pnp1850 (catF)
open Found.Pnp774 (strAt)
open Found.Pnp1849 (itemF)
open Found.Pnp1676 (RecOk)
open Found.Pnp1650 (HonI)
open Found.Pnp1359 (okRC)
open Found.Pnp1709 (sdec)
open Found.Pnp1705 (cl1)

open Found.Pnp1861 (roZ)

theorem honI_coneHTR (xs : List (List Bool))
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
    (sk : Nat -> List (Prod Nat Nat))
    (J : Nat)
    (hLe : forall ix, ix < L.length -> Found.Pnp1726.nthN L ix + 1 <= J)
    (hTK : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (hv1 : forall i, Found.Pnp676.val (P1 i) = Found.Pnp676.val (psK i) + s)
    (hv2 : forall i, Found.Pnp676.val (P2 i) = Found.Pnp676.val (psK i) + s + (2 * (h + 1)))
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) cw i v < pw 2 (s + (2 * (h + 1))))
    (hC0 : forall i, C0 i = psC (2 * i + 0))
    (hC1 : forall i, C1 i = psC (2 * i + 1))
    (hHt : forall v, v <= J -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) v =
      Found.Pnp1254.skT m xs0 Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 (2 * h + 1))
    (hb : b <= pw 2 s)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hS : pw 2 s < pw 2 (2 * (h + 1)))
    (hR : forall ix, (R ix).length = 8 * T)
    (hA : forall ix, Found.Pnp1653.AllW (2 * (h + 1)) (R ix))
    (hRT : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1857.RecT m xs0 Pg b s (2 * (h + 1)) (2 * h + 1) cw (Found.Pnp1726.nthN L ix + 1)
      (fun i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).regs i).length - beta m xs0 Pg b (pw 2 s) cw i (Found.Pnp1726.nthN L ix + 1))) (R ix) i)
    (N : Nat)
    (g : Nat -> Bool)
    (cs : List (Prod Nat (List Bool)))
    (cnt : List Bool)
    (hcnt : cnt.length = (2 * (h + 1)))
    (hNb : Q0 + (1 + L.length * (2 + 10 * T)) * (2 * (h + 1)) <= N)
    (hT : forall v, v <= J -> Found.Pnp1877.TFH xs xs0 h k s T K C0 C1 Ps psC cw m b ps psPd Pg sk v)
    (hP : Found.Pnp1516.ClosedP Pg)
    (hc : cw.pc <= Pg.length)
    (hPW : Pg.length < pw 2 (2 * (h + 1))) :
    (forall p, p < N -> strAt xs k p = some (putAll cs (putFs Q0 (2 * (h + 1)) (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b cw L) i) T) L.length) g) p)) ->
      (forall p, Q0 <= p -> p < Q0 + (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b cw L) i) T) L.length).length * (2 * (h + 1)) -> AllOut p cs) ->
      forall ix, ix < L.length -> fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) (Found.Pnp1726.nthN L ix + 1) /\
      HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  Found.Pnp1885.honI_coneHNR xs xs0 h k s T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg (fun ix hi => let q := (hT _ (hLe ix hi)).2 (Nat.succ_le_succ (Nat.zero_le _)); q.1) sk J hLe (fun v hv => (hT v (Nat.le_of_lt hv)).1) (fun _ _ => Found.Pnp1868.st_pcW m xs0 Pg b cw hP hc (2 * (h + 1)) hPW _) (fun _ _ => Found.Pnp1868.st_pc_le m xs0 Pg b cw hP hc _) (fun ix hi => Found.Pnp1868.pc_cellE m xs xs0 k (2 * (h + 1)) s ps Pg b cw hP hc hsz _ hrk (hT _ (hLe ix hi)).1.1) hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 (fun ix hi => let q := (hT _ (hLe ix hi)).2 (Nat.succ_le_succ (Nat.zero_le _)); q.2.1) (fun ix hi => let q := (hT _ (hLe ix hi)).2 (Nat.succ_le_succ (Nat.zero_le _)); q.2.2.1) (fun ix hi => let q := (hT _ (hLe ix hi)).2 (Nat.succ_le_succ (Nat.zero_le _)); q.2.2.2.1) (fun ix hi => let q := (hT _ (hLe ix hi)).2 (Nat.succ_le_succ (Nat.zero_le _)); q.2.2.2.2.1) (fun ix hi => let q := (hT _ (hLe ix hi)).2 (Nat.succ_le_succ (Nat.zero_le _)); q.2.2.2.2.2.1) hHt hN hb (fun ix hi => let q := (hT _ (hLe ix hi)).2 (Nat.succ_le_succ (Nat.zero_le _)); q.2.2.2.2.2.2.1) (fun v h1v hvJ => let q := (hT v hvJ).2 h1v; q.2.2.2.2.2.2.2) hrk hsz R hS hR hA hRT N g cs cnt hcnt hNb

end Found.Pnp1886

#print axioms Found.Pnp1886.honI_coneHTR
