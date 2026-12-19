/-
  T330 piece 1867. found/Pnp1867 -- the cone items from facts of every node up to the goal (route
  (a)-2, PNP_MAP note 91 progress 526, completeness step H9d1e25-8g): the checker and table facts that
  honI_coneN (Pnp1866) takes per cone item depend on the item only through its node u + 1, and every
  cone node is at most J (hLe). So they follow from one fact hF about every node v with 1 <= v <= J
  (honI_coneF), which is the form the induction over the goal block gives (ind_frameT, Pnp1790).

  honI_coneF.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1866

namespace Found.Pnp1867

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

theorem honI_coneF (xs : List (List Bool))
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
    (hTt : forall v, v < J -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (2 * (h + 1)) K Ps (Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps) sk v)
      (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) cw K v))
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
    (Fn : Nat -> Nat -> Nat -> List Bool)
    (Qg : Nat -> Nat)
    (hGQ : forall v, 1 <= v -> v <= J -> forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (C0 r) (Ps r) (fN xs k (Qg v) (2 * (h + 1)) 0) m xs0 Pg b (pw 2 s) cw r v
      (binV (Fn v r 1)) (binV (Fn v r 0)))
    (hjg : forall v, 1 <= v -> v <= J -> fN xs k (Qg v) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) v)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hsz : m + b <= pw 2 s)
    (hS : pw 2 s < pw 2 (2 * (h + 1)))
    (hW : s + 2 <= (2 * (h + 1)))
    (N : Nat)
    (g : Nat -> Bool)
    (cs : List (Prod Nat (List Bool)))
    (cnt : List Bool)
    (hcnt : cnt.length = (2 * (h + 1)))
    (hNb : Q0 + (1 + L.length * (2 + 10 * T)) * (2 * (h + 1)) <= N)
    (hF : forall v, 1 <= v -> v <= J ->
      (v = binV (rdL xs k (binV (rA psPd (bitsW (2 * (h + 1)) v))) (2 * (h + 1)) []) + 1) /\
      ((Found.Pnp1244.St m xs0 Pg b cw v).pc < pw 2 (2 * (h + 1))) /\
      ((Found.Pnp1244.St m xs0 Pg b cw v).pc <= Pg.length) /\
      (binV (rdL xs k (binV (rA ps (bitsW (2 * (h + 1)) v))) (2 * (h + 1)) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw v))).pc Pg.length) /\
      (forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 0)) (bitsW (2 * (h + 1)) v))) (2 * (h + 1)) [])) = true) /\
      (forall i, i < T ->
      Found.Pnp1359.optB (fixC (rdL xs k (binV (rA (psC (2 * i + 1)) (bitsW (2 * (h + 1)) v))) (2 * (h + 1)) [])) = true) /\
      (forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i v))) v
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC v i 0).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC v i 0).2 w') /\
      (forall i, i < T -> forall w',
      LCk (touchS m xs0 Pg b (pw 2 s) cw i (segI (pw 2 s) (beta m xs0 Pg b (pw 2 s) cw i v) + 1)) v
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC v i 1).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) psC v i 1).2 w') /\
      (forall i, i < T -> okRC xs k (2 * (h + 1)) (C0 i) (C1 i) (Ps i) (bitsW (2 * (h + 1)) v) = true) /\
      (forall r, r < K -> (Fn v) r 0 = bitsW (2 * (h + 1)) (kk m xs0 Pg b s cw r v)) /\
      (forall r, r < K -> kk m xs0 Pg b s cw r v < pw 2 (2 * (h + 1)))) :
    Exists fun R : Nat -> List (List Bool) => (forall ix, (R ix).length = 8 * T) /\
      ((forall p, p < N -> strAt xs k p = some (putAll cs (putFs Q0 (2 * (h + 1)) (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b cw L) i) T) L.length) g) p)) ->
      (forall p, Q0 <= p -> p < Q0 + (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b cw L) i) T) L.length).length * (2 * (h + 1)) -> AllOut p cs) ->
      forall ix, ix < L.length -> fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) (Found.Pnp1726.nthN L ix + 1) /\
      HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)))) :=
  Found.Pnp1866.honI_coneN xs xs0 h k s T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); (hq).1) sk J hLe hTt (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); ((hq).2).1) (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); (((hq).2).2).1) (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); ((((hq).2).2).2).1) hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); (((((hq).2).2).2).2).1) (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); ((((((hq).2).2).2).2).2).1) (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); (((((((hq).2).2).2).2).2).2).1) (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); ((((((((hq).2).2).2).2).2).2).2).1) (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); (((((((((hq).2).2).2).2).2).2).2).2).1) hHt hN hb Fn Qg hGQ hjg (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); ((((((((((hq).2).2).2).2).2).2).2).2).2).1) (fun ix hi => let hq := hF _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi); ((((((((((hq).2).2).2).2).2).2).2).2).2).2) hrk hsz hS hW N g cs cnt hcnt hNb

end Found.Pnp1867

#print axioms Found.Pnp1867.honI_coneF
