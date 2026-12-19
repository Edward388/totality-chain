/-
  T330 piece 1846. found/Pnp1846 -- the cone items from the facts of the induction over the goal block
  (route (a)-2, PNP_MAP note 91 progress 503, completeness step H9d1e25-7k): every cone node lies at or
  below the goal node J. The induction (ind_frameT, Pnp1790) carries for the nodes up to J the true
  skeleton, read agreement of the table value with the true value, and the table facts that the goal
  checks of those nodes left at their node codes bitsW W v. With the honest node field of each item,
  these give the skeleton, read agreement and table hypotheses of honI_coneL (Pnp1845) (honI_coneI).

  honI_coneI.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1845

namespace Found.Pnp1846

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

theorem honI_coneI (xs : List (List Bool))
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
    (J : Nat) (hLe : forall ix, ix < L.length -> Found.Pnp1726.nthN L ix + 1 <= J)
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
    (ff : Nat -> List Bool)
    (h0f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 0) * (V + 1)) (V + 1) [] =
      bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (h1f : forall ix, ix < L.length -> forall r, r < T -> rdL xs k ((Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) + (2 + 8 * T + 2 * r + 1) * (V + 1)) (V + 1) [] = ff r)
    (hff : forall ix, ix < L.length -> forall r, r < T -> binV (ff r) = binV (skLo s (V + 1) (beta m xs Pg b (pw 2 s) cw r ((Found.Pnp1726.nthN L ix) + 1))))
    (Fn : Nat -> Nat -> Nat -> List Bool)
    (hTg : forall v, 1 <= v -> v <= J -> forall r, r < K -> Found.Pnp1807.TabS xs k (V + 1) (C0 r) (Ps r) (bitsW (V + 1) v) m xs Pg b (pw 2 s) cw r v
      (binV (Fn v r 1)) (binV (Fn v r 0)))
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (Fn (Found.Pnp1726.nthN L ix + 1)) r 0 = bitsW (V + 1) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (V + 1))
    (hsz : m + b <= pw 2 s)
    (hW : s + 2 <= V + 1)
    (hS : pw 2 s < pw 2 (V + 1)) :
    forall ix, ix < L.length ->    Exists fun recs : List (List Bool) => recs.length = 8 * T /\ Found.Pnp1653.AllW (V + 1) recs /\
      ((forall i, i < T -> forall j, j < 8 ->
      fN xs k (itemP (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (V + 1) + 8 * (V + 1) * i) (V + 1) j = nthL recs (8 * i + j)) ->
      HonI xs k s (V + 1) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (V + 1) + ix * itemL (V + 1) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)))) :=
  Found.Pnp1845.honI_coneL xs k s V T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg hj hdd sk (fun ix hi => hTt _ (Nat.lt_of_succ_le (hLe ix hi))) hzpc hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok (fun ix hi v hv => hHt v (Nat.le_trans hv (hLe ix hi))) hN hb ff h0f h1f hff (fun ix => Fn (Found.Pnp1726.nthN L ix + 1)) (fun ix hi r hr => by rw [hj ix hi]; exact hTg _ (Nat.succ_le_succ (Nat.zero_le _)) (hLe ix hi) r hr) hfk hkk hsz hW hS

end Found.Pnp1846

#print axioms Found.Pnp1846.honI_coneI
