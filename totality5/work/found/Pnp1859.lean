/-
  T330 piece 1859. found/Pnp1859 -- the cone items over the honest witness fields (route (a)-2, PNP_MAP
  note 91 progress 517, completeness step H9d1e25-7x): the honest item i carries its node code, the true
  pc after its block, its record list R i and the readouts roZ (the key code and the W-bit code of the
  low part of the window start). With Z, the read-back of these item fields (z_at, Pnp1853), the field
  hypotheses of honI_coneRW (Pnp1855) follow (z_node, z_pc, z_rec, z_ro), the second readout value is
  the low part itself (binV_bitsW, binV_lt), and the record checks over the table reads follow from the
  record checks over the true high parts (rec_tab, Pnp1857) (honI_coneZ).

  roZ, honI_coneZ.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1855
import found.Pnp1853
import found.Pnp1857
import found.Pnp1373

namespace Found.Pnp1859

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

/-- The readout fields of item ix: the key code and the W-bit code of the low part of the window start. -/
def roZ (h s m : Nat) (xs : List (List Bool)) (Pg : List IIns) (b : Nat) (cw : Cfg) (L : List Nat) (ix r : Nat) :
    Nat -> List Bool
  | 0 => bitsW (2 * (h + 1)) (kk m xs Pg b s cw r (Found.Pnp1726.nthN L ix + 1))
  | _ + 1 => bitsW (2 * (h + 1)) (binV (skLo s (2 * (h + 1)) (beta m xs Pg b (pw 2 s) cw r (Found.Pnp1726.nthN L ix + 1))))

theorem honI_coneZ (xs : List (List Bool))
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
      (Found.Pnp1261.v2 m xs Pg b (pw 2 s) cw K v))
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
    (Fn : Nat -> Nat -> Nat -> List Bool)
    (Qg : Nat -> Nat)
    (hGQ : forall v, 1 <= v -> v <= J -> forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (C0 r) (Ps r) (fN xs k (Qg v) (2 * (h + 1)) 0) m xs Pg b (pw 2 s) cw r v
      (binV (Fn v r 1)) (binV (Fn v r 0)))
    (hjg : forall v, 1 <= v -> v <= J -> fN xs k (Qg v) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) v)
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (Fn (Found.Pnp1726.nthN L ix + 1)) r 0 = bitsW (2 * (h + 1)) (kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (2 * (h + 1)))
    (hsz : m + b <= pw 2 s)
    (R : Nat -> List (List Bool))
    (hS : pw 2 s < pw 2 (2 * (h + 1)))
    (hR : forall ix, (R ix).length = 8 * T)
    (hRT : forall ix, ix < L.length -> forall i, i < T -> Found.Pnp1857.RecT m xs Pg b s (2 * (h + 1)) (2 * h + 1) cw (Found.Pnp1726.nthN L ix + 1)
      (fun i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)).regs i).length - beta m xs Pg b (pw 2 s) cw i (Found.Pnp1726.nthN L ix + 1))) (R ix) i)
    (Z : forall ix t, ix < L.length -> t < 2 + 10 * T -> rdL xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T + t * (2 * (h + 1))) (2 * (h + 1)) [] =
      nthL (itemF (2 * (h + 1)) (Found.Pnp1726.nthN L ix) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc (R ix) (roZ h s m xs Pg b cw L ix) T) t) :
    forall ix, ix < L.length -> HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1))) :=
  Found.Pnp1855.honI_coneRW xs h k s T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg (fun ix hi => Found.Pnp1853.z_node xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs Pg b cw L) L.length Q0 Z ix hi) hdd sk J hLe hTt (fun ix hi => Found.Pnp1853.z_pc xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs Pg b cw L) L.length Q0 Z ix hi) hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hHt hN hb (fun ix r => bitsW (2 * (h + 1)) (binV (skLo s (2 * (h + 1)) (beta m xs Pg b (pw 2 s) cw r (Found.Pnp1726.nthN L ix + 1))))) (fun ix hi r hr => Found.Pnp1853.z_ro xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs Pg b cw L) L.length Q0 Z hR ix hi r 0 hr (Nat.zero_lt_succ 1)) (fun ix hi r hr => Found.Pnp1853.z_ro xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs Pg b cw L) L.length Q0 Z hR ix hi r 1 hr (Nat.lt_succ_self 1)) (fun ix _ r _ => binV_bitsW (2 * (h + 1)) _ (Nat.lt_of_lt_of_le (Found.Pnp1373.binV_lt _) (by rw [Found.Pnp1703.len_skLo]; exact Nat.le_of_lt hS))) Fn Qg hGQ hjg hfk hkk hsz R (fun ix hi i hiT => Found.Pnp1857.rec_tab xs k psK P1 P2 s (2 * (h + 1)) K (2 * h + 1) m xs Pg b cw (Found.Pnp1726.nthN L ix + 1) _ (R ix) i (hTK i hiT) (hn1 i) (hn2 i) (hv1 i) (hv2 i) h1 (hB i) (hN ix hi) (fun v hv => hHt v (Nat.le_trans hv (hLe ix hi))) (hRT ix hi i hiT)) (fun ix hi => Found.Pnp1853.z_rec xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs Pg b cw L) L.length Q0 Z hR ix hi)

end Found.Pnp1859

#print axioms Found.Pnp1859.honI_coneZ
