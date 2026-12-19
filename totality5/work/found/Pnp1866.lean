/-
  T330 piece 1866. found/Pnp1866 -- the checker facts of the cone items at the node bits (route (a)-2,
  PNP_MAP note 91 progress 525, completeness step H9d1e25-8f): honI_coneA (Pnp1864) takes four
  checker facts read at the node field of each item (the predecessor cell, the pc bound, the record
  check okRC and the pc table cell). On the placed honest witness the node field is the node bits
  bitsW W (u + 1) and the pc field the true pc (z_node, z_pc, Pnp1853), so these facts are facts of the
  table at the node bits and of the true run only (honI_coneN): the predecessor cell of node u + 1
  holds u, the true pc is at most the program length, okRC passes at the node bits, and the pc table
  cell at the node bits decodes to the true pc after the block.

  honI_coneN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1864

namespace Found.Pnp1866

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

theorem honI_coneN (xs : List (List Bool))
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
    (hddN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix + 1) = binV (rdL xs k (binV (rA psPd (bitsW (2 * (h + 1)) (Found.Pnp1726.nthN L ix + 1)))) (2 * (h + 1)) []) + 1)
    (sk : Nat -> List (Prod Nat Nat))
    (J : Nat)
    (hLe : forall ix, ix < L.length -> Found.Pnp1726.nthN L ix + 1 <= J)
    (hTt : forall v, v < J -> Found.Pnp1786.RdV K (Found.Pnp1479.tv xs k (2 * (h + 1)) K Ps (Found.Pnp1502.pcTab xs k (2 * (h + 1)) ps) sk v)
      (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) cw K v))
    (hpcW : forall ix, ix < L.length -> (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc < pw 2 (2 * (h + 1)))
    (hleN : forall ix, ix < L.length -> (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc <= Pg.length)
    (hEN : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (bitsW (2 * (h + 1)) (Found.Pnp1726.nthN L ix + 1)))) (2 * (h + 1)) []) =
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
    (hokN : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (2 * (h + 1)) (C0 i) (C1 i) (Ps i) (bitsW (2 * (h + 1)) (Found.Pnp1726.nthN L ix + 1)) = true)
    (hHt : forall v, v <= J -> Found.Pnp1387.skH s K (Found.Pnp1415.tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) v =
      Found.Pnp1254.skT m xs0 Pg b (pw 2 s) cw K v)
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 (2 * h + 1))
    (hb : b <= pw 2 s)
    (Fn : Nat -> Nat -> Nat -> List Bool)
    (Qg : Nat -> Nat)
    (hGQ : forall v, 1 <= v -> v <= J -> forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (C0 r) (Ps r) (fN xs k (Qg v) (2 * (h + 1)) 0) m xs0 Pg b (pw 2 s) cw r v
      (binV (Fn v r 1)) (binV (Fn v r 0)))
    (hjg : forall v, 1 <= v -> v <= J -> fN xs k (Qg v) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) v)
    (hfk : forall ix, ix < L.length -> forall r, r < K -> (Fn (Found.Pnp1726.nthN L ix + 1)) r 0 = bitsW (2 * (h + 1)) (kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1)))
    (hkk : forall ix, ix < L.length -> forall r, r < K -> kk m xs0 Pg b s cw r ((Found.Pnp1726.nthN L ix) + 1) < pw 2 (2 * (h + 1)))
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hsz : m + b <= pw 2 s)
    (hS : pw 2 s < pw 2 (2 * (h + 1)))
    (hW : s + 2 <= (2 * (h + 1)))
    (N : Nat)
    (g : Nat -> Bool)
    (cs : List (Prod Nat (List Bool)))
    (cnt : List Bool)
    (hcnt : cnt.length = (2 * (h + 1)))
    (hNb : Q0 + (1 + L.length * (2 + 10 * T)) * (2 * (h + 1)) <= N) :
    Exists fun R : Nat -> List (List Bool) => (forall ix, (R ix).length = 8 * T) /\
      ((forall p, p < N -> strAt xs k p = some (putAll cs (putFs Q0 (2 * (h + 1)) (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b cw L) i) T) L.length) g) p)) ->
      (forall p, Q0 <= p -> p < Q0 + (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b cw L) i) T) L.length).length * (2 * (h + 1)) -> AllOut p cs) ->
      forall ix, ix < L.length -> fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) (Found.Pnp1726.nthN L ix + 1) /\
      HonI xs k s (2 * (h + 1)) T m b ps psPd C0 C1 Ps psK P1 P2 P1 C0 Ps psK P1 C0 Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)))) :=
  by
  obtain ⟨R, hR, hA, hRT⟩ := Found.Pnp1858.recs_cone m xs0 Pg b s (2 * (h + 1)) T cw (2 * h + 1) L L.length
    (fun ix i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).regs i).length -
      beta m xs0 Pg b (pw 2 s) cw i (Found.Pnp1726.nthN L ix + 1))) hb h1 hW hS hB
    (fun ix _ i _ => Found.Pnp1710.win_hL m xs0 Pg b s (2 * (h + 1)) cw i (Found.Pnp1726.nthN L ix + 1) hS)
  refine ⟨R, hR, fun hs ho => ?_⟩
  have Z := fun ix t (hi : ix < L.length) (ht : t < 2 + 10 * T) => Found.Pnp1853.z_at xs k N (2 * (h + 1)) T g cs cnt L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0
    hs hcnt hR hA (fun ix r e => by cases e <;> exact Found.Pnp1385.len_bitsW (2 * (h + 1)) _) ho hNb ix t hi ht
  have hnode := fun ix (hi : ix < L.length) => Found.Pnp1853.z_node xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0 Z ix hi
  have hpcf := fun ix (hi : ix < L.length) => Found.Pnp1853.z_pc xs k (2 * (h + 1)) T L (fun ix => (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)).pc) R (roZ h s m xs0 Pg b cw L) L.length Q0 Z ix hi
  have hv : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix + 1) < pw 2 (2 * (h + 1)) := fun ix hi =>
    Nat.lt_of_lt_of_le (hN ix hi) (Found.Pnp1481.pw_succ_le (2 * h + 1))
  have hdd : forall ix, ix < L.length -> binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) + 1 := by
    intro ix hi
    rw [hnode ix hi, Found.Pnp1385.binV_bitsW (2 * (h + 1)) _ (hv ix hi)]
    exact hddN ix hi
  have hle : forall ix, ix < L.length -> binV (fN xs k ((Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length := by
    intro ix hi
    rw [hpcf ix hi, Found.Pnp1385.binV_bitsW (2 * (h + 1)) _ (hpcW ix hi)]
    exact hleN ix hi
  have hok : forall ix, ix < L.length -> forall i, i < T -> okRC xs k (2 * (h + 1)) (C0 i) (C1 i) (Ps i) (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = true := by
    intro ix hi
    rw [hnode ix hi]
    exact hokN ix hi
  have hE : forall ix, ix < L.length -> binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) =
      Found.Pnp1304.mnL (irunW m xs Pg b (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b cw (Found.Pnp1726.nthN L ix + 1)))).pc Pg.length := by
    intro ix hi
    rw [hnode ix hi]
    exact hEN ix hi
  exact fun ix hi => ⟨hnode ix hi, Found.Pnp1861.honI_coneZ0 xs xs0 h k s T K L Q0 C0 C1 Ps P1 P2 psK psC cw m b ps psPd Pg hdd sk J hLe hTt hle hE hTK hn1 hn2 hv1 hv2 h1 hB hC0 hC1 hf0 hf1 hl0 hl1 hok hHt hN hb Fn Qg hGQ hjg hfk hkk hrk hsz R hS hR hRT Z ix hi⟩

end Found.Pnp1866

#print axioms Found.Pnp1866.honI_coneN
