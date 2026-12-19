/-
  T330 piece 1884. found/Pnp1884 -- the honest cone in the induction step (route (a)-2, PNP_MAP note
  91 progress 547, completeness step H9d1e25-8z): at the step for goal block j + 1, the table facts of
  every node v <= j + 1 on the block's witness string (tfh_step, Pnp1883) are the hypothesis of the
  honest cone honI_coneHT (Pnp1877) with J = j + 1 and the claim tables C0, C1 the even and odd slots
  of the goal check's claim table Wps. So the step gives the honest records R of the cone items (their
  fields placed in the witness string make every item honest, HonI) together with the table fact of
  node j + 1 on the reference list (cone_step).

  cone_step.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1883
import found.Pnp1877

namespace Found.Pnp1884
open Found.Pnp1653 (nthL AllW putFs)
open Found.Pnp1654 (putAll AllOut)
open Found.Pnp1850 (catF)
open Found.Pnp774 (strAt)
open Found.Pnp1849 (itemF)
open Found.Pnp1650 (HonI)
open Found.Pnp1861 (roZ)
open Found.Pnp1438 (itemL)
open Found.Pnp1249 (beta)

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp752 (V2)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1279 (lk CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP prC tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1433 (cfgD eqv_D blk_sound)
open Found.Pnp1437 (itemP)
open Found.Pnp1471 (Cof)
open Found.Pnp1479 (tv)
open Found.Pnp1502 (pcTab)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1528 (cI)
open Found.Pnp1498 (okOS out_F2S out_padS)
open Found.Pnp1362 (oC)
open Found.Pnp1339 (fldA)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp743 (rdC gLL)
open Found.Pnp731 (nthC)
open Found.Pnp1338 (decC)
open Found.Pnp1359 (lstC)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp750 (skN)
open Found.Pnp690 (look)
open Found.Pnp1279 (vw)
open Found.Pnp1259 (outL)
open Found.Pnp1261 (F2)
open Found.Pnp1475 (PadO)
open Found.Pnp1479 (tvF)
open Found.Pnp1495 (gLL_eq)
open Found.Pnp746 (winCfg)
open Found.Pnp1543 (SkEq)
open Found.Pnp1289 (rdL)
open Found.Pnp779 (onesL)
open Found.Pnp1353 (eqB)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1549 (accPc)

theorem cone_step (xs : List (List Bool))
    (xs0 : List (List Bool))
    (psPd : List Bool)
    (k h s K : Nat)
    (psK : Nat -> List Bool)
    (Ps : Nat -> List Bool)
    (ps : List Bool)
    (d : V2)
    (J : Nat -> Bool)
    (w : List (Prod Nat V2))
    (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) e.1)
    (Wps : Nat -> List Bool)
    (T : Nat)
    (hTc : T <= K)
    (hTn : T <= K)
    (hTK : T <= K)
    (Q j : Nat)
    (hj : binV (fN xs k Q (2 * (h + 1)) 0) = j + 1)
    (hW : 1 <= 2 * (h + 1))
    (hcov : CovW (prP K (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps)) J w (j + 1))
    (hall : forall j r e w', r < K -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * (h + 1)) 0))) (2 * (h + 1)) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * (h + 1)) []) = true)
    (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length)
    (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * (h + 1))
    (c : Cfg)
    (hc : forall r, r < T -> c.regs r = [])
    (hacc : allA xs k s (2 * (h + 1)) (fN xs k Q (2 * (h + 1)) 0) (itemP Q (2 * (h + 1))) (fun r => Wps (2 * r + 0))
      (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true)
    (m b : Nat)
    (Pg : List IIns)
    (hrk : Found.Pnp1860.RdK Pg xs xs0)
    (hP : ClosedP Pg)
    (dB : List Bool)
    (hend : mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d J w K Wps j) (binV (fN xs k Q (2 * (h + 1)) 0)))
        xs k Q (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k Q (2 * (h + 1)) 0))) (2 * (h + 1)) []))
    (hd : binV (fN xs k Q (2 * (h + 1)) 0) = binV dB + 1)
    (hdl : dB.length = 2 * (h + 1))
    (hst : binV (fN xs k (Q + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA ps dB)) (2 * (h + 1)) []))
    (hle : binV (fN xs k (Q + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) (2 * (h + 1)) (psO r) (Ps r) (fN xs k Q (2 * (h + 1)) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d J w K Wps j) (binV (fN xs k Q (2 * (h + 1)) 0)))
        xs k Q (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < K ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d J w K Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * (h + 1)) (psO r) (Ps r) (fN xs k Q (2 * (h + 1)) 0))) (binV (fldA xs k (oC (itemP Q (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 0) + e))
    (hE : forall r, r < K -> SkEq xs k s (2 * (h + 1)) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k Q (2 * (h + 1)) 0))
    (hsz' : m + b <= pw 2 s)
    (hb1 : 1 <= pw 2 s)
    (hokP : Found.Pnp1256.ProgOK m xs Pg K)
    (hHt0 : forall u, u <= j + 1 -> (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) u = Found.Pnp1254.skT m xs0 Pg b (pw 2 s) c K u)
    (hTt0 : forall u, u < j + 1 -> Found.Pnp1786.RdV K ((tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1))) u) (Found.Pnp1261.v2 m xs0 Pg b (pw 2 s) c K u))
    (hpd : binV (fN xs k Q (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q (2 * (h + 1)) 0))) (2 * (h + 1)) []) + 1)
    (F : Nat -> Nat -> List Bool)
    (hG : forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (Wps (2 * r + 0)) (Ps r) (fN xs k Q (2 * (h + 1)) 0) m xs0 Pg b (pw 2 s) c r (j + 1) (binV (F r 1)) (binV (F r 0)))
    (hf0 : forall r, r < K -> F r 0 = bitsW (2 * (h + 1)) (Found.Pnp1713.kk m xs0 Pg b s c r (j + 1)))
    (hkv : forall r, r < K -> Found.Pnp1713.kk m xs0 Pg b s c r (j + 1) < pw 2 (2 * (h + 1)))
    (xsY : List (List Bool))
    (Y : Nat)
    (hA : Found.Pnp1880.AgB xs xsY k Y)
    (hPs : forall r, r < K -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Ps r))
    (hpK : forall i e, i < K -> e < 2 -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Wps (2 * i + e)))
    (hps : Found.Pnp1880.Bd Y (2 * (h + 1)) ps)
    (hpdB : Found.Pnp1880.Bd Y (2 * (h + 1)) psPd)
    (hIH : forall u, u < j + 1 -> Found.Pnp1877.TFH xsY xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) u)
    (L : List Nat)
    (Q0 : Nat)
    (hLe : forall ix, ix < L.length -> Found.Pnp1726.nthN L ix + 1 <= (j + 1))
    (hTKC : forall i, i < T -> i < K)
    (hn1 : forall i, (P1 i).length = (psK i).length)
    (hn2 : forall i, (P2 i).length = (psK i).length)
    (h1 : 1 <= pw 2 s)
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) c i v < pw 2 (s + (2 * (h + 1))))
    (hN : forall ix, ix < L.length -> (Found.Pnp1726.nthN L ix) + 1 < pw 2 (2 * h + 1))
    (hb : b <= pw 2 s)
    (hsz : m + b <= pw 2 s)
    (hS : pw 2 s < pw 2 (2 * (h + 1)))
    (hWC : s + 2 <= (2 * (h + 1)))
    (N : Nat)
    (g : Nat -> Bool)
    (cs : List (Prod Nat (List Bool)))
    (cnt : List Bool)
    (hcnt : cnt.length = (2 * (h + 1)))
    (hNb : Q0 + (1 + L.length * (2 + 10 * T)) * (2 * (h + 1)) <= N)
    (hcC : c.pc <= Pg.length)
    (hPW : Pg.length < pw 2 (2 * (h + 1))) :
    (Exists fun R : Nat -> List (List Bool) => (forall ix, (R ix).length = 8 * T) /\
      ((forall p, p < N -> strAt xs k p = some (putAll cs (putFs Q0 (2 * (h + 1)) (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b c L) i) T) L.length) g) p)) ->
      (forall p, Q0 <= p -> p < Q0 + (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN L i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN L ix + 1)).pc) i) (R i) ((roZ h s m xs0 Pg b c L) i) T) L.length).length * (2 * (h + 1)) -> AllOut p cs) ->
      forall ix, ix < L.length -> fN xs k (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0 = bitsW (2 * (h + 1)) (Found.Pnp1726.nthN L ix + 1) /\
      HonI xs k s (2 * (h + 1)) T m b ps psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps psK P1 (fun r => Wps (2 * r + 0)) Pg (Q0 + 1 * (2 * (h + 1)) + ix * itemL (2 * (h + 1)) T) (Found.Pnp671.tops (pw 2 s) (Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN L ix + 1))))) /\ Found.Pnp1877.TFH xsY xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) (j + 1) := by
  have hst := Found.Pnp1883.tfh_step xs xs0 psPd k h s K psK Ps ps d J w hw Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hrk hP dB hend hd hdl hst hle psO hokS hlo hsrc hE hsz' hb1 hokP hHt0 hTt0 hpd F hG hf0 hkv xsY Y hA hPs hpK hps hpdB hIH
  exact ⟨Found.Pnp1877.honI_coneHT xs xs0 h k s T K L Q0 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps P1 P2 psK Wps c m b ps psPd Pg (fun u => (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) (j + 1) hLe hTKC hn1 hn2 hv1 hv2 h1 hB (fun _ => rfl) (fun _ => rfl) hHt0 hN hb hrk hsz hS hWC N g cs cnt hcnt hNb hst.1 hP hcC hPW, hst.2⟩

end Found.Pnp1884

#print axioms Found.Pnp1884.cone_step
