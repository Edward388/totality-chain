/-
  T330 piece 1576. found/Pnp1576 -- pad_allC with hlo and hsrc from table compares (route (a)-2, PNP_MAP
  note 91 progress 211, step (c3)): pad_allC (Pnp1529, the pc hypotheses from the readout checks) with
  the readout claim slots psO r = Wps (2 r + 0), kk <= T, and its per-item hypotheses hlo and hsrc
  replaced by the count compare (cnt_hlo, Pnp1562) and the offset compare for set claims (item_hsrc,
  Pnp1573), as pad_allS (Pnp1575) does for pad_all.

  pad_allCS.
    * pad_allCS.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1575
import found.Pnp1529

namespace Found.Pnp1576

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1237 (irunW)
open Found.Pnp1279 (lk vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1433 (cfgD)
open Found.Pnp1437 (itemP)
open Found.Pnp1466 (wOf)
open Found.Pnp1471 (Cof)
open Found.Pnp1472 (vR)
open Found.Pnp1479 (tv)
open Found.Pnp743 (rdC)
open Found.Pnp740 (nthP)
open Found.Pnp707 (segI)
open Found.Pnp746 (winCfg)
open Found.Pnp1261 (F2)
open Found.Pnp1475 (PadV)

open Found.Pnp1304 (mnL)
open Found.Pnp1502 (pcTab)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1528 (cI)
open Found.Pnp1492 (hw_wOf pad_all)
open Found.Pnp1415 (cPos)
open Found.Pnp1535 (eqV)

/-- pad_allC with hlo and hsrc from the count and offset compares. -/
theorem pad_allCS (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat)
    (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= kk) (hTK : T <= K) (hkT : kk <= T)
    (n : Nat) (Qf jf : Nat -> Nat) (hW : 1 <= 2 * h)
    (hinc : forall t, t + 1 < n -> jf t + 1 < jf (t + 1) + 1)
    (hlt : forall i, i < n -> forall u, u ∈ prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1) -> u < jf i + 1)
    (hj : forall i, i < n -> binV (fN xs k (Qf i) (2 * h) 0) = jf i + 1)
    (hcov : forall i, i < n -> CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J
      (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n) (jf i + 1))
    (hall : forall j r e w', r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hfix : forall i, i < n -> forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k (Qf i) (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (c : Cfg) (hc : forall r, r < T -> c.regs r = [])
    (hacc : forall i, i < n -> allA xs k s (2 * h) (fN xs k (Qf i) (2 * h) 0) (itemP (Qf i) (2 * h))
      (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true)
    (m b : Nat) (Pg : List IIns)
    (hokI : forall i, i < n -> forall r, r < kk ->
      okOC xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (Wps (2 * r + 0)) (Ps r)
        (fN xs k (Qf i) (2 * h) 0)
        ((irunW m xs Pg b (cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
            (mapFst (look (vw d J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT)
              (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n))
              (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
            (binV (fN xs k (Qf i) (2 * h) 0)))
          xs k (Qf i) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hcnt : forall i, i < n -> forall r, r < T ->
      eqV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1)
        (rdL xs k (cPos psK (jf i + 1) r) s []) = true)
    (hoffc : forall i, i < n -> forall r, r < T -> (Cof xs k (2 * h) (2 * h) Wps (jf i + 1) r 0).1 = true ->
      binV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) +
          pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (Cof xs k (2 * h) (2 * h) Wps (jf i + 1) r 0).2 r).2.1 =
        pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (jf i + 1) r).2.1)
    (hP : ClosedP Pg) (dB : Nat -> List Bool)
    (hend : forall i, i < n -> mnL (irunW m xs Pg b (cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
          (mapFst (look (vw d J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT)
            (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n))
            (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
          (binV (fN xs k (Qf i) (2 * h) 0)))
          xs k (Qf i) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k (Qf i) (2 * h) 0))) (2 * h) []))
    (hd : forall i, i < n -> binV (fN xs k (Qf i) (2 * h) 0) = binV (dB i) + 1)
    (hdl : forall i, i < n -> (dB i).length = 2 * h)
    (hst : forall i, i < n -> binV (fN xs k (Qf i + 1 * (2 * h)) (2 * h) 0) = binV (rdL xs k (binV (rA ps (dB i))) (2 * h) []))
    (hle : forall i, i < n -> binV (fN xs k (Qf i + 1 * (2 * h)) (2 * h) 0) <= Pg.length) :
    forall i, i < n ->
      PadV (vR d (prP kc (Cof xs k (2 * h) (2 * h) Wps))
          (F2 m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h))))
          J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT) (fun i => jf i + 1) i).1
        (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)).1 :=
  Found.Pnp1529.pad_allC xs k h s K psK kk Ps ps skT d J kc Wps T hTc hTn hTK n Qf jf hW hinc hlt hj hcov hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg (fun r => Wps (2 * r + 0)) hokI (fun i hi r hr => by
      rw [hj i hi]
      exact Found.Pnp1562.cnt_hlo xs k psK s (2 * h) K (jf i + 1) r _
        (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr hkT) hTK) (hcnt i hi r (Nat.lt_of_lt_of_le hr hkT))) (fun i hi r hr => Found.Pnp1573.item_hsrc xs k h s K psK kk Ps (pcTab xs k (2 * h) ps) skT d J
      (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n)
      (Found.Pnp1492.hw_wOf (fun i => jf i + 1) (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT) n)
      kc Wps T hTc hTn hTK (Qf i) (jf i) (hj i hi) hW (hcov i hi) hall (hfix i hi) hza c hc
      (fun r => oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (hcnt i hi) (hoffc i hi) r
      (Nat.lt_of_lt_of_le hr hkT)) hP dB hend hd hdl hst hle

end Found.Pnp1576

#print axioms Found.Pnp1576.pad_allCS
