/-
  T330 piece 1529. found/Pnp1529 -- all listed items with the pc checks (route (a)-2, PNP_MAP note 91
  progress 161): pad_allC is pad_all of Pnp1492 with the table pc pcT = pcTab xs k (2 h) ps (the pc
  cells of the witness, Pnp1502) and without the end pc hypothesis hpc: for every listed item the pc
  checks of c1_runP3 (Pnp1526) on the item configuration cI of Pnp1528 (end pc, predecessor bits,
  start pc and its bound) and a closed program give it (item_hpcC). The readouts are taken on cI as
  the item loop checks them: cI is the decoded configuration of the window configuration once the
  start pcs agree (cfgD_cI).

  cfgD_cI, pad_allC.
    * cfgD_cI, pad_allC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1528
import found.Pnp1492

namespace Found.Pnp1529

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

/-- The decoded configuration is the item configuration when the pcs agree. -/
theorem cfgD_cI (wc : Cfg) (xs : List (List Bool)) (k Q W T : Nat) (C0 C1 Ps : Nat -> List Bool)
    (h : wc.pc = binV (fN xs k (Q + 1 * W) W 0)) :
    cfgD wc xs k (itemP Q W) W T C0 C1 Ps (fN xs k Q W 0) = cI wc xs k Q W T C0 C1 Ps := by
  show Cfg.mk wc.pc _ = Cfg.mk _ _
  rw [h]
  rfl

/-- All n listed items with the pc checks: the table values agree with the recursive values up to padding. -/
theorem pad_allC (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat)
    (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= kk) (hTK : T <= K)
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
    (m b : Nat) (Pg : List IIns) (psO : Nat -> List Bool)
    (hokI : forall i, i < n -> forall r, r < kk ->
      okOC xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (psO r) (Ps r)
        (fN xs k (Qf i) (2 * h) 0)
        ((irunW m xs Pg b (cI (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
            (mapFst (look (vw d J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT)
              (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n))
              (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
            (binV (fN xs k (Qf i) (2 * h) 0)))
          xs k (Qf i) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall i, i < n -> forall r, r < kk ->
      segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k (Qf i) (2 * h) 0))) r).1 * pw 2 s +
        binV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
      (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k (Qf i) (2 * h) 0))) r).1)
    (hsrc : forall i, i < n -> forall r, r < kk ->
      forall e, e < binV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
          (mapFst (look (vw d J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT)
            (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n))
            (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
          (binV (fN xs k (Qf i) (2 * h) 0)) r
          (segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (binV (fN xs k (Qf i) (2 * h) 0))) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * h) (psO r) (Ps r) (fN xs k (Qf i) (2 * h) 0)))
          (binV (fldA xs k (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e))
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
        (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)).1 := by
  have hw := hw_wOf (fun i => jf i + 1) (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT) n
  have HC : forall i, i < n -> _ := fun i hi => Found.Pnp1528.item_hpcC xs k h s K psK kk Ps ps skT d J
    (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n) hw
    kc Wps T hTc hTn hTK (Qf i) (jf i) (hj i hi) hW (hcov i hi) hall (hfix i hi) hza P1 P2 hl1 hl2 hv1 hv2 c hc
    (hacc i hi) m b Pg hP (dB i) (hend i hi) (hd i hi) (hdl i hi) (hst i hi) (hle i hi)
  refine pad_all xs k h s K psK kk Ps (pcTab xs k (2 * h) ps) skT d J kc Wps T hTc hTn hTK n Qf jf hW hinc hlt hj hcov
    hall hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg psO (fun i hi r hr => ?_) hlo hsrc (fun i hi => (HC i hi).1)
  have e2 : (winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
      (mapFst (look (vw d J (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT)
        (wOf (fun i => jf i + 1) (fun i => tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)) n))
        (prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1))))
      (binV (fN xs k (Qf i) (2 * h) 0))).pc = binV (fN xs k (Qf i + 1 * (2 * h)) (2 * h) 0) := by
    rw [hj i hi]; exact (HC i hi).2
  rw [cfgD_cI _ xs k (Qf i) (2 * h) T _ _ Ps e2]
  exact hokI i hi r hr

end Found.Pnp1529

#print axioms Found.Pnp1529.cfgD_cI
#print axioms Found.Pnp1529.pad_allC
