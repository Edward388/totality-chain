/-
  T330 piece 1595. found/Pnp1595 -- the pre-check on the readout fields (route (a)-2, PNP_MAP note 91
  progress 235). The hypotheses hcnt and hoffc of pad_allCS (Pnp1576) and goal_qcS (Pnp1577) are about
  the two fields of readout record r at oC (itemP Q W + 8 W T) W r, while the record loop pre-check
  coR (Pnp1594) tests the record fields at P + 8 W i; so the pre-check belongs in the readout loop.
  coO is the Boolean pre-check coB (Pnp1588) at a field position pos, with count slot bits psK r,
  shifted slot bits P1 r, node jv and the claim cell of slot Wps (2 r) at jv. co_cntO and co_offO:
  a passed coO gives the count equation and, for a set claim Cof (j + 1) r 0, the offset equation.
  pad_allCo and goal_qcCo are pad_allCS and goal_qcS with hcnt and hoffc replaced by one hypothesis:
  coO holds at every readout record.

  coO, co_cntO, co_offO, pad_allCo, goal_qcCo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1588
import found.Pnp1576
import found.Pnp1577

namespace Found.Pnp1595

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
open Found.Pnp1415 (cPos)
open Found.Pnp1535 (eqV)
open Found.Pnp1588 (coB)
open Found.Pnp1385 (bitsW)
open Found.Pnp1471 (Cof)


/-- The pre-check of register r on the two fields at pos. -/
def coO (xs : List (List Bool)) (k s h : Nat) (psK P1 Wps : Nat -> List Bool) (jv : List Bool) (pos r : Nat) : Bool :=
  coB xs k s (2 * h) (psK r) (P1 r) (fldA xs k pos (2 * h) 0) (fldA xs k pos (2 * h) 1) jv
    (rdL xs k (binV (rA (Wps (2 * r + 0)) jv)) (2 * h) [])

/-- A passed pre-check gives the count equation. -/
theorem co_cntO (xs : List (List Bool)) (k s h : Nat) (psK P1 Wps : Nat -> List Bool) (jv : List Bool) (pos r j : Nat)
    (hp : binV jv = j + 1) (h1 : coO xs k s h psK P1 Wps jv pos r = true) :
    eqV (fldA xs k pos (2 * h) 1) (rdL xs k (cPos psK (j + 1) r) s []) = true :=
  Found.Pnp1588.co_cnt xs k s (2 * h) psK r j (P1 r) _ _ jv _ hp h1

/-- A passed pre-check with a set claim gives the offset equation. -/
theorem co_offO (xs : List (List Bool)) (k s h : Nat) (psK P1 Wps : Nat -> List Bool) (jv : List Bool) (pos r j : Nat)
    (hp : binV jv = j + 1) (hl : jv.length = 2 * h)
    (hl1 : (P1 r).length = (psK r).length) (hv1 : Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (h1 : coO xs k s h psK P1 Wps jv pos r = true) (hf : (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).1 = true) :
    binV (fldA xs k pos (2 * h) 0) +
        pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0).2 r).2.1 =
      pw 2 s * binV (tbT xs k psK s (2 * h) (2 * h) (j + 1) r).2.1 := by
  have eb : bitsW (2 * h) (j + 1) = jv := by
    have t := Found.Pnp1469.bitsW_binV jv
    rw [hl, hp] at t
    exact t
  have e : Cof xs k (2 * h) (2 * h) Wps (j + 1) r 0 = Found.Pnp1466.decC (rdL xs k (binV (rA (Wps (2 * r + 0)) jv)) (2 * h) []) := by
    show Found.Pnp1466.decC (rdL xs k (binV (rA (Wps (2 * r + 0)) (bitsW (2 * h) (j + 1)))) (2 * h) []) = _
    rw [eb]
  rw [e] at hf
  rw [e]
  have h2 : coB xs k s (2 * h) (psK r) (P1 r) (fldA xs k pos (2 * h) 0) (fldA xs k pos (2 * h) 1) jv
      (rdL xs k (binV (rA (Wps (2 * r + 0)) jv)) (2 * h) []) = true := h1
  generalize rdL xs k (binV (rA (Wps (2 * r + 0)) jv)) (2 * h) [] = cell at h2 hf
  cases cell with
  | nil =>
    have hf' : false = true := hf
    cases hf'
  | cons bb L =>
    cases bb with
    | false =>
      have hf' : false = true := hf
      cases hf'
    | true =>
      have t := Found.Pnp1588.co_off xs k s (2 * h) psK r (P1 r) _ _ jv L hl1 hv1 h2
      rw [hp] at t
      exact t

/-- pad_allCS with hcnt and hoffc from the pre-check at every readout record. -/
theorem pad_allCo (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat)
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
    (hco : forall i, i < n -> forall r, r < T ->
      coO xs k s h psK P1 Wps (fN xs k (Qf i) (2 * h) 0) (oC (itemP (Qf i) (2 * h) + 8 * (2 * h) * T) (2 * h) r) r = true)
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
  Found.Pnp1576.pad_allCS xs k h s K psK kk Ps ps skT d J kc Wps T hTc hTn hTK hkT n Qf jf hW hinc hlt hj hcov hall
    hfix hza P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hokI
    (fun i hi r hr => co_cntO xs k s h psK P1 Wps _ _ r (jf i) (hj i hi) (hco i hi r hr))
    (fun i hi r hr hf => co_offO xs k s h psK P1 Wps _ _ r (jf i) (hj i hi) (Found.Pnp1339.len_rdL xs k _ (2 * h))
      (hl1 r) (hv1 r) (hco i hi r hr) hf)
    hP dB hend hd hdl hst hle

/-- goal_qcS with hcnt and hoffc from the pre-check at every readout record. -/
theorem goal_qcCo (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool)
    (Ps : Nat -> List Bool) (ps : List Bool) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) e.1)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= K) (hTK : T <= K) (hKT : K <= T) (Q j : Nat)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h)
    (hcov : CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J w (j + 1))
    (hall : forall j r e w', r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f)
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (c : Cfg) (hc : forall r, r < T -> c.regs r = [])
    (hacc : allA xs k s (2 * h) (fN xs k Q (2 * h) 0) (itemP Q (2 * h)) (fun r => Wps (2 * r + 0))
      (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true)
    (m b : Nat) (Pg : List IIns) (hP : ClosedP Pg) (psPd : List Bool)
    (hend : mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))
    (hd : binV (fN xs k Q (2 * h) 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []) + 1) (hdl : (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []).length = 2 * h)
    (hpcC : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (fN xs k (Q + 1 * (2 * h)) (2 * h) 0))
    (h5 : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []))) (2 * h) []))
    (h6 : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc <= Pg.length)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (Wps (2 * r + 0)) (Ps r) (fN xs k Q (2 * h) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h)))
        (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d J w kc Wps j) (binV (fN xs k Q (2 * h) 0)))
        xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hco : forall r, r < T ->
      coO xs k s h psK P1 Wps (fN xs k Q (2 * h) 0) (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) r = true)
    (hE : forall r, r < K -> SkEq xs k s (2 * h) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k Q (2 * h) 0))
    (a N : Nat) (ha : j + 1 = N -> eqB (onesL (binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))) (onesL a) = true) :
    Qc (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (accPc a) N (j + 1)
      (valW d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w (j + 1)) (look (vw d J (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w) ((prP kc (Cof xs k (2 * h) (2 * h) Wps)) (j + 1))) :=
  Found.Pnp1577.goal_qcS xs k h s K psK Ps ps d J w hw kc Wps T hTc hTn hTK hKT Q j hj hW hcov hall hfix hza
    P1 P2 hl1 hl2 hv1 hv2 c hc hacc m b Pg hP psPd hend hd hdl hpcC h5 h6 hokS
    (fun r hr => co_cntO xs k s h psK P1 Wps _ _ r j hj (hco r hr))
    (fun r hr hf => co_offO xs k s h psK P1 Wps _ _ r j hj (Found.Pnp1339.len_rdL xs k _ (2 * h))
      (hl1 r) (hv1 r) (hco r hr) hf)
    hE a N ha

end Found.Pnp1595

#print axioms Found.Pnp1595.co_cntO
#print axioms Found.Pnp1595.co_offO
#print axioms Found.Pnp1595.pad_allCo
#print axioms Found.Pnp1595.goal_qcCo
