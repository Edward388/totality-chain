/-
  T330 piece 1613. found/Pnp1613 -- the padding induction from the item loop checks (route (a)-2,
  PNP_MAP note 91 progress 253): pad_c1G is pad_c1F (Pnp1611) with the J test the witness J list
  jAny (Pnp1466) and without the hypotheses hinc, hlt, hj and hcov: the node of item i is one more than
  its predecessor bits jf i (the per-item fact of check (C1)), so the node order of the items (hord,
  reported by c1_runP3o, Pnp1605) gives hinc, the universal claim check hall gives hlt (prp_lt,
  Pnp1473), and the cover checks ItemOK (hok, reported by the cover pass) give hcov (hcov_c1, Pnp1612).

  pad_c1G.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1611
import found.Pnp1612

namespace Found.Pnp1613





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


open Found.Pnp1595 (coO)

open Found.Pnp1607 (cfQ)
open Found.Pnp1438 (itemL)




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



open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)
open Found.Pnp1304 (Ab Be)

open Found.Pnp1607 (cfQ)
open Found.Pnp1438 (itemL)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)
open Found.Pnp1304 (Ab Be)

open Found.Pnp1454 (ent)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1466 (jAny)

theorem pad_c1G (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (kk : Nat)
    (Ps : Nat -> List Bool) (ps : List Bool) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (pj : List Bool) (nJ rI : Nat) (qs : List Bool)
    (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= kk) (hTK : T <= K) (hkT : kk <= T)
    (n : Nat) (Qf jf : Nat -> Nat) (hW : 1 <= 2 * h)
    (hall : forall j r e w', r < kc -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1)
        (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (c : Cfg) (hc : forall r, r < T -> c.regs r = [])
    (m b : Nat) (Pg : List IIns) (hP : ClosedP Pg) (psPd : List Bool)
    (Q0 : Nat)
    (hn : n = binV (fN xs k Q0 (2 * h) 0)) (hQ : forall i, Qf i = Q0 + 1 * (2 * h) + i * itemL (2 * h) T)
    (I : forall i, i < binV (fN xs k Q0 (2 * h) 0) ->
          allA xs k s (2 * h) (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) (itemP (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h))
            (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true /\
          mnL (irunW m xs Pg b (cfQ xs k h s K psK kk Ps ps skT d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T))).pc Pg.length =
            binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []) /\
          binV (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []) + 1 /\
          (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []).length = (2 * h) /\
          (cfQ xs k h s K psK kk Ps ps skT d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T)).pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []))) (2 * h) []) /\
          (cfQ xs k h s K psK kk Ps ps skT d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T)).pc <= Pg.length /\
          (forall r, r < T -> okOC xs k (oC (itemP (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (Wps (2 * r + 0)) (Ps r)
            (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) ((irunW m xs Pg b (cfQ xs k h s K psK kk Ps ps skT d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T))).regs r) = true) /\
          forall r, r < T -> Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0))
            (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) r = true)
    (hjd : forall i, i < n -> jf i = binV (rdL xs k (binV (rA psPd (fN xs k (Qf i) (2 * h) 0))) (2 * h) []))
    (hq : binV qs = Q0 + 1 * (2 * h)) (hWr : 2 * h + rI = itemL (2 * h) T)
    (hord : forall i, i + 1 < n -> binV (fN xs k (Qf i) (2 * h) 0) < binV (fN xs k (Qf (i + 1)) (2 * h) 0))
    (hok : forall i, i < n -> ItemOK xs k (2 * h) rI (2 * h) nJ n (2 * kc) pj qs Wps (ent xs k (Q0 + 1 * (2 * h)) (2 * h) rI i)) :
    forall i, i < n ->
      PadV (vR d (prP kc (Cof xs k (2 * h) (2 * h) Wps))
          (F2 m xs Pg b (pw 2 s) c kk (skH s K (tbT xs k psK s (2 * h) (2 * h))))
          (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT) (fun i => jf i + 1) i).1
        (tv xs k (2 * h) kk Ps (pcTab xs k (2 * h) ps) skT (jf i + 1)).1 := by
  have hj : forall i, i < n -> binV (fN xs k (Qf i) (2 * h) 0) = jf i + 1 := fun i hi => by
    rw [hjd i hi, hQ i]
    exact (I i (hn ▸ hi)).2.2.1
  have hj' : forall i, i < n -> binV (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) = jf i + 1 :=
    fun i hi => by
      have t := hj i hi
      rw [hQ i] at t
      exact t
  have hinc : forall t, t + 1 < n -> jf t + 1 < jf (t + 1) + 1 := fun t ht => by
    rw [← hj t (Nat.lt_of_succ_lt ht), ← hj (t + 1) ht]
    exact hord t ht
  have hlt : forall i, i < n -> forall u, u ∈ prP kc (Cof xs k (2 * h) (2 * h) Wps) (jf i + 1) -> u < jf i + 1 :=
    fun i _ u hu => Found.Pnp1473.prp_lt kc (Cof xs k (2 * h) (2 * h) Wps)
      (fun j r e => tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e j) (jf i + 1)
      (fun r e hr he => hall (jf i) r e 0 hr he) u hu
  exact Found.Pnp1611.pad_c1F xs k h s K psK kk Ps ps skT d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T hTc hTn hTK hkT
    n Qf jf hW hinc hlt hj
    (Found.Pnp1612.hcov_c1 xs k h rI nJ T Q0 n kc pj qs Wps _ jf hWr hq hok hj')
    hall hza P1 P2 hl1 hl2 hv1 hv2 c hc m b Pg hP psPd Q0 hn hQ I

end Found.Pnp1613

#print axioms Found.Pnp1613.pad_c1G
