/-
  T330 piece 1629. found/Pnp1629 -- the cell closing (route (a)-2, PNP_MAP note 91 progress 270): the
  facts that a run passing checks (C1) and (C2) and the acceptance compare reports -- the item facts and
  the order and J facts of check (C1) with its cover result ItemOK, the goal block facts of check (C2)
  with the entry equations and the acceptance compare -- together with the universal claim check, the
  zero check, the slot constants and the cover of the goal block by the item list give the goal cell
  Qc for every consistent covering list w (cell_c12). The pieces: pad_c1G (Pnp1613) pads the items,
  cons_c1 (Pnp1474) makes the recursive list consistent, covw_rec (Pnp1616) moves the goal cover to it,
  goal_c2F (Pnp1611) gives Qc on the item list and cell_any (Pnp1615) moves it to w. The item nodes of
  cons_c1 (the block fields) and of pad_c1G (jf i + 1) agree item by item (wrec_congr).

  wrec_congr, cell_c12.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1613
import found.Pnp1611
import found.Pnp1615
import found.Pnp1616
import found.Pnp1612
import found.Pnp1474
import found.Pnp1492

namespace Found.Pnp1629

set_option autoImplicit false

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
open Found.Pnp752 (V2)
open Found.Pnp1279 (lk CovW)
open Found.Pnp1287 (prP prC tp)
open Found.Pnp1433 (cfgD eqv_D blk_sound)
open Found.Pnp1498 (okOS out_F2S out_padS)
open Found.Pnp743 (rdC gLL)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW)
open Found.Pnp1469 (bitsW_binV)
open Found.Pnp750 (skN)
open Found.Pnp1279 (vw)
open Found.Pnp1259 (outL)
open Found.Pnp1475 (PadO)
open Found.Pnp1479 (tvF)
open Found.Pnp1495 (gLL_eq)
open Found.Pnp1543 (SkEq)
open Found.Pnp779 (onesL)
open Found.Pnp1353 (eqB)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1549 (accPc)
open Found.Pnp1588 (coB)
open Found.Pnp1595 (coO)
open Found.Pnp1607 (cfQ)
open Found.Pnp1438 (itemL)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1454 (ent)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1466 (jAny)
open Found.Pnp1474 (blkI)
open Found.Pnp1446 (jE)
open Found.Pnp1279 (Cons)

/-- The recursive value list depends only on the item nodes below its length. -/
theorem wrec_congr {α : Type} (d : α) (pr : Nat -> List Nat) (F : Nat -> List α -> α) (J : Nat -> Bool) (g : Nat -> α)
    (b1 b2 : Nat -> Nat) : forall n, (forall i, i < n -> b1 i = b2 i) ->
      Found.Pnp1472.wRec d pr F J g b1 n = Found.Pnp1472.wRec d pr F J g b2 n
  | 0, _ => rfl
  | n + 1, hb => by
    show Found.Pnp1472.wRec d pr F J g b1 n ++ [(b1 n, F (b1 n) (Found.Pnp690.look (Found.Pnp1279.vw d J g (Found.Pnp1472.wRec d pr F J g b1 n)) (pr (b1 n))))] =
      Found.Pnp1472.wRec d pr F J g b2 n ++ [(b2 n, F (b2 n) (Found.Pnp690.look (Found.Pnp1279.vw d J g (Found.Pnp1472.wRec d pr F J g b2 n)) (pr (b2 n))))]
    rw [wrec_congr d pr F J g b1 b2 n (fun i hi => hb i (Nat.le_succ_of_le hi)), hb n (Nat.lt_succ_self n)]

theorem cell_c12 (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (Ps : Nat -> List Bool)
    (ps : List Bool) (d : V2) (pj : List Bool) (nJ rI : Nat) (qs : List Bool) (kc : Nat) (Wps : Nat -> List Bool)
    (T : Nat) (hTc : T <= kc) (hTn : T <= K) (hTK : T <= K) (hkT : K <= T) (n : Nat) (Qf jf : Nat -> Nat)
    (hW : 1 <= 2 * h)
    (hall : forall j r e w', r < kc -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1) (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true) (P1 P2 : Nat -> List Bool)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h) (c : Cfg)
    (hc : forall r, r < T -> c.regs r = []) (m b : Nat) (Pg : List IIns) (hP : ClosedP Pg) (psPd : List Bool)
    (Q0 : Nat) (hn : n = binV (fN xs k Q0 (2 * h) 0)) (hQ : forall i, Qf i = Q0 + 1 * (2 * h) + i * itemL (2 * h) T)
    (I : forall i, i < binV (fN xs k Q0 (2 * h) 0) -> allA xs k s (2 * h) (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) (itemP (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h)) (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true /\ mnL (irunW m xs Pg b (cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T))).pc Pg.length = binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []) /\ binV (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []) + 1 /\ (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []).length = (2 * h) /\ (cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T)).pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) []))) (2 * h) []) /\ (cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T)).pc <= Pg.length /\ (forall r, r < T -> okOC xs k (oC (itemP (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (Wps (2 * r + 0)) (Ps r) (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) ((irunW m xs Pg b (cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T n jf c (Q0 + 1 * (2 * h) + i * itemL (2 * h) T))).regs r) = true) /\ forall r, r < T -> Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0)) (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0) r = true)
    (hjd : forall i, i < n -> jf i = binV (rdL xs k (binV (rA psPd (fN xs k (Qf i) (2 * h) 0))) (2 * h) []))
    (hq : binV qs = Q0 + 1 * (2 * h)) (hWr : 2 * h + rI = itemL (2 * h) T)
    (hord : forall i, i + 1 < n -> binV (fN xs k (Qf i) (2 * h) 0) < binV (fN xs k (Qf (i + 1)) (2 * h) 0))
    (hok : forall i, i < n -> ItemOK xs k (2 * h) rI (2 * h) nJ n (2 * kc) pj qs Wps (ent xs k (Q0 + 1 * (2 * h)) (2 * h) rI i))
    (Q j : Nat) (hj : binV (fN xs k Q (2 * h) 0) = j + 1)
    (hcov : CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => jf i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (jf i + 1)) n) (j + 1))
    (RR uu : Nat) (x0 : Nat -> List Bool)
    (F : Exists fun y => allA xs k s (2 * h) (fN xs k Q (2 * h) 0) (itemP Q (2 * h)) (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true /\ mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => jf i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (jf i + 1)) n) kc Wps j) (binV (fN xs k Q (2 * h) 0))) xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length = binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []) /\ binV (fN xs k Q (2 * h) 0) = binV (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []) + 1 /\ (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []).length = (2 * h) /\ (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => jf i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (jf i + 1)) n) kc Wps j) (binV (fN xs k Q (2 * h) 0))) xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q (2 * h) 0))) (2 * h) []))) (2 * h) []) /\ (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => jf i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (jf i + 1)) n) kc Wps j) (binV (fN xs k Q (2 * h) 0))) xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc <= Pg.length /\ (forall r, r < T -> okOS xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) (2 * h) (Wps (2 * r + 0)) (Ps r) (fN xs k Q (2 * h) 0) ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => jf i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (jf i + 1)) n) kc Wps j) (binV (fN xs k Q (2 * h) 0))) xs k Q (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true /\ y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = []) /\ y T = [] /\ y uu = [] /\ WReady RR (2 * h) s (fN xs k Q (2 * h) 0) y /\ OSt RR (2 * h) y (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) T) /\ y (RR + 23) = fN xs k Q (2 * h) 0 /\ (forall r, r < T -> Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP Q (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0)) (fN xs k Q (2 * h) 0) r = true) /\ forall i, (i < RR \/ RR + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i uu = false -> y i = x0 i)
    (hE : forall r, r < K -> SkEq xs k s (2 * h) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k Q (2 * h) 0)) (a N : Nat)
    (ha : j + 1 = N -> eqB (onesL (binV (rdL xs k (binV (rA ps (fN xs k Q (2 * h) 0))) (2 * h) []))) (onesL a) = true)
    (hJn : forall i, i < n -> forall e, e < nJ -> binV (jE xs k (binV pj) (2 * h) e) ≠ blkI xs k (2 * h) T Q0 i) :
    forall w, Cons d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w ->
      CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (jAny xs k (binV pj) (2 * h) nJ) w (j + 1) ->
  Qc (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (accPc a) N (j + 1)
      (valW d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w (j + 1)) (look (vw d (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w) ((prP kc (Cof xs k (2 * h) (2 * h) Wps)) (j + 1))) := by
  intro w hcw hvw
  have hpr : forall j i, i ∈ (prP kc (Cof xs k (2 * h) (2 * h) Wps)) j -> i < j := fun j => match j with
    | 0 => fun i hi => nomatch hi
    | j + 1 => fun i hi => Found.Pnp1473.prp_lt kc (Cof xs k (2 * h) (2 * h) Wps)
        (fun u r e => tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e u) (j + 1)
        (fun r e hr he => hall j r e 0 hr he) i hi
  have hp := Found.Pnp1613.pad_c1G xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d pj nJ rI qs kc Wps T hTc hTn hTK hkT n Qf jf hW hall hza P1 P2 hl1 hl2 hv1 hv2 c hc m b Pg hP psPd Q0 hn hQ I hjd hq hWr hord hok
  have hb : forall i, i < n -> blkI xs k (2 * h) T Q0 i = jf i + 1 := fun i hi => by
    have t1 := (I i (hn ▸ hi)).2.2.1
    have t2 := hjd i hi
    rw [hQ i] at t2
    rw [t2]; exact t1
  have hcR0 := Found.Pnp1474.cons_c1 d xs k (2 * h) rI (2 * h) T Q0 nJ kc n pj qs Wps
    (fun u r e => tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e u) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) hWr hq
    (fun i hi => by
      have t := hord i hi
      rw [hQ i, hQ (i + 1)] at t
      exact t)
    hJn hok
    (fun i hi r e hr he => by
      rw [hb i hi]; exact hall (jf i) r e 0 hr he)
  rw [Found.Pnp1629.wrec_congr d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) _ _ n hb] at hcR0
  have hvR := Found.Pnp1616.covw_rec d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (fun i => jf i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (jf i + 1)) n (j + 1) hcov
  have hqq := Found.Pnp1611.goal_c2F xs k h s K psK Ps ps d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => jf i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (jf i + 1)) n) (Found.Pnp1492.hw_wOf (fun i => jf i + 1) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) n) kc Wps T hTc hTn hTn hkT Q j hj hW hcov hall hza P1 P2 hl1 hl2 hv1 hv2 c hc m b Pg hP psPd RR uu x0 F hE a N ha
  exact Found.Pnp1615.cell_any d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (fun i => jf i + 1) m xs Pg b (pw 2 s) c K
    (skH s K (tbT xs k psK s (2 * h) (2 * h))) n (accPc a) N (j + 1) hpr hp hcR0 hvR hqq w hcw hvw

end Found.Pnp1629

#print axioms Found.Pnp1629.wrec_congr
#print axioms Found.Pnp1629.cell_c12
