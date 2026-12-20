/-
  T330 piece 2026. found/Pnp2026 -- chk_cellDB: chk_cellD (Pnp1735) with the
  universal claim check hall asked only at nodes j <= B, the block and item nodes at most B + 1 and
  the predecessor bound at every node as hypotheses (route (a)-2, concrete checker H10 step (iv),
  rebuild on the bounded claim check that the y copy gives, hallB_of_Y, Pnp2002).

  chk_cellDB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1735
import found.Pnp2025

namespace Found.Pnp2026

set_option autoImplicit false

set_option autoImplicit false

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd')
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (SOk nb_lt nb_gt)
open Found.Pnp1341 (below2)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1363 (hi3)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1434 (OSt)
open Found.Pnp1437 (itemP ItemAt)
open Found.Pnp1438 (itemL LoopAt GoodItem ost_tr wr_tr)
open Found.Pnp1440 (PreAt)
open Found.Pnp1451 (pre_runQ)
open Found.Pnp1443 (OrdAt)
open Found.Pnp1446 (jE)
open Found.Pnp1447 (JStepAt)
open Found.Pnp1449 (JI)
open Found.Pnp1450 (ji_tr loopJ_run)
open Found.Pnp1453 (valsJ_run)
open Found.Pnp1454 (ent)
open Found.Pnp1462 (ItemOK CovLoopAt)
open Found.Pnp1463 (CovPreAt cov_pass)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (mnL)
open Found.Pnp1523 (ItemAtP3)
open Found.Pnp1525 (valsJ_runP3)
open Found.Pnp20 (Cfg)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1304 (Ab Be mnL)
open Found.Pnp1508 (SimPAt)
open Found.Pnp1498 (okOS)
open Found.Pnp1530 (OutAllCS)
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (RecsAt allA)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt ItemHdAt item_hd)
open Found.Pnp1531 (blkO_runS)
open Found.Pnp1436 (PcLdAt pc_ld)
open Found.Pnp1437 (itemP)
open Found.Pnp1517 (PredChkAt predchk_run)
open Found.Pnp1522 (LeAt le_run)
open Found.Pnp1507 (ln ln' kb)
open Found.Pnp1532 (ItemAtS)
open Found.Pnp1620 (Rdy)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1179 (pw)
open Found.Pnp1279 (lk vw CovW)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1338 (decC)
open Found.Pnp1339 (fldA)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC)
open Found.Pnp1359 (lstC)
open Found.Pnp1387 (skH)
open Found.Pnp1415 (tbT)
open Found.Pnp1433 (cfgD)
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
open Found.Pnp1353 (eqB)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1549 (accPc)
open Found.Pnp1588 (coB)
open Found.Pnp1595 (coO)
open Found.Pnp1607 (cfQ)
open Found.Pnp1438 (itemL)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1466 (jAny)
open Found.Pnp1474 (blkI)
open Found.Pnp1279 (Cons)

theorem chk_cellDB (B : Nat) (h K : Nat) (psK : Nat -> List Bool) (d : V2) (pj : List Bool) (kc : Nat) (Wps : Nat -> List Bool)
    (c : Cfg) (j : Nat) (xs : List (List Bool)) (q : List IIns) (o0 WS SS b1 b2 b3 b4 b5 hp0 : Nat)
    (h_c Kc Ex F_c Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn : Nat) (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (vr Z ee Kt pa1 pa2 Yc : Nat) (ps : List Bool)
    (L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo : Nat) (psPd : List Bool) (Ps P1 P2 : Nat -> List Bool) (Pg : List IIns)
    (hp : PreAt q o0 k R WS SS Kc b1 b2 b3 b4 b5 hp0) (hpush : inthI q hp0 = some (.base (.push F_c true)))
    (hh : hp0 + 1 = h_c) (Bc : Nat)
    (he : Found.Pnp1600.ItemAtP3o q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg vr Z ee Kt pa1 pa2 Yc ps L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd Bc psK P1 (fun r => Wps (2 * r + 0)))
    (hl : LoopAt q h_c Kc Ex o ed) (ho : OrdAt q (e1 + D2 * T) R F_c Pv d1 d2 dc d3 d4 Nn j0)
    (hj_c : JStepAt q j0 k R R2 Jv Jn ed Nn j1 jc jo j3 j4 j5 j6)
    (hok_c : forall n ins, inthI Pg n = some ins -> SOk T ins) (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S)
    (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M) (hKT : 3 * T + 1 <= Kc)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false) (hSM : Nat.beq S M = false)
    (htM : Nat.beq t M = false) (huM : Nat.beq u M = false) (hKS : Nat.beq Kc S = false) (hKt : Nat.beq Kc t = false)
    (hKu : Nat.beq Kc u = false) (hKM : Nat.beq Kc M = false) (hSR : S < R \/ R + 92 <= S)
    (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hKR : Kc < R \/ R + 92 <= Kc) (hWS : WS < R \/ R + 92 <= WS) (hSS : SS < R \/ R + 92 <= SS)
    (hFT : 3 * T + 1 <= F_c) (hPT : 3 * T + 1 <= Pv) (hFR : F_c < R \/ R + 92 <= F_c) (hPR : Pv < R \/ R + 92 <= Pv)
    (hPF : Nat.beq Pv F_c = false) (hFS : Nat.beq F_c S = false) (hFt : Nat.beq F_c t = false)
    (hFu : Nat.beq F_c u = false) (hFM : Nat.beq F_c M = false) (hFK : Nat.beq F_c Kc = false)
    (hPS : Nat.beq Pv S = false) (hPt : Nat.beq Pv t = false) (hPu : Nat.beq Pv u = false)
    (hPM : Nat.beq Pv M = false) (hPK : Nat.beq Pv Kc = false) (hR2 : R + 92 <= R2) (hS2 : S < R2) (ht2 : t < R2)
    (hu2 : u < R2) (hM2 : M < R2) (hK2 : Kc < R2) (hF2 : F_c < R2) (hP2 : Pv < R2) (hvT : 3 * T + 1 <= Jv)
    (hnT : 3 * T + 1 <= Jn) (hvR : Jv < R \/ R + 92 <= Jv) (hnR : Jn < R \/ R + 92 <= Jn)
    (hv2_c : Jv < R2 \/ R2 + 92 <= Jv) (hn2 : Jn < R2 \/ R2 + 92 <= Jn) (hvn : Nat.beq Jv Jn = false)
    (hvu : Nat.beq Jv u = false) (hnu : Nat.beq Jn u = false) (hvS : Nat.beq Jv S = false)
    (hnS : Nat.beq Jn S = false) (hvt : Nat.beq Jv t = false) (hnt : Nat.beq Jn t = false)
    (hvM : Nat.beq Jv M = false) (hnM : Nat.beq Jn M = false) (hvK : Nat.beq Jv Kc = false)
    (hnK : Nat.beq Jn Kc = false) (hvF : Nat.beq Jv F_c = false) (hnF : Nat.beq Jn F_c = false)
    (hvP : Nat.beq Jv Pv = false) (hnP : Nat.beq Jn Pv = false) (qv : 3 * T + 1 <= vr) (qvR : vr < R \/ R + 92 <= vr)
    (qSv : Nat.beq S vr = false) (qtv : Nat.beq t vr = false) (quv : Nat.beq u vr = false)
    (qvM : Nat.beq vr M = false) (qK : R2 + 92 <= Kt) (quK : u < Kt) (qvK : vr < Kt) (qMK : M < Kt)
    (qvKc : Nat.beq vr Kc = false) (qKcK : Kc < Kt) (qvF : Nat.beq vr F_c = false) (qvP : Nat.beq vr Pv = false)
    (qvJv : Nat.beq vr Jv = false) (qvJn : Nat.beq vr Jn = false) (qvR2 : vr < R2 \/ R2 + 92 <= vr) (qFK : F_c < Kt)
    (qPK : Pv < Kt) (qJvK : Jv < Kt) (qJnK : Jn < Kt) (qL : R2 + 92 <= L0) (quL : u < L0) (qKcL : Kc < L0)
    (qFL : F_c < L0) (qPL : Pv < L0) (qJvL : Jv < L0) (qJnL : Jn < L0) (qLK : L0 + 11 <= Kt) (hRB : R + 92 <= Bc)
    (huB : u < Bc \/ Bc + 26 <= u) (hMB : M < Bc \/ Bc + 26 <= M)
    (hBo : forall i, Bc <= i -> i < Bc + 26 -> Nat.beq i Kc = false /\ Nat.beq i F_c = false /\ Nat.beq i Pv = false /\ (i < R2 \/ R2 + 92 <= i) /\ Nat.beq i Jv = false /\ Nat.beq i Jn = false)
    (m s Q0 nJ : Nat)
    (hs : forall i, i + 1 < nJ -> binV (jE xs k (binV pj) (2 * h) i) < binV (jE xs k (binV pj) (2 * h) (i + 1)))
    (x : Nat -> List Bool) (hz : forall c, c < 92 -> Nat.beq c 16 = false -> x (R + c) = [])
    (x16 : binV (x (R + 16)) = Q0) (hji : JI xs k R2 (2 * h) Jv Jn x (binV pj) nJ 0) (xW : x WS = onesL (2 * h))
    (xS : x SS = onesL s) (xK : x Kc = []) (xM : x M = onesL m)
    (hE_c : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = []) (hT : x T = []) (hxS : x S = onesL b)
    (hxt : x t = []) (hxu : x u = []) (xF : x F_c = []) (hxv : x vr = [])
    (x0_c : forall c, 1 <= c -> c <= 11 -> x (Kt + c) = []) (xL : forall c, 1 <= c -> c <= 10 -> x (L0 + c) = [])
    (hBx : forall i, Bc <= i -> i < Bc + 26 -> x i = [])
    (hG : forall i, i < binV (fN xs k Q0 (2 * h) 0) -> GoodItem xs k (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps ((cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T (binV (fN xs k Q0 (2 * h) 0)) (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) c) (Q0 + 1 * (2 * h) + i * itemL (2 * h) T)) (Q0 + 1 * (2 * h) + i * itemL (2 * h) T))
    (Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx B0 : Nat) (cb : Nat -> Nat) (cD : Nat -> Nat)
    (cL : Nat -> Nat -> Nat) (cA : Nat -> Nat) (cp : CovPreAt q Ex k Rc R4 R5 R6 WS2 RS WC QB Qs Cnt cb)
    (cl : CovLoopAt q (cb 11) k Rc R4 R5 R6 PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx cD Wps cL (2 * kc) cA)
    (h4 : Rc + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6) (cWS : WS2 < Rc) (cRS : RS < Rc) (cWC : WC < Rc)
    (cQB : QB < Rc) (cPJ : PJs < Rc) (cnJ : nJs < Rc) (cQ : Qs < Rc) (cC : Cnt < Rc) (dQC : Nat.beq Qs Cnt = false)
    (dQW : Nat.beq Qs WS2 = false) (dQR : Nat.beq Qs RS = false) (dQV : Nat.beq Qs WC = false)
    (dQP : Nat.beq Qs PJs = false) (dQn : Nat.beq Qs nJs = false) (dCW : Nat.beq Cnt WS2 = false)
    (dCR : Nat.beq Cnt RS = false) (dCV : Nat.beq Cnt WC = false) (dCP : Nat.beq Cnt PJs = false)
    (dCn : Nat.beq Cnt nJs = false) (hBR : R + 92 <= B0) (hB2 : R2 + 92 <= B0) (hBT : 3 * T + 1 <= B0) (hBu : u < B0)
    (hBK : Kc < B0) (hBF : F_c < B0) (hBP : Pv < B0) (hBv : Jv < B0) (hBn : Jn < B0) (bWS : B0 <= WS2) (bRS : B0 <= RS)
    (bWC : B0 <= WC) (bQB : B0 <= QB) (bPJ : B0 <= PJs) (bnJ : B0 <= nJs) (bQ : B0 <= Qs) (bC : B0 <= Cnt) (bRc : B0 <= Rc)
    (rI : Nat) (qb : List Bool) (zc : forall c, c < 92 -> x (Rc + c) = []) (z4 : forall c, c < 92 -> x (R4 + c) = [])
    (z5 : forall c, c < 92 -> x (R5 + c) = []) (z6 : forall c, c < 92 -> x (R6 + c) = [])
    (xW2 : x WS2 = onesL (2 * h)) (xR : x RS = onesL rI) (xV : x WC = onesL (2 * h)) (xB : x QB = qb)
    (hqb : binV qb = Q0) (xPJ : x PJs = pj) (xnJ : x nJs = onesL nJ) (xQ : x Qs = []) (xC : x Cnt = [])
    (a1_2 a2_2 a3_2 a4_2 e0_2 : Nat) (ob_2 : Nat -> Nat) (Nn_2 wB_2 E_2 e1_2 D2_2 : Nat)
    (Z_2 ee_2 pa1_2 pa2_2 Yc_2 : Nat) (pd0_2 po1_2 qa1_2 qa2_2 qY1_2 qY2_2 qY3_2 lo_2 : Nat)
    (he_2 : Found.Pnp1601.ItemAtSo q Ex2 k R M u a1_2 a2_2 a3_2 a4_2 e0_2 ob_2 T Nn_2 S t wB_2 E_2 e1_2 D2_2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg vr Z_2 ee_2 Kt pa1_2 pa2_2 Yc_2 ps L0 pd0_2 po1_2 qa1_2 qa2_2 qY1_2 qY2_2 qY3_2 lo_2 psPd Bc psK P1 (fun r => Wps (2 * r + 0)))
    (hok_2 : forall n ins, inthI Pg n = some ins -> SOk T ins) (hR_2 : 3 * T + 1 <= R) (hS_2 : 3 * T + 1 <= S)
    (ht_2 : 3 * T + 1 <= t) (hu_2 : 3 * T + 1 <= u) (hMT_2 : 3 * T + 1 <= M) (hSt_2 : Nat.beq S t = false)
    (hSu_2 : Nat.beq S u = false) (htu_2 : Nat.beq t u = false) (hSM_2 : Nat.beq S M = false)
    (htM_2 : Nat.beq t M = false) (huM_2 : Nat.beq u M = false) (hSR_2 : S < R \/ R + 92 <= S)
    (htR_2 : t < R \/ R + 92 <= t) (huR_2 : u < R \/ R + 92 <= u) (hMR_2 : M < R \/ R + 92 <= M)
    (hv_2 : 3 * T + 1 <= vr) (hvR_2 : vr < R \/ R + 92 <= vr) (hSv_2 : Nat.beq S vr = false)
    (htv_2 : Nat.beq t vr = false) (huv_2 : Nat.beq u vr = false) (hvM_2 : Nat.beq vr M = false) (hK_2 : R + 92 <= Kt)
    (huK_2 : u < Kt) (hvK_2 : vr < Kt) (hMK_2 : M < Kt) (hL0_2 : R + 92 <= L0) (huL_2 : u < L0)
    (hLK_2 : L0 + 11 <= Kt)
    (hreg_2 : forall r, r < T -> (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1)) (binV (fN xs k Q0 (2 * h) 0))) kc Wps j) (binV (fN xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) 0))) xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).regs r = decN xs k (itemP (Q0 + 1 * (2 * h) + binV (fN xs k Q0 (2 * h) 0) * itemL (2 * h) T) (2 * h) + 8 * (2 * h) * r) (2 * h) ((fun r => Wps (2 * r + 0)) r) ((fun r => Wps (2 * r + 1)) r) (Ps r) (fN xs k (Q0 + 1 * (2 * h) + binV (fN xs k Q0 (2 * h) 0) * itemL (2 * h) T) (2 * h) 0))
    (hpc_2 : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1)) (binV (fN xs k Q0 (2 * h) 0))) kc Wps j) (binV (fN xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) 0))) xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (fN xs k ((Q0 + 1 * (2 * h) + binV (fN xs k Q0 (2 * h) 0) * itemL (2 * h) T) + 1 * (2 * h)) (2 * h) 0))
    (hRB_2 : R + 92 <= Bc) (huB_2 : u < Bc \/ Bc + 26 <= u) (hMB_2 : M < Bc \/ Bc + 26 <= M) (DS_2 : Nat)
    (heS_2 : Found.Pnp1543.SkAllAt q (e1_2 + D2_2 * T) DS_2 k (R + 24) Nn_2 K psK P1 P2 Ps)
    (qpR : forall c, c < 92 -> ((R + c < Rc /\ Nat.beq (R + c) Cnt = false /\ Nat.beq (R + c) Qs = false) \/ R6 + 92 <= R + c))
    (qpM : ((M < Rc /\ Nat.beq (M) Cnt = false /\ Nat.beq (M) Qs = false) \/ R6 + 92 <= M))
    (qpE : forall i, i < T -> ((i < Rc /\ Nat.beq (i) Cnt = false /\ Nat.beq (i) Qs = false) \/ R6 + 92 <= i) /\ ((Ab T i < Rc /\ Nat.beq (Ab T i) Cnt = false /\ Nat.beq (Ab T i) Qs = false) \/ R6 + 92 <= Ab T i) /\ ((Be T i < Rc /\ Nat.beq (Be T i) Cnt = false /\ Nat.beq (Be T i) Qs = false) \/ R6 + 92 <= Be T i))
    (qpT : ((T < Rc /\ Nat.beq (T) Cnt = false /\ Nat.beq (T) Qs = false) \/ R6 + 92 <= T))
    (qpS : ((S < Rc /\ Nat.beq (S) Cnt = false /\ Nat.beq (S) Qs = false) \/ R6 + 92 <= S))
    (qpt : ((t < Rc /\ Nat.beq (t) Cnt = false /\ Nat.beq (t) Qs = false) \/ R6 + 92 <= t))
    (qpu : ((u < Rc /\ Nat.beq (u) Cnt = false /\ Nat.beq (u) Qs = false) \/ R6 + 92 <= u))
    (qpv : ((vr < Rc /\ Nat.beq (vr) Cnt = false /\ Nat.beq (vr) Qs = false) \/ R6 + 92 <= vr))
    (qpK : forall c, 1 <= c -> c <= 11 -> ((Kt + c < Rc /\ Nat.beq (Kt + c) Cnt = false /\ Nat.beq (Kt + c) Qs = false) \/ R6 + 92 <= Kt + c))
    (qpL : forall c, 1 <= c -> c <= 10 -> ((L0 + c < Rc /\ Nat.beq (L0 + c) Cnt = false /\ Nat.beq (L0 + c) Qs = false) \/ R6 + 92 <= L0 + c))
    (qpB : forall i, Bc <= i -> i < Bc + 26 -> ((i < Rc /\ Nat.beq (i) Cnt = false /\ Nat.beq (i) Qs = false) \/ R6 + 92 <= i))
    (hTc : T <= kc) (hTn : T <= K) (hTK : T <= K) (hkT : K <= T) (hW : 1 <= 2 * h)
    (hall : forall j r e w', j <= B -> r < kc -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1) (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w')
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true)
    (hl1 : forall r, (P1 r).length = (psK r).length) (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * h)
    (hc : forall r, r < T -> c.regs r = []) (hP : ClosedP Pg) (hWr : 2 * h + rI = itemL (2 * h) T)
    (hj : binV (fN xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) 0) = j + 1)
    (hcov : CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1)) (binV (fN xs k Q0 (2 * h) 0))) (j + 1))
    (a N : Nat) (aa1 aa2 Yacc : Nat)
    (heA : Found.Pnp1552.AccAt q (e1_2 + D2_2 * T + DS_2 * K) a k (R + 24 + 5) (R + 24) (R + 24 + 6) (R + 24 + 13) (R + 24 + 14) (R + 24 + 15) (R + 24 + 16) (R + 24 + 17) aa1 aa2 Yacc Nn_2 ps)
    (hjBi : forall i, i < (binV (fN xs k Q0 (2 * h) 0)) -> (fun i => binV (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0)) i <= B + 1)
    (hprA : forall j i, i ∈ (prP kc (Cof xs k (2 * h) (2 * h) Wps)) j -> i < j)
    (hjB : j <= B) :
    (forall w, Cons d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w ->
      CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (jAny xs k (binV pj) (2 * h) nJ) w (j + 1) ->
  Qc (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (accPc a) N (j + 1)
      (valW d (prP kc (Cof xs k (2 * h) (2 * h) Wps)) (F2 m xs Pg b (pw 2 s) c K (skH s K (tbT xs k psK s (2 * h) (2 * h)))) (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w (j + 1)) (look (vw d (jAny xs k (binV pj) (2 * h) nJ) (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) w) ((prP kc (Cof xs k (2 * h) (2 * h) Wps)) (j + 1)))) \/
    (Exists fun Nr => Exists fun y => IRuns xs q Nr o0 x Nn_2 y) \/
    (Exists fun Nr => Exists fun y =>
      (IRuns xs q Nr o0 x Nn y /\ Found.Pnp1642.VWhy xs k s (2 * h) T m b ps psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps psK P1 (fun r => Wps (2 * r + 0)) Pg (cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T (binV (fN xs k Q0 (2 * h) 0)) (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) c) (binV pj) nJ
        (Q0 + 1 * (2 * h)) (binV (fN xs k Q0 (2 * h) 0))) \/
      (IRuns xs q Nr o0 x Nn2 y /\ Exists fun qs => binV qs = Q0 + 1 * (2 * h) /\ Exists fun i => i < binV (fN xs k Q0 (2 * h) 0) /\
        Found.Pnp1646.CWhy xs k (2 * h) rI (2 * h) nJ (binV (fN xs k Q0 (2 * h) 0)) (2 * kc) pj qs Wps (Found.Pnp1454.ent xs k (Q0 + 1 * (2 * h)) (2 * h) rI i))) := by
  have H := Found.Pnp1734.c12_runD xs q o0 WS SS b1 b2 b3 b4 b5 hp0 h_c Kc Ex F_c Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee Kt pa1 pa2 Yc ps L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg (cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T (binV (fN xs k Q0 (2 * h) 0)) (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) c) hp hpush hh Bc psK P1 (fun r => Wps (2 * r + 0)) he hl ho hj_c hok_c hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR hMR hKR hWS hSS hFT hPT hFR hPR hPF hFS hFt hFu hFM hFK hPS hPt hPu hPM hPK hR2 hS2 ht2 hu2 hM2 hK2 hF2 hP2 hvT hnT hvR hnR hv2_c hn2 hvn hvu hnu hvS hnS hvt hnt hvM hnM hvK hnK hvF hnF hvP hnP qv qvR qSv qtv quv qvM qK quK qvK qMK qvKc qKcK qvF qvP qvJv qvJn qvR2 qFK qPK qJvK qJnK qL quL qKcL qFL qPL qJvL qJnL qLK hRB huB hMB hBo (2 * h) m s Q0 (binV pj) nJ hs x hz x16 hji xW xS xK xM hE_c hT hxS hxt hxu xF hxv x0_c xL hBx hG Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx B0 cb cD Wps cL (2 * kc) cA cp cl h4 h5 h6 cWS cRS cWC cQB cPJ cnJ cQ cC dQC dQW dQR dQV dQP dQn dCW dCR dCV dCP dCn hBR hB2 hBT hBu hBK hBF hBP hBv hBn bWS bRS bWC bQB bPJ bnJ bQ bC bRc rI (2 * h) nJ pj qb zc z4 z5 z6 xW2 xR xV xB hqb xPJ xnJ xQ xC a1_2 a2_2 a3_2 a4_2 e0_2 ob_2 Nn_2 wB_2 E_2 e1_2 D2_2 Z_2 ee_2 pa1_2 pa2_2 Yc_2 ps pd0_2 po1_2 qa1_2 qa2_2 qY1_2 qY2_2 qY3_2 lo_2 psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1) (fun i => (tv xs k (2 * h) K Ps (pcTab xs k (2 * h) ps) (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) i + 1)) (binV (fN xs k Q0 (2 * h) 0))) kc Wps j) (binV (fN xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) 0))) xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps) he_2 hok_2 hR_2 hS_2 ht_2 hu_2 hMT_2 hSt_2 hSu_2 htu_2 hSM_2 htM_2 huM_2 hSR_2 htR_2 huR_2 hMR_2 hv_2 hvR_2 hSv_2 htv_2 huv_2 hvM_2 hK_2 huK_2 hvK_2 hMK_2 hL0_2 huL_2 hLK_2 hreg_2 hpc_2 hRB_2 huB_2 hMB_2 DS_2 psK P1 P2 Ps K heS_2 qpR qpM qpE qpT qpS qpt qpu qpv qpK qpL qpB
  have A := Found.Pnp1628.c12_acc xs q o0 (e1_2 + D2_2 * T + DS_2 * K) a k R (2 * h) s aa1 aa2 Yacc Nn_2 ps (fN xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) 0) heA x
    (fun Nr y =>
      (IRuns xs q Nr o0 x Nn y /\ Found.Pnp1642.VWhy xs k s (2 * h) T m b ps psPd (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps psK P1 (fun r => Wps (2 * r + 0)) Pg (cfQ xs k h s K psK K Ps ps (fun u => skH s K (tbT xs k psK s (2 * h) (2 * h)) (u + 1)) d (jAny xs k (binV pj) (2 * h) nJ) kc Wps T (binV (fN xs k Q0 (2 * h) 0)) (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) c) (binV pj) nJ
        (Q0 + 1 * (2 * h)) (binV (fN xs k Q0 (2 * h) 0))) \/
      (IRuns xs q Nr o0 x Nn2 y /\ Exists fun qs => binV qs = Q0 + 1 * (2 * h) /\ Exists fun i => i < binV (fN xs k Q0 (2 * h) 0) /\
        Found.Pnp1646.CWhy xs k (2 * h) rI (2 * h) nJ (binV (fN xs k Q0 (2 * h) 0)) (2 * kc) pj qs Wps (Found.Pnp1454.ent xs k (Q0 + 1 * (2 * h)) (2 * h) rI i))) _ _ _
    (by
      intro _ _ dz
      obtain ⟨_, _, _, bw⟩ := dz
      exact ⟨bw.2.2.1, bw.2.2.2.1⟩) H
  obtain ⟨Nr, y, r⟩ := A
  cases r with
  | inr Fl =>
    cases Fl with
    | inl F1 => exact Or.inr (Or.inl ⟨Nr, y, F1⟩)
    | inr F2 => exact Or.inr (Or.inr ⟨Nr, y, F2⟩)
  | inl P =>
    obtain ⟨⟨⟨⟨⟨N1, y1, R1, I1, os1, G1⟩, X1⟩, y0, z0, ⟨rd0, osd⟩, N2, w0, bw⟩, Bp1⟩, Rr⟩ := P
    cases hb : Found.Pnp1353.eqB (onesL (binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) (2 * h) 0))) (2 * h) []))) (onesL a) with
    | false =>
      rw [hb] at Rr
      exact Or.inr (Or.inl ⟨Nr, y, Rr⟩)
    | true =>
      obtain ⟨qs, hq, hok⟩ := X1
      exact Or.inl (Found.Pnp2025.cell_c12B (B := B) (hjBi := hjBi) (hprA := hprA) (hjB := hjB) xs k h s K psK Ps ps d pj nJ rI qs kc Wps T hTc hTn hTK hkT (binV (fN xs k Q0 (2 * h) 0)) (fun i => Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * h) + i * itemL (2 * h) T) (2 * h) 0))) (2 * h) [])) hW hall hza P1 P2 hl1 hl2 hv1 hv2 c hc m b Pg hP psPd Q0 rfl (fun i => rfl) I1 (fun i hi => rfl) hq hWr G1.2.1 hok (Q0 + 1 * (2 * h) + (binV (fN xs k Q0 (2 * h) 0)) * itemL (2 * h) T) j hj hcov R u y0 ⟨w0, bw.1⟩ Bp1 a N (fun _ => hb) G1.2.2.1)

end Found.Pnp2026

#print axioms Found.Pnp2026.chk_cellDB
