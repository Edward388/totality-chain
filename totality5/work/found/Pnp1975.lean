/-
  T330 piece 1975. found/Pnp1975 -- the register facts of the checker step from the table (route (a)-2,
  concrete checker H10-m): six hypotheses of chk_fullP (Pnp1974) only compare register numbers of the table
  (the item block Bc against Kc, F_c, Pv, Jv, Jn and the area R2; the areas R, Kt + c, L0 + c, Bc and the
  simulated registers against the cover blocks Rc .. R6 and the registers Cnt, Qs). With every register at
  3 T + 1 plus its offset they are proved region by region (r_hBo, r_qpR, r_qpE, r_qpK, r_qpL, r_qpB, with
  bf, ar, bfL of Pnp1971). chk_fullR is chk_fullP without them, and without the three repeated hypotheses
  hok_2, hTn, hTK (equal to hok_c, hTc). The statement and the call are generated from chk_fullP.

  lowT, r_hBo, r_qpR, r_qpE, r_qpK, r_qpL, r_qpB, chk_fullR.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1974
import found.Pnp2082

namespace Found.Pnp1975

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
open Found.Pnp741 (prH)
open Found.Pnp1549 (accPc)
open Found.Pnp1588 (coB)
open Found.Pnp1595 (coO)
open Found.Pnp1607 (cfQ)
open Found.Pnp1438 (itemL)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1466 (jAny)
open Found.Pnp1474 (blkI)
open Found.Pnp1279 (Cons)
open Found.Pnp1385 (bitsW)

open Found.Pnp2081 (cX)
open Found.Pnp1731 (predL)
open Found.Pnp1653 (nthL AllW putFs)
open Found.Pnp1654 (putAll AllOut)
open Found.Pnp1850 (catF)
open Found.Pnp774 (strAt)
open Found.Pnp1849 (itemF)
open Found.Pnp1650 (HonI)
open Found.Pnp1861 (roZ)
open Found.Pnp1249 (beta)
open Found.Pnp1466 (wOf)

open Found.Pnp1921 (CodeAt)


open Found.Pnp799 (irun_eqv irun_add')


theorem lowT (T i : Nat) (hi : i < T) : i < 3 * T + 1 /\ Ab T i < 3 * T + 1 /\ Be T i < 3 * T + 1 := by
  have e : T + (T + T + 1) = 3 * T + 1 := by nat_lin
  have bT : i + (T + T + 1) < 3 * T + 1 := by rw [e.symm]; exact Nat.add_lt_add_right hi (T + T + 1)
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right i (T + T + 1)) bT,
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_right (Nat.le_add_right T T) 1) i) bT, bT⟩

theorem r_hBo (T : Nat) : forall i, (3 * T + 1 + 310) <= i -> i < (3 * T + 1 + 310) + 26 -> Nat.beq i (3 * T + 1 + 4) = false /\ Nat.beq i (3 * T + 1 + 5) = false /\ Nat.beq i (3 * T + 1 + 6) = false /\ (i < (3 * T + 1 + 206) \/ (3 * T + 1 + 206) + 92 <= i) /\ Nat.beq i (3 * T + 1 + 7) = false /\ Nat.beq i (3 * T + 1 + 8) = false :=
  fun i h1 h2 => ⟨(Found.Pnp1971.bf (3 * T + 1) _ 310 336 4 h1 h2 (Or.inr rfl)), (Found.Pnp1971.bf (3 * T + 1) _ 310 336 5 h1 h2 (Or.inr rfl)), (Found.Pnp1971.bf (3 * T + 1) _ 310 336 6 h1 h2 (Or.inr rfl)), Found.Pnp1971.ar (3 * T + 1) i 310 336 206 h1 h2 (Or.inr rfl), (Found.Pnp1971.bf (3 * T + 1) _ 310 336 7 h1 h2 (Or.inr rfl)), (Found.Pnp1971.bf (3 * T + 1) _ 310 336 8 h1 h2 (Or.inr rfl))⟩

theorem r_qpR (T : Nat) : forall c, c < 92 -> (((3 * T + 1 + 114) + c < (3 * T + 1 + 344) /\ Nat.beq ((3 * T + 1 + 114) + c) (3 * T + 1 + 343) = false /\ Nat.beq ((3 * T + 1 + 114) + c) (3 * T + 1 + 342) = false) \/ (3 * T + 1 + 620) + 92 <= (3 * T + 1 + 114) + c) :=
  fun c hc => Or.inl ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (3 * T + 1 + 114)) (Found.Pnp1971.lel (3 * T + 1) 206 344 rfl), (Found.Pnp1971.bf (3 * T + 1) _ 114 206 343 (Nat.le_add_right (3 * T + 1 + 114) c) (Nat.add_lt_add_left hc (3 * T + 1 + 114)) (Or.inl rfl)), (Found.Pnp1971.bf (3 * T + 1) _ 114 206 342 (Nat.le_add_right (3 * T + 1 + 114) c) (Nat.add_lt_add_left hc (3 * T + 1 + 114)) (Or.inl rfl))⟩

theorem r_qpE (T : Nat) : forall i, i < T -> ((i < (3 * T + 1 + 344) /\ Nat.beq (i) (3 * T + 1 + 343) = false /\ Nat.beq (i) (3 * T + 1 + 342) = false) \/ (3 * T + 1 + 620) + 92 <= i) /\ ((Ab T i < (3 * T + 1 + 344) /\ Nat.beq (Ab T i) (3 * T + 1 + 343) = false /\ Nat.beq (Ab T i) (3 * T + 1 + 342) = false) \/ (3 * T + 1 + 620) + 92 <= Ab T i) /\ ((Be T i < (3 * T + 1 + 344) /\ Nat.beq (Be T i) (3 * T + 1 + 343) = false /\ Nat.beq (Be T i) (3 * T + 1 + 342) = false) \/ (3 * T + 1 + 620) + 92 <= Be T i) :=
  fun i hi => ⟨Or.inl ⟨Nat.lt_of_lt_of_le (lowT T i hi).1 (Nat.le_add_right (3 * T + 1) 344), Found.Pnp1971.bfL (3 * T + 1) _ 343 (lowT T i hi).1, Found.Pnp1971.bfL (3 * T + 1) _ 342 (lowT T i hi).1⟩, Or.inl ⟨Nat.lt_of_lt_of_le (lowT T i hi).2.1 (Nat.le_add_right (3 * T + 1) 344), Found.Pnp1971.bfL (3 * T + 1) _ 343 (lowT T i hi).2.1, Found.Pnp1971.bfL (3 * T + 1) _ 342 (lowT T i hi).2.1⟩, Or.inl ⟨Nat.lt_of_lt_of_le (lowT T i hi).2.2 (Nat.le_add_right (3 * T + 1) 344), Found.Pnp1971.bfL (3 * T + 1) _ 343 (lowT T i hi).2.2, Found.Pnp1971.bfL (3 * T + 1) _ 342 (lowT T i hi).2.2⟩⟩

theorem r_qpK (T : Nat) : forall c, 1 <= c -> c <= 11 -> (((3 * T + 1 + 309) + c < (3 * T + 1 + 344) /\ Nat.beq ((3 * T + 1 + 309) + c) (3 * T + 1 + 343) = false /\ Nat.beq ((3 * T + 1 + 309) + c) (3 * T + 1 + 342) = false) \/ (3 * T + 1 + 620) + 92 <= (3 * T + 1 + 309) + c) :=
  fun _c h1c hcc => Or.inl ⟨Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left hcc (3 * T + 1 + 309)) (Nat.lt_succ_self _)) (Found.Pnp1971.lel (3 * T + 1) 321 344 rfl), (Found.Pnp1971.bf (3 * T + 1) _ 310 321 343 (Nat.add_le_add_left h1c (3 * T + 1 + 309)) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hcc (3 * T + 1 + 309)) (Nat.lt_succ_self _)) (Or.inl rfl)), (Found.Pnp1971.bf (3 * T + 1) _ 310 321 342 (Nat.add_le_add_left h1c (3 * T + 1 + 309)) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hcc (3 * T + 1 + 309)) (Nat.lt_succ_self _)) (Or.inl rfl))⟩

theorem r_qpL (T : Nat) : forall c, 1 <= c -> c <= 10 -> (((3 * T + 1 + 298) + c < (3 * T + 1 + 344) /\ Nat.beq ((3 * T + 1 + 298) + c) (3 * T + 1 + 343) = false /\ Nat.beq ((3 * T + 1 + 298) + c) (3 * T + 1 + 342) = false) \/ (3 * T + 1 + 620) + 92 <= (3 * T + 1 + 298) + c) :=
  fun _c h1c hcc => Or.inl ⟨Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.add_le_add_left hcc (3 * T + 1 + 298)) (Nat.lt_succ_self _)) (Found.Pnp1971.lel (3 * T + 1) 309 344 rfl), (Found.Pnp1971.bf (3 * T + 1) _ 299 309 343 (Nat.add_le_add_left h1c (3 * T + 1 + 298)) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hcc (3 * T + 1 + 298)) (Nat.lt_succ_self _)) (Or.inl rfl)), (Found.Pnp1971.bf (3 * T + 1) _ 299 309 342 (Nat.add_le_add_left h1c (3 * T + 1 + 298)) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hcc (3 * T + 1 + 298)) (Nat.lt_succ_self _)) (Or.inl rfl))⟩

theorem r_qpB (T : Nat) : forall i, (3 * T + 1 + 310) <= i -> i < (3 * T + 1 + 310) + 26 -> ((i < (3 * T + 1 + 344) /\ Nat.beq (i) (3 * T + 1 + 343) = false /\ Nat.beq (i) (3 * T + 1 + 342) = false) \/ (3 * T + 1 + 620) + 92 <= i) :=
  fun _i h1 h2 => Or.inl ⟨Nat.lt_of_lt_of_le h2 (Found.Pnp1971.lel (3 * T + 1) 336 344 rfl), (Found.Pnp1971.bf (3 * T + 1) _ 310 336 343 h1 h2 (Or.inl rfl)), (Found.Pnp1971.bf (3 * T + 1) _ 310 336 342 h1 h2 (Or.inl rfl))⟩

theorem chk_fullR (L : Nat)
    (xs0 : List (List Bool))
    (h K : Nat)
    (psK : Nat -> List Bool)
    (d : V2)
    (pj : List Bool)
    (Wps : Nat -> List Bool)
    (c : Cfg)
    (j : Nat)
    (xs : List (List Bool))
    (q : List IIns)
    (o0 WS SS : Nat)
    (Kc F_c Pv R2 Jv Jn : Nat)
    (k R M u : Nat)
    (T Nn S t D2 b : Nat)
    (vr Kt : Nat)
    (ps : List Bool)
    (L0 : Nat)
    (psPd : List Bool)
    (Ps : Nat -> List Bool)
    (Pg : List IIns)
    (Bc : Nat)
    (hok_c : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (m s : Nat)
    (Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B : Nat)
    (rI : Nat)
    (Nn_2 : Nat)
    (hreg_2 : forall r, r < T -> (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).regs r = decN xs k (itemP ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * r) (2 * (h + 1)) ((fun r => Wps (2 * r + 0)) r) ((fun r => Wps (2 * r + 1)) r) (Ps r) (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))
    (hpc_2 : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (fN xs k (((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0) * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0))
    (DS : Nat)
    (hTc : T <= K)
    (hkT : K <= T)
    (hW : 1 <= 2 * (h + 1))
    (hall : forall j r e w', r < K -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) r e (j + 1)) (j + 1) (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).2 w')
    (hc : forall r, r < T -> c.regs r = [])
    (hP : ClosedP Pg)
    (hWr : 2 * (h + 1) + rI = itemL (2 * (h + 1)) T)
    (hj : binV (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = j + 1)
    (hcov : CovW (prP K (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps)) (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0))) (j + 1))
    (a N : Nat)
    (Yacc : Nat)
    (Eacc : Nat)
    (ya : Nat -> List Bool)
    (hEl : q.length <= Eacc)
    (hNl : q.length <= Nn_2)
    (hne : Not (Eacc = Nn_2))
    (pr : Nat -> List Nat)
    (jt : Nat)
    (hpr : forall j i, i ∈ pr j -> i < j)
    (hJ0 : (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) 0 = true)
    (hRep : Found.Pnp1732.JRep xs k pj (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0)) (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))))
    (hp1 : forall w, w ∈ pr (w + 1))
    (hWc : forall i, i < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length -> Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) i + 1 < pw 2 (2 * (h + 1)))
    (hcount : binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0) = (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length)
    (zhok : Found.Pnp1256.ProgOK m xs Pg T)
    (hCl : forall i, i < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length -> forall dd, dd < 2 * K -> Exists fun bb => Exists fun uu =>
      rdL xs k (binV (rA (Wps dd) (bitsW (2 * (h + 1)) (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) i + 1)))) (2 * (h + 1)) [] = bb :: uu /\
      (bb = true -> binV uu ∈ pr (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) i + 1)))
    (hsz : m + b <= pw 2 s)
    (hb : 1 <= pw 2 s)
    (hcw : c.pc <= Pg.length)
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) = some f)
    (hacc : allA xs k s (2 * (h + 1)) (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) (itemP ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1))) (fun r => Wps (2 * r + 0))
      (fun r => Wps (2 * r + 1)) Ps psK (Found.Pnp1973.P1f L s psK) (Found.Pnp1973.P2f L s (2 * (h + 1)) psK) (Found.Pnp1973.P1f L s psK) T = true)
    (dB : List Bool)
    (hend : mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0)))
        xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []))
    (hd : binV (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = binV dB + 1)
    (hdl : dB.length = 2 * (h + 1))
    (hst : binV (fN xs k (((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA ps dB)) (2 * (h + 1)) []))
    (hle : binV (fN xs k (((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) (2 * (h + 1)) (psO r) (Ps r) (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0)))
        xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < K ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (oC (itemP ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0))) K Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * (h + 1)) (psO r) (Ps r) (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (binV (fldA xs k (oC (itemP ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 0) + e))
    (hE : forall r, r < K -> SkEq xs k s (2 * (h + 1)) (psK r) ((Found.Pnp1973.P1f L s psK) r) ((Found.Pnp1973.P2f L s (2 * (h + 1)) psK) r) (Ps r) (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))
    (hokP : Found.Pnp1256.ProgOK m xs Pg K)
    (hpd : binV (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA psPd (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) + 1)
    (F : Nat -> Nat -> List Bool)
    (hG : forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (Wps (2 * r + 0)) (Ps r) (fN xs k ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + 1 * (2 * (h + 1)) + (binV (fN xs k (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) m xs0 Pg b (pw 2 s) c r (j + 1) (binV (F r 1)) (binV (F r 0)))
    (hf0 : forall r, r < K -> F r 0 = bitsW (2 * (h + 1)) (Found.Pnp1713.kk m xs0 Pg b s c r (j + 1)))
    (hkv : forall r, r < K -> Found.Pnp1713.kk m xs0 Pg b s c r (j + 1) < pw 2 (2 * (h + 1)))
    (xsY : List (List Bool))
    (Y : Nat)
    (hA : Found.Pnp1880.AgB xs xsY k Y)
    (hPs : forall r, r < K -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Ps r))
    (hpK : forall i e, i < K -> e < 2 -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Wps (2 * i + e)))
    (hps : Found.Pnp1880.Bd Y (2 * (h + 1)) ps)
    (hpdB : Found.Pnp1880.Bd Y (2 * (h + 1)) psPd)
    (hLe : forall ix, ix < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length -> Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) ix + 1 <= (j + 1))
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) c i v < pw 2 (s + (2 * (h + 1))))
    (hN : forall ix, ix < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length -> (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) ix) + 1 < pw 2 (2 * h + 1))
    (hb_x : b <= pw 2 s)
    (R_x : Nat -> List (List Bool))
    (hS_x : pw 2 s < pw 2 (2 * (h + 1)))
    (hR_x : forall ix, (R_x ix).length = 8 * T)
    (hAW : forall ix, Found.Pnp1653.AllW (2 * (h + 1)) (R_x ix))
    (hRT : forall ix, ix < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length -> forall i, i < T -> Found.Pnp1857.RecT m xs0 Pg b s (2 * (h + 1)) (2 * h + 1) c (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) ix + 1)
      (fun i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) ix + 1)).regs i).length - beta m xs0 Pg b (pw 2 s) c i (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) ix + 1))) (R_x ix) i)
    (N_x : Nat)
    (g : Nat -> Bool)
    (cs : List (Prod Nat (List Bool)))
    (cnt : List Bool)
    (hcnt : cnt.length = (2 * (h + 1)))
    (hNb : (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + (1 + (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length * (2 + 10 * T)) * (2 * (h + 1)) <= N_x)
    (hPW : Pg.length < pw 2 (2 * (h + 1)))
    (xs1 : List (List Bool))
    (hxs : xs = Found.Pnp1865.setS xs1 k (Found.Pnp1898.fnL (putAll cs (putFs (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) (2 * (h + 1)) (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) ix + 1)).pc) i) (R_x i) ((roZ h s m xs0 Pg b c (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt))) i) T) (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length) g)) N_x))
    (hxs0 : xs0 = Found.Pnp1865.setS xs1 k [])
    (hk1 : k < xs1.length)
    (hPk : forall n k' i e z o, Found.Pnp774.inthI Pg n = some (Found.Pnp774.IIns.rdx k' i e z o) -> Not (k' = k))
    (hBO : Found.Pnp1899.BlkOut (0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) ((0 + 1 * (2 * (h + 1)) + binV (fN xs k 0 (2 * (h + 1)) 0) * (2 * (h + 1))) + (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)) ix + 1)).pc) i) (R_x i) ((roZ h s m xs0 Pg b c (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt))) i) T) (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) jt)).length).length * (2 * (h + 1))) cs)
    (hJY : binV pj + (binV (fN xs k 0 (2 * (h + 1)) 0)) * (2 * (h + 1)) <= Y)
    (Bw : Nat)
    (hTY : forall v, v <= j + 1 + 1 -> forall r, r < K -> Found.Pnp1415.cPos psK v r + s + (2 * (h + 1)) + (2 * (h + 1)) <= Y)
    (hHY : forall u, u <= j + 1 -> (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) u = Found.Pnp1254.skT m xs0 Pg b (pw 2 s) c K u)
    (hIY : forall u, u < j + 1 -> Found.Pnp1877.TFH xsY xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) u)
    (D P : Nat)
    (lqQ : Found.Pnp1921.CodeAt q o0 (Found.Pnp1956.QL o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK (Found.Pnp1973.P1f L s psK) (Found.Pnp1973.P2f L s (2 * (h + 1)) psK) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) Pg ps psPd))
    (e_S : S = 3 * T + 1 + 0)
    (e_t : t = 3 * T + 1 + 1)
    (e_u : u = 3 * T + 1 + 2)
    (e_M : M = 3 * T + 1 + 3)
    (e_Kc : Kc = 3 * T + 1 + 4)
    (e_F_c : F_c = 3 * T + 1 + 5)
    (e_Pv : Pv = 3 * T + 1 + 6)
    (e_Jv : Jv = 3 * T + 1 + 7)
    (e_Jn : Jn = 3 * T + 1 + 8)
    (e_vr : vr = 3 * T + 1 + 9)
    (e_WS : WS = 3 * T + 1 + 10)
    (e_SS : SS = 3 * T + 1 + 11)
    (e_R : R = 3 * T + 1 + 114)
    (e_R2 : R2 = 3 * T + 1 + 206)
    (e_L0 : L0 = 3 * T + 1 + 298)
    (e_Kt : Kt = 3 * T + 1 + 309)
    (e_Bc : Bc = 3 * T + 1 + 310)
    (_e_B : B = 3 * T + 1 + 336)
    (e_WS2 : WS2 = 3 * T + 1 + 336)
    (e_RS : RS = 3 * T + 1 + 337)
    (e_WC : WC = 3 * T + 1 + 338)
    (e_QB : QB = 3 * T + 1 + 339)
    (e_PJs : PJs = 3 * T + 1 + 340)
    (e_nJs : nJs = 3 * T + 1 + 341)
    (e_Qs : Qs = 3 * T + 1 + 342)
    (e_Cnt : Cnt = 3 * T + 1 + 343)
    (e_Rc : Rc = 3 * T + 1 + 344)
    (e_R4 : R4 = 3 * T + 1 + 436)
    (e_R5 : R5 = 3 * T + 1 + 528)
    (e_R6 : R6 = 3 * T + 1 + 620)
    (hNn : q.length <= Nn)
    (hwK : forall r, (psK r).length = L)
    (hwPs : forall r, (Ps r).length = L)
    (hwW : forall d, (Wps d).length = L)
    (eD : D = 13 * L + 1938)
    (eD2 : D2 = 13 * L + 1103)
    (eP : P = L)
    (eDS : DS = 7 * L + 631)
    (oH : Nat)
    (hH : CodeAt q oH (Found.Pnp1971.HeadL oH k Nn (2 * (h + 1)) (L + 40) T (3 * T + 1) s m b rI Ps pj))
    (e_o0 : o0 = oH + Found.Pnp1961.hlen (Found.Pnp1968.csA (3 * T + 1 + 10) (3 * T + 1 + 712) (2 * (h + 1))) + 44 + 199 + 24 + (L + 40) * T + Found.Pnp1961.hlen (Found.Pnp1971.csH (3 * T + 1) s m b (2 * (h + 1)) rI pj))
    (ho : o0 < q.length)
    (hpj : binV pj = 0 + 1 * (2 * (h + 1)))
    (Nr : Nat)
    (hrunF : IRuns xs q Nr oH (fun _ => []) Eacc ya)
    (hneN : Not (Eacc = Nn))
    (hbP : forall r, Found.Pnp676.val (psK r) + s + (2 * (h + 1)) < Found.Pnp676.p2 L) :
    (forall w, (forall e, e ∈ w -> e.1 < j + 1) -> w.length <= Bw -> Cons d (prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (F2 m xs0 Pg b (pw 2 s) c K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) w ->
      CovW (prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) w (j + 1) ->
      Qc (F2 m xs0 Pg b (pw 2 s) c K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) (accPc a) N (j + 1)
        (valW d (prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (F2 m xs0 Pg b (pw 2 s) c K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) w (j + 1)) (look (vw d (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xs k 0 (2 * (h + 1)) 0))) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) w) ((prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (j + 1)))) /\
    Found.Pnp1877.TFH xsY xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) (j + 1) := by
  subst e_S e_t e_u e_M e_Kc e_F_c e_Pv e_Jv e_Jn e_vr e_WS e_SS e_R e_R2 e_L0 e_Kt e_Bc _e_B e_WS2 e_RS e_WC e_QB e_PJs e_nJs e_Qs e_Cnt e_Rc e_R4 e_R5 e_R6
  exact Found.Pnp1974.chk_fullP L xs0 h K psK d pj Wps c j xs q o0 _ _ _ _ _ _ _ _ k _ _ _ T Nn _ _ D2 b _ _ ps _ psPd Ps Pg _ hok_c (Found.Pnp1975.r_hBo T) m s _ _ _ _ _ _ _ _ _ _ _ _ Nn2 _ rI Nn_2 hok_c hreg_2 hpc_2 DS (Found.Pnp1975.r_qpR T) (Found.Pnp1975.r_qpE T) (Found.Pnp1975.r_qpK T) (Found.Pnp1975.r_qpL T) (Found.Pnp1975.r_qpB T) hTc hTc hTc hkT hW hall hc hP hWr hj hcov a N Yacc Eacc ya hEl hNl hne pr jt hpr hJ0 hRep hp1 hWc hcount zhok hCl hsz hb hcw hfix hacc dB hend hd hdl hst hle psO hokS hlo hsrc hE hokP hpd F hG hf0 hkv xsY Y hA hPs hpK hps hpdB hLe hB hN hb_x R_x hS_x hR_x hAW hRT N_x g cs cnt hcnt hNb hPW xs1 hxs hxs0 hk1 hPk hBO hJY Bw hTY hHY hIY D P lqQ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hNn hwK hwPs hwW eD eD2 eP eDS oH hH e_o0 ho hpj Nr hrunF hneN hbP

end Found.Pnp1975

#print axioms Found.Pnp1975.lowT
#print axioms Found.Pnp1975.r_hBo
#print axioms Found.Pnp1975.r_qpR
#print axioms Found.Pnp1975.r_qpE
#print axioms Found.Pnp1975.r_qpK
#print axioms Found.Pnp1975.r_qpL
#print axioms Found.Pnp1975.r_qpB
#print axioms Found.Pnp1975.chk_fullR
