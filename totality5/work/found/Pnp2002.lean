/-
  T330 piece 2002. found/Pnp2002 -- the universal claim check moved to the block string up to the
  goal block (route (a)-2, concrete checker H10 step (iv), PNP_MAP note 91 progress 689): the check
  LCk p n fl u w' reads p only below n (lck_congrB). The touch predicate tp sz H r e w reads the
  skeleton H at w and at the node it is asked about (tp_congr), so below w + 1 it only needs H at nodes
  up to w. The skeleton of the block string agrees with that of the y copy at nodes up to j + 2 (hTY,
  skH_agr, Pnp1902) and the claims agree at every node (cof_agr, Pnp1880), so the universal claim
  check of the y copy gives that of the block string at every node j' + 1 <= j + 2 (hallB_of_Y).

  lck_congrB, tp_congr, hallB_of_Y.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2001
import found.Pnp2082

namespace Found.Pnp2002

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


theorem lck_congrB (f g : Nat -> Bool) (n : Nat) (h : forall m, m < n -> f m = g m) (fl : Bool) (u w' : Nat)
    (hl : LCk f n fl u w') : LCk g n fl u w' := by
  cases fl with
  | true =>
    obtain ⟨a, bb, cc⟩ := hl
    exact ⟨a, (h u a).symm.trans bb, fun x y => (h w' y).symm.trans (cc x y)⟩
  | false => exact fun x => (h w' x).symm.trans (hl x)

theorem tp_congr (sz : Nat) (H H' : Nat -> List (Prod Nat Nat)) (r e w : Nat) (h : forall u, u <= w -> H u = H' u)
    (m : Nat) (hm : m < w + 1) : tp sz H r e w m = tp sz H' r e w m := by
  show (!(Nat.ble ((segI sz (Found.Pnp740.nthP (H w) r).1 + e) * sz + sz) (Found.Pnp740.nthP (H m) r).1)) =
    (!(Nat.ble ((segI sz (Found.Pnp740.nthP (H' w) r).1 + e) * sz + sz) (Found.Pnp740.nthP (H' m) r).1))
  rw [h w (Nat.le_refl w), h m (Nat.le_of_lt_succ hm)]

theorem hallB_of_Y (xs xsY : List (List Bool)) (k Y : Nat) (hA : Found.Pnp1880.AgB xs xsY k Y) (K W s : Nat)
    (psK Wps : Nat -> List Bool) (j : Nat)
    (hpK : forall i e, i < K -> e < 2 -> Found.Pnp1880.Bd Y W (Wps (2 * i + e)))
    (hTY : forall v, v <= j + 1 + 1 -> forall r, r < K -> Found.Pnp1415.cPos psK v r + s + W + W <= Y)
    (hallY : forall j r e w', r < K -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xsY k psK s W W)) r e (j + 1)) (j + 1)
        (Cof xsY k W W Wps (j + 1) r e).1 (Cof xsY k W W Wps (j + 1) r e).2 w') :
    forall j' r e w', j' <= j + 1 -> r < K -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xs k psK s W W)) r e (j' + 1)) (j' + 1)
        (Cof xs k W W Wps (j' + 1) r e).1 (Cof xs k W W Wps (j' + 1) r e).2 w' := by
  intro j' r e w' hj hr he
  rw [Found.Pnp1880.cof_agr xs xsY k Y hA W Wps (j' + 1) r e (hpK r e hr he)]
  exact lck_congrB _ _ (j' + 1) (fun m hm => (tp_congr (pw 2 s) _ _ r e (j' + 1)
    (fun u hu => Found.Pnp1902.skH_agr xs xsY k Y hA psK s K W W u
      (hTY u (Nat.le_trans hu (Nat.succ_le_succ hj)))) m (Nat.lt_succ_of_lt hm)).symm) _ _ _ (hallY j' r e w' hr he)

end Found.Pnp2002

#print axioms Found.Pnp2002.lck_congrB
#print axioms Found.Pnp2002.tp_congr
#print axioms Found.Pnp2002.hallB_of_Y
