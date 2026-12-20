/-
  T330 piece 2001. found/Pnp2001 -- the claimed predecessor lists from the y copy at every node (route
  (a)-2, concrete checker H10 step (iv), PNP_MAP note 91 progress 688): the claimed predecessor list
  prP K C j reads only the claims C j r e of registers r < K (prC_congr, prP_congr). The claim table Cof
  reads, at every node, W-bit cells at the claim pointers, which lie below Y (Bd), so on two lists that
  agree below Y the claimed predecessor lists agree at every node (prP_cof, from cof_agr, Pnp1880).
  With the universal claim check of the y copy (hallY: its claims against its own skeleton) every
  claimed predecessor of node j' is below j' (hpr_Y, prP_eq, Pnp1287, and prH_lt, Pnp741): the
  predecessor bound the checker step derives from hall on the block string, now from the y copy.

  prC_congr, prP_congr, prP_cof, hpr_Y.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1999
import found.Pnp2082

namespace Found.Pnp2001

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


theorem prC_congr (C C' : Nat -> Nat -> Prod Bool Nat) (j : Nat) :
    forall k, (forall r, r < k -> forall e, e < 2 -> C r e = C' r e) -> Found.Pnp1287.prC C j k = Found.Pnp1287.prC C' j k
  | 0, _ => rfl
  | k + 1, h => by
    show Found.Pnp1287.prC C j k ++ [_, _] = Found.Pnp1287.prC C' j k ++ [_, _]
    rw [prC_congr C C' j k (fun r hr e he => h r (Nat.lt_succ_of_lt hr) e he),
      h k (Nat.lt_succ_self k) 0 (Nat.zero_lt_succ 1), h k (Nat.lt_succ_self k) 1 (Nat.lt_succ_self 1)]

theorem prP_congr (K : Nat) (C C' : Nat -> Nat -> Nat -> Prod Bool Nat)
    (h : forall j r, r < K -> forall e, e < 2 -> C j r e = C' j r e) : forall j, prP K C j = prP K C' j
  | 0 => rfl
  | j + 1 => congrArg (List.cons j) (prC_congr (C (j + 1)) (C' (j + 1)) j K (h (j + 1)))

theorem prP_cof (xs xsY : List (List Bool)) (k Y : Nat) (hA : Found.Pnp1880.AgB xs xsY k Y) (K W : Nat)
    (Wps : Nat -> List Bool) (hpK : forall i e, i < K -> e < 2 -> Found.Pnp1880.Bd Y W (Wps (2 * i + e))) :
    forall j, prP K (Cof xs k W W Wps) j = prP K (Cof xsY k W W Wps) j :=
  prP_congr K _ _ (fun j r hr e he => Found.Pnp1880.cof_agr xs xsY k Y hA W Wps j r e (hpK r e hr he))

theorem hpr_Y (xs xsY : List (List Bool)) (k Y : Nat) (hA : Found.Pnp1880.AgB xs xsY k Y) (K W s : Nat)
    (psK Wps : Nat -> List Bool) (hpK : forall i e, i < K -> e < 2 -> Found.Pnp1880.Bd Y W (Wps (2 * i + e)))
    (hallY : forall j r e w', r < K -> e < 2 ->
      LCk (tp (pw 2 s) (skH s K (tbT xsY k psK s W W)) r e (j + 1)) (j + 1)
        (Cof xsY k W W Wps (j + 1) r e).1 (Cof xsY k W W Wps (j + 1) r e).2 w') :
    forall j' i, i ∈ prP K (Cof xs k W W Wps) j' -> i < j' := by
  intro j' i hi
  rw [prP_cof xs xsY k Y hA K W Wps hpK j', Found.Pnp1287.prP_eq (pw 2 s) K _ _ hallY j'] at hi
  exact Found.Pnp741.prH_lt (pw 2 s) K _ j' i hi

end Found.Pnp2001

#print axioms Found.Pnp2001.prC_congr
#print axioms Found.Pnp2001.prP_congr
#print axioms Found.Pnp2001.prP_cof
#print axioms Found.Pnp2001.hpr_Y
