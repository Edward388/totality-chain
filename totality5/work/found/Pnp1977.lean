/-
  T330 piece 1977. found/Pnp1977 -- the goal check facts hlo and hsrc from its pre-checks (route (a)-2,
  concrete checker H10-m, PNP_MAP note 91 progress 657): the passing branch of the joined check run
  (chk_goalD, Pnp1976) gives the readout pre-checks coRd of the goal block. As in goal_qcS (Pnp1577),
  they give the count compare (co_cntO) and the offset compare for set claims (co_offO) through coO
  (hco_goal, Pnp1606); the count compare gives the window bottom equation hlo (cnt_hlo, Pnp1562) and,
  with the claim checks, both compares give the source range compare hsrc (item_hsrc, Pnp1573), with
  the node field of the goal block j + 1 (hlo_goal, hsrc_goal).

  hlo_goal, hsrc_goal.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1573
import found.Pnp2082
import found.Pnp1595
import found.Pnp1606

namespace Found.Pnp1977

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
open Found.Pnp1438 (itemL)
open Found.Pnp1462 (ItemOK)
open Found.Pnp1466 (jAny)
open Found.Pnp1474 (blkI)
open Found.Pnp1279 (Cons)
open Found.Pnp1385 (bitsW)

open Found.Pnp2081 (cX)
open Found.Pnp774 (strAt)
open Found.Pnp1249 (beta)
open Found.Pnp1466 (wOf)



open Found.Pnp799 (irun_eqv irun_add')


theorem hlo_goal (xs : List (List Bool)) (k s h K T Q j : Nat) (psK P1 Wps : Nat -> List Bool) (hKT : K <= T)
    (hj : binV (fN xs k Q (2 * h) 0) = j + 1)
    (h1 : forall r, r < T -> Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP Q (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0)) (fN xs k Q (2 * h) 0) r = true) :
    forall r, r < K -> segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (j + 1)) r).1 * pw 2 s +
      binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) =
      (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (j + 1)) r).1 :=
  fun r hr => Found.Pnp1562.cnt_hlo xs k psK s (2 * h) K (j + 1) r _ hr
    (Found.Pnp1595.co_cntO xs k s h psK P1 Wps _ _ r j hj
      (Found.Pnp1606.hco_goal xs k s h T Q psK P1 Wps h1 r (Nat.lt_of_lt_of_le hr hKT)))

theorem hsrc_goal (xs : List (List Bool)) (k h s K : Nat) (psK : Nat -> List Bool) (nk : Nat) (Ps : Nat -> List Bool) (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool) (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs k (2 * h) nk Ps pcT skT e.1) (kc : Nat) (Wps : Nat -> List Bool) (T : Nat) (hTc : T <= kc) (hTn : T <= nk) (hTK : T <= K) (Q j : Nat) (hj : binV (fN xs k Q (2 * h) 0) = j + 1) (hW : 1 <= 2 * h) (hcov : CovW (prP kc (Cof xs k (2 * h) (2 * h) Wps)) J w (j + 1)) (hall : forall j r e w', r < kc -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) r e (j + 1)) (j + 1) (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).1 (Cof xs k (2 * h) (2 * h) Wps (j + 1) r e).2 w') (hfix : forall r, r < T -> forall dd, dd < 2 -> Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k Q (2 * h) 0))) (2 * h) []) = some f) (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * h) []) = true) (c : Cfg) (hc : forall r, r < T -> c.regs r = []) (P1 : Nat -> List Bool) (hl : (fN xs k Q (2 * h) 0).length = 2 * h) (hl1 : forall r, (P1 r).length = (psK r).length) (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s) (h1 : forall r, r < T -> Found.Pnp1596.coRd xs k s (2 * h) (2 * h) (itemP Q (2 * h) + 8 * (2 * h) * T) psK P1 (fun r => Wps (2 * r + 0)) (fN xs k Q (2 * h) 0) r = true) : forall r, r < T -> forall e, e < binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 1) -> rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * h) (2 * h))) (Found.Pnp1486.iVals xs k h nk Ps pcT skT d J w kc Wps j) (j + 1) r (segI (pw 2 s) (nthP (skH s K (tbT xs k psK s (2 * h) (2 * h)) (j + 1)) r).1 * pw 2 s + e) = nthC (decC (lstC xs k (2 * h) (Wps (2 * r + 0)) (Ps r) (fN xs k Q (2 * h) 0))) (binV (fldA xs k (oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r) (2 * h) 0) + e) := by
  intro r hr e he
  have t := Found.Pnp1573.item_hsrc xs k h s K psK nk Ps pcT skT d J w hw kc Wps T hTc hTn hTK Q j hj hW hcov hall hfix hza c hc (fun r => oC (itemP Q (2 * h) + 8 * (2 * h) * T) (2 * h) r)
    (fun r hr => Found.Pnp1595.co_cntO xs k s h psK P1 Wps _ _ r j hj (Found.Pnp1606.hco_goal xs k s h T Q psK P1 Wps h1 r hr))
    (fun r hr hf => Found.Pnp1595.co_offO xs k s h psK P1 Wps _ _ r j hj hl (hl1 r) (hv1 r) (Found.Pnp1606.hco_goal xs k s h T Q psK P1 Wps h1 r hr) hf)
    r hr e he
  rw [hj] at t
  exact t

end Found.Pnp1977

#print axioms Found.Pnp1977.hlo_goal
#print axioms Found.Pnp1977.hsrc_goal
