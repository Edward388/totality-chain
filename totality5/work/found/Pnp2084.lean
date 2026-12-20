/-
  T330 piece 2084. found/Pnp2084 -- the closure reads of the y copy (route (a)-2, concrete checker H10
  step (v)): when the y-copy claims pass every universal check (hallY), the W-bit word read at the cell
  of slot dd < 2K and node v + 1 is a flag bb and a value uu, and bb = true puts the value in the
  predecessor list of the skeleton at v + 1 (cl_Y). The word is the claim Cof of that slot (decC), the
  claim lies in the claim list prP (mem_prC) and prP is prH by prP_eq (Pnp1287). So the hypothesis hClY
  of chk_fullCM is a consequence of hallY.

  mem_appL, mem_appR, mem_prC, rdL_cons, cl_Y.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2068
import found.Pnp2001

namespace Found.Pnp2084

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

theorem mem_appL {α : Type} (a : α) : forall (l1 l2 : List α), a ∈ l1 -> a ∈ l1 ++ l2
  | [], _, h => nomatch h
  | b :: l1, l2, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail b (mem_appL a l1 l2 h')

theorem mem_appR {α : Type} (a : α) : forall (l1 l2 : List α), a ∈ l2 -> a ∈ l1 ++ l2
  | [], _, h => h
  | b :: l1, l2, h => List.Mem.tail b (mem_appR a l1 l2 h)

theorem mem_prC (C : Nat -> Nat -> Prod Bool Nat) (j : Nat) :
    forall K r e, r < K -> e < 2 -> Found.Pnp741.dflt (Found.Pnp1286.clm (C r e).1 (C r e).2) j ∈ Found.Pnp1287.prC C j K
  | 0, _, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | K + 1, r, e, hr, he => by
    show _ ∈ Found.Pnp1287.prC C j K ++ [_, _]
    cases Nat.lt_or_ge r K with
    | inl h => exact mem_appL _ _ _ (mem_prC C j K r e h he)
    | inr h =>
      have hrK : r = K := Nat.le_antisymm (Nat.le_of_lt_succ hr) h
      subst hrK
      cases e with
      | zero => exact mem_appR _ _ _ (List.Mem.head _)
      | succ e' =>
        cases e' with
        | zero => exact mem_appR _ _ _ (List.Mem.tail _ (List.Mem.head _))
        | succ e'' => exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ he)) (Nat.not_lt_zero _)

theorem rdL_cons (xs : List (List Bool)) (k pos W : Nat) (hW : 1 <= W) :
    Exists fun bb : Bool => Exists fun uu : List Bool => rdL xs k pos W [] = bb :: uu := by
  have hl := Found.Pnp1339.len_rdL xs k pos W
  cases hR : rdL xs k pos W [] with
  | nil =>
    rw [hR] at hl
    have h0 : W = 0 := hl.symm
    rw [h0] at hW
    exact absurd hW (Nat.not_succ_le_zero 0)
  | cons bb uu => exact ⟨bb, uu, rfl⟩

theorem cl_Y (xsY : List (List Bool)) (k W K s : Nat) (psK Wps : Nat -> List Bool) (hW : 1 <= W)
    (hallY : forall j r e w', r < K -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xsY k psK s W W)) r e (j + 1)) (j + 1)
      (Cof xsY k W W Wps (j + 1) r e).1 (Cof xsY k W W Wps (j + 1) r e).2 w')
    (v dd : Nat) (hdd : dd < 2 * K) :
    Exists fun bb => Exists fun uu =>
      rdL xsY k (binV (rA (Wps dd) (bitsW W (v + 1)))) W [] = bb :: uu /\
      (bb = true -> binV uu ∈ prH (pw 2 s) K (skH s K (tbT xsY k psK s W W)) (v + 1)) := by
  obtain ⟨i, e, hi, he, hd⟩ := Found.Pnp2068.split2 dd K hdd
  obtain ⟨bb, uu, hR⟩ := rdL_cons xsY k (binV (rA (Wps dd) (bitsW W (v + 1)))) W hW
  refine ⟨bb, uu, hR, fun hb => ?_⟩
  have hC : Cof xsY k W W Wps (v + 1) i e = (bb, binV uu) := by
    show Found.Pnp1466.decC (rdL xsY k (binV (rA (Wps (2 * i + e)) (bitsW W (v + 1)))) W []) = _
    rw [<- hd, hR]
    rfl
  have hm := mem_prC (Cof xsY k W W Wps (v + 1)) v K i e hi he
  rw [hC, hb] at hm
  have hm2 : binV uu ∈ Found.Pnp1287.prP K (Cof xsY k W W Wps) (v + 1) := List.Mem.tail v hm
  rw [Found.Pnp1287.prP_eq (pw 2 s) K _ _ hallY (v + 1)] at hm2
  exact hm2

end Found.Pnp2084

#print axioms Found.Pnp2084.mem_appL
#print axioms Found.Pnp2084.mem_appR
#print axioms Found.Pnp2084.mem_prC
#print axioms Found.Pnp2084.rdL_cons
#print axioms Found.Pnp2084.cl_Y
