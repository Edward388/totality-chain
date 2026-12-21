/-
  T330 piece 2207. found/Pnp2207 -- the checker soundness with the label bounds given on the label-free
  end of the program (chain 1, (na5)).

  sound_accF11 (Pnp2205) asks o0 + |QL ...| <= Nn_2, Nn, Nn2, Er, where the list QL itself holds these
  labels. With all widths L (psK, Ps, Wps of length L, P1f, P2f and the zero blocks bin L 0 of length L),
  the width equations of ql_end (Pnp2178) hold (wD, wD2, wD2b, wDS), so o0 + |QL ...| is the label-free
  value E = e1I (Ex2V ...) + D2 T + DS K + (a + |ps| + 62). sound_accF12 asks E <= each label instead: the
  labels can then be chosen after E (for instance E, E + 1, E + 2, E + 3).
    * ar_D, ar_D2, ar_DS, wD, wD2, wD2b, wDS, sound_accF12.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2205
import lib.Semi

open Found.Pnp774 (binV)
open Found.Pnp1279 (CovW)
open Found.Pnp1415 (tbT cPos)
open Found.Pnp1726 (nthN)
open Found.Pnp743 (Val)
open Found.Pnp744 (EqvK)
open Found.Pnp671 (tops)
open Found.Pnp1244 (St)
open Found.Pnp1254 (skT)
open Found.Pnp1255 (valT)
open Found.Pnp1429 (EntOk)
open Found.Pnp1279 (lk vw)
open Found.Pnp1287 (prP)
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
open Found.Pnp1921 (CodeAt)
open Found.Pnp799 (irun_eqv irun_add')
open Found.Pnp1256 (ProgOK)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1772 (dlyP)
open Found.Pnp1775 (eR)
open Found.Pnp1777 (jOff)
open Found.Pnp2108 (ZT chkT)
open Found.Pnp774 (irun)
open Found.Pnp2109 (encB decB dec_enc lt_pw_self getN app_assoc')
open Found.Pnp2114 (revOnto)
open Found.Pnp2115 (vR decNs2 decNs2_sur num_code2 app_nil')
open Found.Pnp2118

namespace Found.Pnp2207

set_option autoImplicit false

theorem ar_D (L : Nat) : 2 * L + 2 * L + L + L + L + 3 * L + 3 * L + 1938 = 13 * L + 1938 := by lib_nat

theorem ar_D2g (L c1 c2 c3 c4 c5 : Nat) : c1 + (L + L + L + c2) + (L + L + L + L + L + L + L + c3) + c4 +
    (2 * L + L + c5) = 13 * L + (c1 + c2 + c3 + c4 + c5) := by lib_nat

theorem ar_D2 (L : Nat) : 112 + (L + L + L + 160) + (L + L + L + L + L + L + L + 513) + 26 + (2 * L + L + 292) =
    13 * L + 1103 := ar_D2g L 112 160 513 26 292

theorem ar_DS (L : Nat) : 2 * L + 2 * L + 2 * L + L + 631 = 7 * L + 631 := by lib_nat

theorem wD (L s h : Nat) (psK Ps Wps : Nat -> List Bool) (hwK : forall r, (psK r).length = L)
    (hwPs : forall r, (Ps r).length = L) (hwW : forall d, (Wps d).length = L) :
    forall i, 2 * (Found.Pnp1973.P1f L s psK i).length + 2 * (Ps i).length + (psK i).length +
      (Found.Pnp1973.P1f L s psK i).length + (Found.Pnp1973.P2f L s (2 * (h + 1)) psK i).length +
      3 * (Wps (2 * i + 0)).length + 3 * (Wps (2 * i + 1)).length + 1938 = 13 * L + 1938 := fun i => by
  rw [Found.Pnp1973.p1_len L s psK hwK i, Found.Pnp1973.p2_len L s (2 * (h + 1)) psK hwK i, hwK i, hwPs i,
    hwW (2 * i + 0), hwW (2 * i + 1)]
  exact ar_D L

theorem wD2 (L s : Nat) (psK Ps Wps : Nat -> List Bool) (hwK : forall r, (psK r).length = L)
    (hwPs : forall r, (Ps r).length = L) (hwW : forall d, (Wps d).length = L) :
    forall r, Found.Pnp1953.cLen (psK r) (Found.Pnp686.bin L 0) (Found.Pnp686.bin L 0) (Found.Pnp686.bin L 0)
      (Found.Pnp1973.P1f L s psK r) (Found.Pnp686.bin L 0) (Wps (2 * r + 0)) (Found.Pnp686.bin L 0)
      (Found.Pnp686.bin L 0) + (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = 13 * L + 1103 := fun r => by
  unfold Found.Pnp1953.cLen
  rw [Found.Pnp1973.p1_len L s psK hwK r, hwK r, hwPs r, hwW (2 * r + 0), Found.Pnp686.len_bin]
  exact ar_D2 L

theorem wD2b (L s : Nat) (psK Ps Wps : Nat -> List Bool) (hwK : forall r, (psK r).length = L)
    (hwPs : forall r, (Ps r).length = L) (hwW : forall d, (Wps d).length = L) :
    forall r, Found.Pnp1945.cLen (psK r) (Found.Pnp686.bin L 0) (Found.Pnp686.bin L 0) (Found.Pnp686.bin L 0)
      (Found.Pnp1973.P1f L s psK r) (Found.Pnp686.bin L 0) (Wps (2 * r + 0)) (Found.Pnp686.bin L 0)
      (Found.Pnp686.bin L 0) + (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = 13 * L + 1103 := fun r => by
  unfold Found.Pnp1945.cLen
  rw [Found.Pnp1973.p1_len L s psK hwK r, hwK r, hwPs r, hwW (2 * r + 0), Found.Pnp686.len_bin]
  exact ar_D2 L

theorem wDS (L s h : Nat) (psK Ps : Nat -> List Bool) (hwK : forall r, (psK r).length = L)
    (hwPs : forall r, (Ps r).length = L) :
    forall r, 2 * (psK r).length + 2 * (Found.Pnp1973.P1f L s psK r).length +
      2 * (Found.Pnp1973.P2f L s (2 * (h + 1)) psK r).length + (Ps r).length + 631 = 7 * L + 631 := fun r => by
  rw [Found.Pnp1973.p1_len L s psK hwK r, Found.Pnp1973.p2_len L s (2 * (h + 1)) psK hwK r, hwK r, hwPs r]
  exact ar_DS L

/-- sound_accF11 with the four label bounds given on the label-free end E of the program. -/
theorem sound_accF12
    (P0 : List IIns)
    (b0 : Nat)
    (xs1 : List (List Bool))
    (L : Nat)
    (h : Nat)
    (K : Nat)
    (psK : Nat -> List Bool)
    (d : V2)
    (pj : List Bool)
    (Wps : Nat -> List Bool)
    (xsY : List (List Bool))
    (q : List IIns)
    (o0 : Nat)
    (k : Nat)
    (T : Nat)
    (Nn : Nat)
    (ps : List Bool)
    (psPd : List Bool)
    (Ps : Nat -> List Bool)
    (hok_c : forall n ins, inthI (dlyP P0 (b0 + 1)) n = some ins -> SOk T ins)
    (m : Nat)
    (s : Nat)
    (Nn2 : Nat)
    (Nn_2 : Nat)
    (hTc : T <= K)
    (hkT : K <= T)
    (hc : forall r, r < T -> (Cfg.mk (P0.length + 1) eR).regs r = [])
    (hP : ClosedP (dlyP P0 (b0 + 1)))
    (a : Nat)
    (N : Nat)
    (Yacc : Nat)
    (zhok : Found.Pnp1256.ProgOK m (Found.Pnp1865.setS xs1 k []) (dlyP P0 (b0 + 1)) T)
    (hsz : m + (b0 + 1) <= pw 2 s)
    (hcw : (Cfg.mk (P0.length + 1) eR).pc <= (dlyP P0 (b0 + 1)).length)
    (hokP : Found.Pnp1256.ProgOK m (Found.Pnp1865.setS xs1 k []) (dlyP P0 (b0 + 1)) K)
    (hb_x : (b0 + 1) <= pw 2 s)
    (hPW : (dlyP P0 (b0 + 1)).length < pw 2 (2 * (h + 1)))
    (hk1 : k < xs1.length)
    (hPk : forall n k' i e z o, Found.Pnp774.inthI (dlyP P0 (b0 + 1)) n = some (Found.Pnp774.IIns.rdx k' i e z o) -> Not (k' = k))
    (hwK : forall r, (psK r).length = L)
    (hwPs : forall r, (Ps r).length = L)
    (hwW : forall d, (Wps d).length = L)
    (hpj : binV pj = 0 + 1 * (2 * (h + 1)))
    (hbP : forall r, Found.Pnp676.val (psK r) + s + (2 * (h + 1)) < Found.Pnp676.p2 L)
    (hYb : forall p, p < (binV pj + (binV (fN xsY k 0 (2 * (h + 1)) 0)) * (2 * (h + 1))) -> Exists fun bb => Found.Pnp774.strAt xsY k p = some bb)
    (hsW : s + 2 <= (2 * (h + 1)))
    (c_hP : ClosedP P0)
    (c_hokP : ProgOK m (Found.Pnp1865.setS xs1 k []) P0 K)
    (c_hN : 1 <= N)
    (hNW : N + 1 < pw 2 (2 * h + 1))
    (hHalt : Found.Pnp774.inthI (dlyP P0 (b0 + 1)) (Found.Pnp1244.St m (Found.Pnp1865.setS xs1 k []) (dlyP P0 (b0 + 1)) (b0 + 1) (Cfg.mk (P0.length + 1) eR) (N + 1)).pc = none)
    (hRun : (b0 + 1) * (N + 1) < pw 2 (2 * (h + 1)))
    (hTh : Found.Pnp1277.th (K + K + 1) 4 <= N + 1)
    (hwps : ps.length = L)
    (hwpd : psPd.length = L)
    (hYL : pw 2 (L + (2 * (h + 1))) + s + (2 * (h + 1)) + (2 * (h + 1)) <= (binV pj + (binV (fN xsY k 0 (2 * (h + 1)) 0)) * (2 * (h + 1))))
    (k2 : Nat)
    (Er : Nat)
    (hk2 : Not (k = k2))
    (hk2' : k2 < xs1.length)
    (hq : q = Found.Pnp2175.MainL 0 k k2 Er K s (2 * (h + 1)) N psK Ps Wps ps pj Nn (L + 40) T (3 * T + 1) m (b0 + 1) (1 * (2 * (h + 1)) + 8 * (2 * (h + 1)) * T + T * (2 * (2 * (h + 1)))) (Found.Pnp1956.QL o0 k (3 * T + 1 + 114) (3 * T + 1 + 10) (3 * T + 1 + 11) (3 * T + 1 + 4) (3 * T + 1 + 5) (3 * T + 1 + 3) (3 * T + 1 + 2) T Nn (3 * T + 1 + 0) (3 * T + 1 + 1) (3 * T + 1 + 9) (3 * T + 1 + 309) (3 * T + 1 + 298) (3 * T + 1 + 310) (13 * L + 1938) (13 * L + 1103) (3 * T + 1 + 6) (3 * T + 1 + 206) (3 * T + 1 + 7) (3 * T + 1 + 8) (3 * T + 1 + 344) (3 * T + 1 + 436) (3 * T + 1 + 528) (3 * T + 1 + 620) (3 * T + 1 + 336) (3 * T + 1 + 337) (3 * T + 1 + 338) (3 * T + 1 + 339) (3 * T + 1 + 342) (3 * T + 1 + 343) (3 * T + 1 + 340) (3 * T + 1 + 341) Nn2 (L) K Nn_2 (7 * L + 631) a Yacc Wps Ps psK (Found.Pnp1973.P1f L s psK) (Found.Pnp1973.P2f L s (2 * (h + 1)) psK) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (dlyP P0 (b0 + 1)) ps psPd))
    (bNl : Found.Pnp1952.e1I (Found.Pnp1956.Ex2V o0 (13 * L + 1938) (13 * L + 1103) T (L) K ps psPd (dlyP P0 (b0 + 1))) (13 * L + 1938) T ps psPd (dlyP P0 (b0 + 1)) + (13 * L + 1103) * T + (7 * L + 631) * K + (a + ps.length + 62) <= Nn_2)
    (bNn : Found.Pnp1952.e1I (Found.Pnp1956.Ex2V o0 (13 * L + 1938) (13 * L + 1103) T (L) K ps psPd (dlyP P0 (b0 + 1))) (13 * L + 1938) T ps psPd (dlyP P0 (b0 + 1)) + (13 * L + 1103) * T + (7 * L + 631) * K + (a + ps.length + 62) <= Nn)
    (bNN2 : Found.Pnp1952.e1I (Found.Pnp1956.Ex2V o0 (13 * L + 1938) (13 * L + 1103) T (L) K ps psPd (dlyP P0 (b0 + 1))) (13 * L + 1938) T ps psPd (dlyP P0 (b0 + 1)) + (13 * L + 1103) * T + (7 * L + 631) * K + (a + ps.length + 62) <= Nn2)
    (bEr : Found.Pnp1952.e1I (Found.Pnp1956.Ex2V o0 (13 * L + 1938) (13 * L + 1103) T (L) K ps psPd (dlyP P0 (b0 + 1))) (13 * L + 1938) T ps psPd (dlyP P0 (b0 + 1)) + (13 * L + 1103) * T + (7 * L + 631) * K + (a + ps.length + 62) <= Er)
    (e_o0 : o0 = (Found.Pnp2175.mOH (0) K s (2 * (h + 1)) N psK Ps Wps ps pj) + Found.Pnp1961.hlen (Found.Pnp1968.csA (3 * T + 1 + 10) (3 * T + 1 + 712) (2 * (h + 1))) + 44 + 199 + 24 + (L + 40) * T + Found.Pnp1961.hlen (Found.Pnp1971.csH (3 * T + 1) s m (b0 + 1) (2 * (h + 1)) (1 * (2 * (h + 1)) + 8 * (2 * (h + 1)) * T + T * (2 * (2 * (h + 1)))) pj))
    (hAccZ2 : forall (z z2 : List Bool), Exists fun Nr : Nat => Exists fun Eacc : Nat => Exists fun ya : Nat -> List Bool => (q.length <= Eacc) /\ (Not (Eacc = Nn_2)) /\ (IRuns (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q Nr (0) (fun _ => []) Eacc ya) /\ (Not (Eacc = Nn)) /\ (Not (Eacc = Nn2)) /\ (Not (Eacc = Er))) :
    accPc a (Found.Pnp1261.v2 m (Found.Pnp1865.setS xs1 k []) (dlyP P0 (b0 + 1)) (b0 + 1) (pw 2 s) (Cfg.mk (P0.length + 1) eR) K N) = true :=
  have qe := Found.Pnp2178.ql_end o0 k (3 * T + 1 + 114) (3 * T + 1 + 10) (3 * T + 1 + 11) (3 * T + 1 + 4) (3 * T + 1 + 5) (3 * T + 1 + 3) (3 * T + 1 + 2) T Nn (3 * T + 1 + 0) (3 * T + 1 + 1) (3 * T + 1 + 9) (3 * T + 1 + 309) (3 * T + 1 + 298) (3 * T + 1 + 310) (13 * L + 1938) (13 * L + 1103) (3 * T + 1 + 6) (3 * T + 1 + 206) (3 * T + 1 + 7) (3 * T + 1 + 8) (3 * T + 1 + 344) (3 * T + 1 + 436) (3 * T + 1 + 528) (3 * T + 1 + 620) (3 * T + 1 + 336) (3 * T + 1 + 337) (3 * T + 1 + 338) (3 * T + 1 + 339) (3 * T + 1 + 342) (3 * T + 1 + 343) (3 * T + 1 + 340) (3 * T + 1 + 341) Nn2 (L) K Nn_2 (7 * L + 631) a Yacc Wps Ps psK (Found.Pnp1973.P1f L s psK)
    (Found.Pnp1973.P2f L s (2 * (h + 1)) psK) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (fun _ => Found.Pnp686.bin L 0) (dlyP P0 (b0 + 1)) ps psPd
    (wD L s h psK Ps Wps hwK hwPs hwW) (wD2 L s psK Ps Wps hwK hwPs hwW) (wD2b L s psK Ps Wps hwK hwPs hwW)
    hwW (wDS L s h psK Ps hwK hwPs)
  Found.Pnp2205.sound_accF11 P0 b0 xs1 L h K psK d pj Wps xsY q o0 k T Nn ps psPd Ps hok_c m s Nn2 Nn_2 hTc hkT hc hP a N Yacc zhok hsz hcw hokP hb_x hPW hk1 hPk hwK hwPs hwW hpj hbP hYb hsW c_hP c_hokP c_hN hNW hHalt hRun hTh hwps hwpd hYL k2 Er hk2 hk2' hq (Nat.le_trans (Nat.le_of_eq qe) bNl) (Nat.le_trans (Nat.le_of_eq qe) bNn) (Nat.le_trans (Nat.le_of_eq qe) bNN2) (Nat.le_trans (Nat.le_of_eq qe) bEr) e_o0 hAccZ2

end Found.Pnp2207

#print axioms Found.Pnp2207.ar_D
#print axioms Found.Pnp2207.ar_D2g
#print axioms Found.Pnp2207.ar_D2
#print axioms Found.Pnp2207.ar_DS
#print axioms Found.Pnp2207.wD
#print axioms Found.Pnp2207.wD2
#print axioms Found.Pnp2207.wD2b
#print axioms Found.Pnp2207.wDS
#print axioms Found.Pnp2207.sound_accF12
