/-
  T330 piece 2211. found/Pnp2211 -- the checker soundness with the three width bounds hsW, hNW, hRun
  given by one choice of h (chain 1, (na5)).

  sound_accF12 (Pnp2207) asks s + 2 <= 2(h + 1), N + 1 < 2^(2h + 1) and (b0 + 1)(N + 1) < 2^(2(h + 1)).
  All three follow from (b0 + 1)(N + 1) + s <= h, since x < 2^x (Pnp1231.pw_lt) and 2^a is monotone
  (Pnp1276.pw_mono'): hsW_of, hNW_of, hRun_of. sound_accF13 asks that one inequality instead.
    * e_two, e_2h, e_mul, hsW_of, hNW_of, hRun_of, sound_accF13.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2207
import found.Pnp1231
import found.Pnp1276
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

namespace Found.Pnp2211

set_option autoImplicit false

theorem e_two (h : Nat) : 2 * (h + 1) = (h + 2) + h := by lib_nat

theorem e_2h (h : Nat) : 2 * h + 1 = h + (h + 1) := by lib_nat

theorem e_mul (b0 N : Nat) : (b0 + 1) * (N + 1) = (N + 1) + b0 * (N + 1) := by lib_nat

theorem hsW_of (s h b0 N : Nat) (hh : (b0 + 1) * (N + 1) + s <= h) : s + 2 <= 2 * (h + 1) := by
  have hs : s <= h := Nat.le_trans (Nat.le_add_left s _) hh
  rw [e_two]
  exact Nat.le_trans (Nat.add_le_add_right hs 2) (Nat.le_add_right _ _)

theorem hRun_of (s h b0 N : Nat) (hh : (b0 + 1) * (N + 1) + s <= h) :
    (b0 + 1) * (N + 1) < pw 2 (2 * (h + 1)) := by
  have h1 : (b0 + 1) * (N + 1) <= h := Nat.le_trans (Nat.le_add_right _ s) hh
  have h2 : h <= 2 * (h + 1) := by
    rw [e_two]
    exact Nat.le_trans (Nat.le_add_right h 2) (Nat.le_add_right _ _)
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Found.Pnp1231.pw_lt h) (Found.Pnp1276.pw_mono' h _ h2))

theorem hNW_of (s h b0 N : Nat) (hh : (b0 + 1) * (N + 1) + s <= h) : N + 1 < pw 2 (2 * h + 1) := by
  have h0 : N + 1 <= (b0 + 1) * (N + 1) := by
    rw [e_mul]
    exact Nat.le_add_right _ _
  have h1 : N + 1 <= h := Nat.le_trans h0 (Nat.le_trans (Nat.le_add_right _ s) hh)
  have h2 : h <= 2 * h + 1 := by
    rw [e_2h]
    exact Nat.le_add_right h _
  exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le (Found.Pnp1231.pw_lt h) (Found.Pnp1276.pw_mono' h _ h2))

/-- sound_accF12 with the three width bounds replaced by one choice of h. -/
theorem sound_accF13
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
    (c_hP : ClosedP P0)
    (c_hokP : ProgOK m (Found.Pnp1865.setS xs1 k []) P0 K)
    (c_hN : 1 <= N)
    (hHalt : Found.Pnp774.inthI (dlyP P0 (b0 + 1)) (Found.Pnp1244.St m (Found.Pnp1865.setS xs1 k []) (dlyP P0 (b0 + 1)) (b0 + 1) (Cfg.mk (P0.length + 1) eR) (N + 1)).pc = none)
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
    (hAccZ2 : forall (z z2 : List Bool), Exists fun Nr : Nat => Exists fun Eacc : Nat => Exists fun ya : Nat -> List Bool => (q.length <= Eacc) /\ (Not (Eacc = Nn_2)) /\ (IRuns (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q Nr (0) (fun _ => []) Eacc ya) /\ (Not (Eacc = Nn)) /\ (Not (Eacc = Nn2)) /\ (Not (Eacc = Er)))
    (hh : (b0 + 1) * (N + 1) + s <= h) :
    accPc a (Found.Pnp1261.v2 m (Found.Pnp1865.setS xs1 k []) (dlyP P0 (b0 + 1)) (b0 + 1) (pw 2 s) (Cfg.mk (P0.length + 1) eR) K N) = true :=
  Found.Pnp2207.sound_accF12 P0 b0 xs1 L h K psK d pj Wps xsY q o0 k T Nn ps psPd Ps hok_c m s Nn2 Nn_2 hTc hkT hc hP a N Yacc zhok hsz hcw hokP hb_x hPW hk1 hPk hwK hwPs hwW hpj hbP hYb (hsW_of s h b0 N hh) c_hP c_hokP c_hN (hNW_of s h b0 N hh) hHalt (hRun_of s h b0 N hh) hTh hwps hwpd hYL k2 Er hk2 hk2' hq bNl bNn bNN2 bEr e_o0 hAccZ2

end Found.Pnp2211

#print axioms Found.Pnp2211.e_two
#print axioms Found.Pnp2211.e_2h
#print axioms Found.Pnp2211.e_mul
#print axioms Found.Pnp2211.hsW_of
#print axioms Found.Pnp2211.hRun_of
#print axioms Found.Pnp2211.hNW_of
#print axioms Found.Pnp2211.sound_accF13
