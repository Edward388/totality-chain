/-
  T330 piece 2113. found/Pnp2113 -- the front branch reads the universal string (route (a)-2, concrete
  checker H10 step (v), part (E6)): sound_accF3 is sound_accF2 (Pnp2111) with the front branch
  specification stated on the input list it runs on (its string k is the universal string z, and the
  J length field is read there too), as a concrete branch can meet it. For the test of z2 take z to be
  the y string: string k of that list then agrees with the y copy bit for bit (strAt_getS,
  Pnp1865.strAt_setS, Pnp1898.strAt_setS_eq), so the test results move to y (chk_congr, fN_c, Pnp2112).

  strAt_getS, slot_y, sound_accF3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2112

namespace Found.Pnp2113

set_option autoImplicit false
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


open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV)
open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp741 (prH)
open Found.Pnp1254 (skT)
open Found.Pnp1256 (ProgOK)
open Found.Pnp1516 (ClosedP)
open Found.Pnp1261 (F2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1282 (Up Inc)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (prP tp)
open Found.Pnp1772 (dlyP)
open Found.Pnp1775 (eR)
open Found.Pnp1777 (jOff)

open Found.Pnp2108 (ZT chkT)
open Found.Pnp774 (irun)

theorem strAt_getS : forall (xs : List (List Bool)) (k p : Nat), Found.Pnp774.strAt xs k p = Found.Pnp774.bitAt (Found.Pnp2111.getS xs k) p
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, p => strAt_getS xs k p

theorem slot_y (xs1 xsY : List (List Bool)) (k k2 : Nat) (hk1 : k < xs1.length) (hk2 : Not (k = k2)) (z2 : List Bool) :
    forall p, Found.Pnp774.strAt (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k (Found.Pnp2111.getS xsY k)) k2 z2) k p =
      Found.Pnp774.strAt xsY k p := by
  intro p
  rw [Found.Pnp1865.strAt_setS _ k2 k z2 hk2 p, Found.Pnp1898.strAt_setS_eq xs1 k _ hk1 p, strAt_getS]

theorem sound_accF3
    (L : Nat)
    (xs0 : List (List Bool))
    (h K : Nat)
    (psK : Nat -> List Bool)
    (d : V2)
    (pj : List Bool)
    (Wps : Nat -> List Bool)
    (c : Cfg)
    (xsY : List (List Bool))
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
    (Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B0 : Nat)
    (Nn_2 : Nat)
    (DS : Nat)
    (hTc : T <= K)
    (hkT : K <= T)
    (hc : forall r, r < T -> c.regs r = [])
    (hP : ClosedP Pg)
    (a N : Nat)
    (Yacc : Nat)
    (hNl : q.length <= Nn_2)
    (zhok : Found.Pnp1256.ProgOK m xs0 Pg T)
    (hsz : m + b <= pw 2 s)
    (hcw : c.pc <= Pg.length)
    (hokP : Found.Pnp1256.ProgOK m xs0 Pg K)
    (hb_x : b <= pw 2 s)
    (hPW : Pg.length < pw 2 (2 * (h + 1)))
    (xs1 : List (List Bool))
    (hxs0 : xs0 = Found.Pnp1865.setS xs1 k [])
    (hk1 : k < xs1.length)
    (hPk : forall n k' i e z o, Found.Pnp774.inthI Pg n = some (Found.Pnp774.IIns.rdx k' i e z o) -> Not (k' = k))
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
    (_e_B : B0 = 3 * T + 1 + 336)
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
    (hH : CodeAt q oH (Found.Pnp1971.HeadL oH k Nn (2 * (h + 1)) (L + 40) T (3 * T + 1) s m b (1 * (2 * (h + 1)) + 8 * (2 * (h + 1)) * T + T * (2 * (2 * (h + 1)))) Ps pj))
    (e_o0 : o0 = oH + Found.Pnp1961.hlen (Found.Pnp1968.csA (3 * T + 1 + 10) (3 * T + 1 + 712) (2 * (h + 1))) + 44 + 199 + 24 + (L + 40) * T + Found.Pnp1961.hlen (Found.Pnp1971.csH (3 * T + 1) s m b (2 * (h + 1)) (1 * (2 * (h + 1)) + 8 * (2 * (h + 1)) * T + T * (2 * (2 * (h + 1)))) pj))
    (ho : o0 < q.length)
    (hpj : binV pj = 0 + 1 * (2 * (h + 1)))
    (hbP : forall r, Found.Pnp676.val (psK r) + s + (2 * (h + 1)) < Found.Pnp676.p2 L)
    (hNN2 : q.length <= Nn2)
    (hYb : forall p, p < (binV pj + (binV (fN xsY k 0 (2 * (h + 1)) 0)) * (2 * (h + 1))) -> Exists fun bb => Found.Pnp774.strAt xsY k p = some bb)
    (hsW : s + 2 <= (2 * (h + 1)))
    (P0 : List IIns)
    (b0 : Nat)
    (hPg : Pg = dlyP P0 (b0 + 1))
    (hbb : b = b0 + 1)
    (hcc : c = Cfg.mk (P0.length + 1) eR)
    (c_hP : ClosedP P0)
    (c_hokP : ProgOK m xs0 P0 K)
    (c_hN : 1 <= N)
    (hNW : N + 1 < pw 2 (2 * h + 1))
    (hHalt : Found.Pnp774.inthI Pg (Found.Pnp1244.St m xs0 Pg b c (N + 1)).pc = none)
    (hRun : b * (N + 1) < pw 2 (2 * (h + 1)))
    (hTh : Found.Pnp1277.th (K + K + 1) 4 <= N + 1)
    (hwps : ps.length = L)
    (hwpd : psPd.length = L)
    (hYL : pw 2 (L + (2 * (h + 1))) + s + (2 * (h + 1)) + (2 * (h + 1)) <= (binV pj + (binV (fN xsY k 0 (2 * (h + 1)) 0)) * (2 * (h + 1))))
    (k2 oF Er : Nat)
    (hk2 : Not (k = k2))
    (hHq : Not (inthI q oH = none))
    (hEr : inthI q Er = none)
    (hFr : forall z z2 : List Bool, ((chkT (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k 0 (2 * (h + 1)) 0)) (Found.Pnp2109.dZ (N + 3) z2)) = true -> Exists fun n => irun (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q n (Cfg.mk oF (fun _ => [])) = Cfg.mk oH (fun _ => [])) /\ ((chkT (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k 0 (2 * (h + 1)) 0)) (Found.Pnp2109.dZ (N + 3) z2)) = false -> Exists fun n => Exists fun y : Nat -> List Bool => irun (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q n (Cfg.mk oF (fun _ => [])) = Cfg.mk Er y))
    (hAccZ2 : forall (z z2 : List Bool), Exists fun Nr : Nat => Exists fun Eacc : Nat => Exists fun ya : Nat -> List Bool => (q.length <= Eacc) /\ (Not (Eacc = Nn_2)) /\ (IRuns (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q Nr oF (fun _ => []) Eacc ya) /\ (Not (Eacc = Nn)) /\ (Not (Eacc = Nn2)) /\ (Not (Eacc = Er))) :
    accPc a (Found.Pnp1261.v2 m xs0 (dlyP P0 (b0 + 1)) (b0 + 1) (pw 2 s) (Cfg.mk (P0.length + 1) eR) K N) = true := by
  have hZ : forall z2 : List Bool, (chkT xsY k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN xsY k 0 (2 * (h + 1)) 0)) (Found.Pnp2109.dZ (N + 3) z2)) = true := by
    intro z2
    have hS := slot_y xs1 xsY k k2 hk1 hk2 z2
    obtain ⟨Nr, Eacc, ya, hl, _, hR, _, _, hne⟩ := hAccZ2 (Found.Pnp2111.getS xsY k) z2
    have t := (Found.Pnp2110.front_acc (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k (Found.Pnp2111.getS xsY k)) k2 z2) q oF oH Er (fun _ => []) _ hHq hEr
      (hFr (Found.Pnp2111.getS xsY k) z2).1 (hFr (Found.Pnp2111.getS xsY k) z2).2 Nr Eacc ya hR (Found.Pnp778.inthI_none q Eacc hl) hne).1
    rw [Found.Pnp2112.fN_c _ _ k hS, Found.Pnp2112.chk_congr _ _ k hS] at t
    exact t
  have hAccZ : forall (z : List Bool) (xs : List (List Bool)), xs = Found.Pnp1865.setS xs1 k z -> Exists fun Nr : Nat => Exists fun Eacc : Nat => Exists fun ya : Nat -> List Bool => (q.length <= Eacc) /\ (Not (Eacc = Nn_2)) /\ (IRuns xs q Nr oH (fun _ => []) Eacc ya) /\ (Not (Eacc = Nn)) /\ (Not (Eacc = Nn2)) := by
    intro z xs hx
    have e : Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 (Found.Pnp2111.getS (Found.Pnp1865.setS xs1 k z) k2) = xs := by
      rw [Found.Pnp2111.setS_get, hx]
    obtain ⟨Nr, Eacc, ya, hl, h1, hR, h2, h3, hne⟩ := hAccZ2 z (Found.Pnp2111.getS (Found.Pnp1865.setS xs1 k z) k2)
    have fa := Found.Pnp2110.front_acc _ q oF oH Er (fun _ => []) _ hHq hEr
      (hFr z (Found.Pnp2111.getS (Found.Pnp1865.setS xs1 k z) k2)).1 (hFr z (Found.Pnp2111.getS (Found.Pnp1865.setS xs1 k z) k2)).2 Nr Eacc ya hR
      (Found.Pnp778.inthI_none q Eacc hl) hne
    obtain ⟨Nr', hR'⟩ := fa.2
    rw [e] at hR'
    exact ⟨Nr', Eacc, ya, hl, h1, hR', h2, h3⟩
  exact Found.Pnp2109.sound_accU L xs0 h K psK d pj Wps c xsY q o0 WS SS Kc F_c Pv R2 Jv Jn k R M u T Nn S t D2 b vr Kt ps L0 psPd Ps Pg Bc hok_c m s Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B0 Nn_2 DS hTc hkT hc hP a N Yacc hNl zhok hsz hcw hokP hb_x hPW xs1 hxs0 hk1 hPk D P lqQ e_S e_t e_u e_M e_Kc e_F_c e_Pv e_Jv e_Jn e_vr e_WS e_SS e_R e_R2 e_L0 e_Kt e_Bc _e_B e_WS2 e_RS e_WC e_QB e_PJs e_nJs e_Qs e_Cnt e_Rc e_R4 e_R5 e_R6 hNn hwK hwPs hwW eD eD2 eP eDS oH hH e_o0 ho hpj hbP hNN2 hYb hsW P0 b0 hPg hbb hcc c_hP c_hokP c_hN hAccZ hNW hHalt hRun hTh hwps hwpd hYL hZ

end Found.Pnp2113

#print axioms Found.Pnp2113.strAt_getS
#print axioms Found.Pnp2113.slot_y
#print axioms Found.Pnp2113.sound_accF3
