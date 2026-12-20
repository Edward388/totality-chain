/-
  T330 piece 2118. found/Pnp2118 -- the register and the slot bit in unary (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): in a last-toucher test name the register r and the slot bit e
  select among 2 K fixed pointers, so dZ3 writes them in unary (decU: ones then a stop bit, the end of
  the string also ends it) and keeps j and w' in binary, high bit first. A front branch can then select
  the branch for r and e bit by bit, and r >= K or e >= 2 pass at once. Every test name is still read
  from some string (decU_code, dZ3_lck, dZ3_cone), so all_chk3 holds as before, and sound_accF5 is
  sound_accF4 (Pnp2115) with the front branch reading names by dZ3.

  decU, ucode, decU_code, dZ3, dZ3_lck, dZ3_cone, all_chk3, sound_accF5.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2115

namespace Found.Pnp2118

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

open Found.Pnp2109 (encB decB dec_enc lt_pw_self getN app_assoc')
open Found.Pnp2114 (revOnto)

open Found.Pnp2115 (vR decNs2 decNs2_sur num_code2 app_nil')

/-- A number in unary: ones, then a stop bit (or the end of the string). -/
def decU : List Bool -> Prod Nat (List Bool)
  | [] => (0, [])
  | false :: z => (0, z)
  | true :: z => ((decU z).1 + 1, (decU z).2)

def ucode : Nat -> List Bool
  | 0 => [false]
  | n + 1 => true :: ucode n

theorem decU_code (r : List Bool) : forall n : Nat, decU (ucode n ++ r) = (n, r)
  | 0 => rfl
  | n + 1 => by
    show ((decU (ucode n ++ r)).1 + 1, (decU (ucode n ++ r)).2) = (n + 1, r)
    rw [decU_code r n]

/-- The test named by a bit string: r and e in unary, numbers high bit first. -/
def dZ3 (M : Nat) : List Bool -> ZT
  | [] => ZT.hdr
  | false :: _ => ZT.hdr
  | true :: [] => ZT.hdr
  | true :: false :: z => ZT.lck (getN (decNs2 2 (decU (decU z).2).2).1 0) (decU z).1 (decU (decU z).2).1
      (getN (decNs2 2 (decU (decU z).2).2).1 1)
  | true :: true :: z => ZT.cone (vR (decB z).1) (decNs2 M (decB z).2).1

theorem dZ3_lck (M j r e w' : Nat) : Exists fun z => dZ3 M z = ZT.lck j r e w' := by
  obtain ⟨c, hc⟩ := decNs2_sur [] [j, w']
  refine ⟨true :: false :: (ucode r ++ (ucode e ++ (c ++ []))), ?_⟩
  show ZT.lck (getN (decNs2 2 (decU (decU (ucode r ++ (ucode e ++ (c ++ [])))).2).2).1 0)
      (decU (ucode r ++ (ucode e ++ (c ++ [])))).1 (decU (decU (ucode r ++ (ucode e ++ (c ++ [])))).2).1
      (getN (decNs2 2 (decU (decU (ucode r ++ (ucode e ++ (c ++ [])))).2).2).1 1) = ZT.lck j r e w'
  rw [decU_code _ r]
  show ZT.lck (getN (decNs2 2 (decU (ucode e ++ (c ++ []))).2).1 0) r (decU (ucode e ++ (c ++ []))).1
      (getN (decNs2 2 (decU (ucode e ++ (c ++ []))).2).1 1) = ZT.lck j r e w'
  rw [decU_code _ e]
  have hc' : decNs2 2 (c ++ []) = ([j, w'], []) := hc
  show ZT.lck (getN (decNs2 2 (c ++ [])).1 0) r e (getN (decNs2 2 (c ++ [])).1 1) = ZT.lck j r e w'
  rw [hc']
  rfl

theorem dZ3_cone (j : Nat) (l : List Nat) : Exists fun z => dZ3 l.length z = ZT.cone j l := by
  obtain ⟨c, hc⟩ := decNs2_sur [] l
  refine ⟨true :: true :: (encB (revOnto (Found.Pnp1385.bitsW j j) []) ++ (c ++ [])), ?_⟩
  show ZT.cone (vR (decB (encB (revOnto (Found.Pnp1385.bitsW j j) []) ++ (c ++ []))).1)
    (decNs2 l.length (decB (encB (revOnto (Found.Pnp1385.bitsW j j) []) ++ (c ++ []))).2).1 = ZT.cone j l
  rw [(num_code2 j (c ++ [])).1, (num_code2 j (c ++ [])).2, hc]

theorem all_chk3 (xs : List (List Bool)) (k : Nat) (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (s W K N nJ : Nat)
    (h : forall z : List Bool, chkT xs k psK Ps Wps ps pj s W K N nJ (dZ3 (N + 3) z) = true) : forall t, chkT xs k psK Ps Wps ps pj s W K N nJ t = true
  | ZT.hdr => h []
  | ZT.lck j r e w' => by
    obtain ⟨z, hz⟩ := dZ3_lck (N + 3) j r e w'
    rw [<- hz]
    exact h z
  | ZT.cone j l => by
    cases c : Nat.beq l.length (N + 3) with
    | true =>
      have e : l.length = N + 3 := Nat.eq_of_beq_eq_true c
      obtain ⟨z, hz⟩ := dZ3_cone j l
      rw [e] at hz
      rw [<- hz]
      exact h z
    | false =>
      show (!(Found.Pnp2098.ltB j (N + 1) && Nat.beq l.length (N + 3)) || _) = true
      rw [c]
      cases Found.Pnp2098.ltB j (N + 1) with
      | false => rfl
      | true => rfl

theorem sound_accF5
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
    (hFr : forall z z2 : List Bool, ((chkT (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k 0 (2 * (h + 1)) 0)) (dZ3 (N + 3) z2)) = true -> Exists fun n => irun (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q n (Cfg.mk oF (fun _ => [])) = Cfg.mk oH (fun _ => [])) /\ ((chkT (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) k 0 (2 * (h + 1)) 0)) (dZ3 (N + 3) z2)) = false -> Exists fun n => Exists fun y : Nat -> List Bool => irun (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q n (Cfg.mk oF (fun _ => [])) = Cfg.mk Er y))
    (hAccZ2 : forall (z z2 : List Bool), Exists fun Nr : Nat => Exists fun Eacc : Nat => Exists fun ya : Nat -> List Bool => (q.length <= Eacc) /\ (Not (Eacc = Nn_2)) /\ (IRuns (Found.Pnp1865.setS (Found.Pnp1865.setS xs1 k z) k2 z2) q Nr oF (fun _ => []) Eacc ya) /\ (Not (Eacc = Nn)) /\ (Not (Eacc = Nn2)) /\ (Not (Eacc = Er))) :
    accPc a (Found.Pnp1261.v2 m xs0 (dlyP P0 (b0 + 1)) (b0 + 1) (pw 2 s) (Cfg.mk (P0.length + 1) eR) K N) = true := by
  have hZ3 : forall z2 : List Bool, (chkT xsY k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN xsY k 0 (2 * (h + 1)) 0)) (dZ3 (N + 3) z2)) = true := by
    intro z2
    have hS := Found.Pnp2113.slot_y xs1 xsY k k2 hk1 hk2 z2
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
  have hT := all_chk3 xsY k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN xsY k 0 (2 * (h + 1)) 0)) hZ3
  have hZ : forall z2 : List Bool, (chkT xsY k psK Ps Wps ps pj s (2 * (h + 1)) K N (binV (fN xsY k 0 (2 * (h + 1)) 0)) (Found.Pnp2109.dZ (N + 3) z2)) = true := fun z2 => hT _
  exact Found.Pnp2109.sound_accU L xs0 h K psK d pj Wps c xsY q o0 WS SS Kc F_c Pv R2 Jv Jn k R M u T Nn S t D2 b vr Kt ps L0 psPd Ps Pg Bc hok_c m s Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B0 Nn_2 DS hTc hkT hc hP a N Yacc hNl zhok hsz hcw hokP hb_x hPW xs1 hxs0 hk1 hPk D P lqQ e_S e_t e_u e_M e_Kc e_F_c e_Pv e_Jv e_Jn e_vr e_WS e_SS e_R e_R2 e_L0 e_Kt e_Bc _e_B e_WS2 e_RS e_WC e_QB e_PJs e_nJs e_Qs e_Cnt e_Rc e_R4 e_R5 e_R6 hNn hwK hwPs hwW eD eD2 eP eDS oH hH e_o0 ho hpj hbP hNN2 hYb hsW P0 b0 hPg hbb hcc c_hP c_hokP c_hN hAccZ hNW hHalt hRun hTh hwps hwpd hYL hZ

end Found.Pnp2118

#print axioms Found.Pnp2118.decU_code
#print axioms Found.Pnp2118.dZ3_lck
#print axioms Found.Pnp2118.dZ3_cone
#print axioms Found.Pnp2118.all_chk3
#print axioms Found.Pnp2118.sound_accF5
