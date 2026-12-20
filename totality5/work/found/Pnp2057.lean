/-
  T330 piece 2057. found/Pnp2057 -- chk_stepNB: chk_stepN (Pnp1959) with the
  universal claim check hall asked only at nodes j <= B, the block and item nodes at most B + 1 and
  the predecessor bound at every node as hypotheses (route (a)-2, concrete checker H10 step (iv),
  rebuild on the bounded claim check that the y copy gives, hallB_of_Y, Pnp2002).

  inth_of_lt, code_lt, rec_in, codes, n1, n2, chk_stepNB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1959
import found.Pnp2082
import found.Pnp2056

namespace Found.Pnp2057

set_option autoImplicit false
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
open Found.Pnp1415 (tbT cPos)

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

theorem inth_of_lt : forall (L : List IIns) (p : Nat), p < L.length -> Exists fun ins => inthI L p = some ins
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: L, p + 1, h => inth_of_lt L p (Nat.lt_of_succ_lt_succ h)

/-- A position inside a list held by the program is a position of the program. -/
theorem code_lt (q : List IIns) (o : Nat) (L : List IIns) (h : CodeAt q o L) (p : Nat) (hp : p < L.length) :
    o + p < q.length :=
  match inth_of_lt L p hp with
  | ⟨ins, hi⟩ => Found.Pnp1921.lt_of_inth q (o + p) ins (h p ins hi)

/-- An offset inside record i of T records of length D. -/
theorem rec_in (base D T i rel extra tail : Nat) (hD : rel + (extra + 1) = D) (hi : i < T) :
    base + D * i + rel < base + D * T + tail := by
  have b0 : rel < D := by
    rw [← hD]; exact Nat.succ_le_succ (Nat.le_add_right rel extra)
  have a1 : base + D * i + rel < base + D * i + D := Nat.add_lt_add_left b0 (base + D * i)
  have a2 : base + D * i + D <= base + D * T := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left D hi) base
  exact Nat.lt_of_lt_of_le a1 (Nat.le_trans a2 (Nat.le_add_right (base + D * T) tail))

/-- The two item checks of QL as lists held by the program. -/
theorem codes (q : List IIns) (o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc : Nat)
    (Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 : Nat -> List Bool) (Pg : List IIns) (ps psPd : List Bool)
    (lqD : forall i, 2 * (P1 i).length + 2 * (Ps i).length + (psK i).length + (P1 i).length + (P2 i).length +
      3 * (Wps (2 * i + 0)).length + 3 * (Wps (2 * i + 1)).length + 1938 = D)
    (lqD2 : forall r, Found.Pnp1953.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (lqP : forall d, (Wps d).length = P)
    (lqQ : CodeAt q o0 (Found.Pnp1956.QL o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd)) :
    CodeAt q (o0 + 107) (Found.Pnp1954.ItemP3oL (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2) /\
    CodeAt q (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) (Found.Pnp1952.ItemSoL (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) k R M u T Nn_2 S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2) := by
  unfold Found.Pnp1956.QL at lqQ
  have s0 := Found.Pnp1929.code_app q o0 _ _ lqQ
  have r1 := Found.Pnp1929.code_eq q _ (o0 + 104) _ (by rewrite [Found.Pnp1930.PreAtL_len]; rfl) s0.2
  have s1 := Found.Pnp1929.code_cons q (o0 + 104) _ _ r1
  have r2 := Found.Pnp1929.code_eq q _ (o0 + 105) _ (by nat_lin) s1.2
  have s2 := Found.Pnp1929.code_app q (o0 + 105) _ _ r2
  have r3 := Found.Pnp1929.code_eq q _ (o0 + 107) _ (by rewrite [Found.Pnp1931.LoopAtL_len]; nat_lin) s2.2
  have s3 := Found.Pnp1929.code_app q (o0 + 107) _ _ r3
  have r4 := Found.Pnp1929.code_eq q _ (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T) _
    (Found.Pnp1956.endP3 (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 lqD lqD2) s3.2
  have s4 := Found.Pnp1929.code_app q (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T) _ _ r4
  have r5 := Found.Pnp1929.code_eq q _ (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) _ (by rewrite [Found.Pnp1931.OrdAtL_len]; rfl) s4.2
  have s5 := Found.Pnp1929.code_app q (Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T + 50) _ _ r5
  have r6 := Found.Pnp1929.code_eq q _ (Found.Pnp1956.ExV o0 D D2 T ps psPd Pg) _ (by rewrite [Found.Pnp1931.JStepAtL_len]; rfl) s5.2
  have s6 := Found.Pnp1929.code_app q (Found.Pnp1956.ExV o0 D D2 T ps psPd Pg) _ _ r6
  have r7 := Found.Pnp1929.code_eq q _ ((Found.Pnp1956.ExV o0 D D2 T ps psPd Pg) + 152) _ (by rewrite [Found.Pnp1933.CovPreAtL_len]; rfl) s6.2
  have s7 := Found.Pnp1929.code_app q ((Found.Pnp1956.ExV o0 D D2 T ps psPd Pg) + 152) _ _ r7
  have r8 := Found.Pnp1929.code_eq q _ (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) _
    (by rewrite [Found.Pnp1941.CovLoopAtL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lqP]; rfl) s7.2
  have s8 := Found.Pnp1929.code_app q (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) _ _ r8
  exact ⟨s3.1, s8.1⟩

theorem n1 (q : List IIns) (o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc : Nat)
    (Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 : Nat -> List Bool) (Pg : List IIns) (ps psPd : List Bool)
    (lqD : forall i, 2 * (P1 i).length + 2 * (Ps i).length + (psK i).length + (P1 i).length + (P2 i).length +
      3 * (Wps (2 * i + 0)).length + 3 * (Wps (2 * i + 1)).length + 1938 = D)
    (lqD2 : forall r, Found.Pnp1953.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (lqP : forall d, (Wps d).length = P)
    (lqQ : CodeAt q o0 (Found.Pnp1956.QL o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd))
    (hq : q.length <= Nn) :
    forall i, i < T -> Nat.beq ((Found.Pnp1954.obI (o0 + 107) ps psPd Pg + D * i + 2 * (P1 i).length + (psK i).length + (P1 i).length +
      (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431) + 47) Nn = false := by
  intro i hi
  have cs := codes q o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd lqD lqD2 lqP lqQ
  have hl := Found.Pnp1956.endP3 (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 lqD lqD2
  have hrel : (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47) + ((2 * (Ps i).length + (Wps (2 * i + 0)).length + (Wps (2 * i + 1)).length + 459) + 1) = D := by rw [← lqD i]; nat_lin
  have hin := rec_in (Found.Pnp1954.obI (o0 + 107) ps psPd Pg) D T i (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47) (2 * (Ps i).length + (Wps (2 * i + 0)).length + (Wps (2 * i + 1)).length + 459)
    (11 * Pg.length + ps.length + 105 + D2 * T) hrel hi
  have e1 : (o0 + 107) + (96 + (ps.length + psPd.length + 182) + (12 + (1 * Pg.length + 1)) + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47))
      = Found.Pnp1954.obI (o0 + 107) ps psPd Pg + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47) := by
    unfold Found.Pnp1954.obI Found.Pnp1954.loI; nat_lin
  have e2 : Found.Pnp1954.e1I (o0 + 107) D T ps psPd Pg + D2 * T
      = Found.Pnp1954.obI (o0 + 107) ps psPd Pg + D * T + (11 * Pg.length + ps.length + 105 + D2 * T) := by
    unfold Found.Pnp1954.e1I; nat_lin
  have hp : 96 + (ps.length + psPd.length + 182) + (12 + (1 * Pg.length + 1)) + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47)
      < (Found.Pnp1954.ItemP3oL (o0 + 107) k R M u T Nn S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2).length := by
    apply Nat.lt_of_add_lt_add_left (n := (o0 + 107))
    rw [hl, e1, e2]
    exact hin
  have hx := code_lt q (o0 + 107) _ cs.1 _ hp
  have e3 : (o0 + 107) + (96 + (ps.length + psPd.length + 182) + (12 + (1 * Pg.length + 1)) + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47))
      = (Found.Pnp1954.obI (o0 + 107) ps psPd Pg + D * i + 2 * (P1 i).length + (psK i).length + (P1 i).length +
      (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431) + 47 := by
    unfold Found.Pnp1954.obI Found.Pnp1954.loI; nat_lin
  rw [e3] at hx
  exact Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hx hq)

theorem n2 (q : List IIns) (o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc : Nat)
    (Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 : Nat -> List Bool) (Pg : List IIns) (ps psPd : List Bool)
    (lqD : forall i, 2 * (P1 i).length + 2 * (Ps i).length + (psK i).length + (P1 i).length + (P2 i).length +
      3 * (Wps (2 * i + 0)).length + 3 * (Wps (2 * i + 1)).length + 1938 = D)
    (lqD2 : forall r, Found.Pnp1953.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (lqD2b : forall r, Found.Pnp1945.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (lqP : forall d, (Wps d).length = P)
    (lqQ : CodeAt q o0 (Found.Pnp1956.QL o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd))
    (hq : q.length <= Nn_2) :
    forall i, i < T -> Nat.beq ((Found.Pnp1952.obI (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) ps psPd Pg + D * i + 2 * (P1 i).length + (psK i).length + (P1 i).length +
      (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431) + 47) Nn_2 = false := by
  intro i hi
  have cs := codes q o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd lqD lqD2 lqP lqQ
  have hl := Found.Pnp1956.endSo (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) k R M u T Nn_2 S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2 lqD lqD2b
  have hrel : (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47) + ((2 * (Ps i).length + (Wps (2 * i + 0)).length + (Wps (2 * i + 1)).length + 459) + 1) = D := by rw [← lqD i]; nat_lin
  have hin := rec_in (Found.Pnp1952.obI (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) ps psPd Pg) D T i (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47) (2 * (Ps i).length + (Wps (2 * i + 0)).length + (Wps (2 * i + 1)).length + 459)
    (11 * Pg.length + ps.length + 105 + D2 * T) hrel hi
  have e1 : (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) + (96 + (ps.length + psPd.length + 182) + (12 + (1 * Pg.length + 1)) + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47))
      = Found.Pnp1952.obI (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) ps psPd Pg + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47) := by
    unfold Found.Pnp1952.obI Found.Pnp1952.loI; nat_lin
  have e2 : Found.Pnp1952.e1I (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) D T ps psPd Pg + D2 * T
      = Found.Pnp1952.obI (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) ps psPd Pg + D * T + (11 * Pg.length + ps.length + 105 + D2 * T) := by
    unfold Found.Pnp1952.e1I; nat_lin
  have hp : 96 + (ps.length + psPd.length + 182) + (12 + (1 * Pg.length + 1)) + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47)
      < (Found.Pnp1952.ItemSoL (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) k R M u T Nn_2 S t vr Kt L0 Bc D D2 (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 (fun r => Wps (2 * r + 0)) Ps Pg ps psPd psK X1 X2 Y0 P1 Y2 (fun r => Wps (2 * r + 0)) Z0 Z2).length := by
    apply Nat.lt_of_add_lt_add_left (n := (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg))
    rw [hl, e1, e2]
    exact hin
  have hx := code_lt q (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) _ cs.2 _ hp
  have e3 : (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) + (96 + (ps.length + psPd.length + 182) + (12 + (1 * Pg.length + 1)) + D * i + (2 * (P1 i).length + (psK i).length + (P1 i).length + (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431 + 47))
      = (Found.Pnp1952.obI (Found.Pnp1956.Ex2V o0 D D2 T P K ps psPd Pg) ps psPd Pg + D * i + 2 * (P1 i).length + (psK i).length + (P1 i).length +
      (P2 i).length + 2 * (Wps (2 * i + 0)).length + 2 * (Wps (2 * i + 1)).length + 1431) + 47 := by
    unfold Found.Pnp1952.obI Found.Pnp1952.loI; nat_lin
  rw [e3] at hx
  exact Found.Pnp1958.beq_of_lt _ _ (Nat.lt_of_lt_of_le hx hq)

/-- chk_stepR (Pnp1958) with the record side conditions from the program length. -/
theorem chk_stepNB (B : Nat) (xs0 : List (List Bool))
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
    (Ps P1 P2 : Nat -> List Bool)
    (Pg : List IIns)
    (Bc : Nat)
    (hok_c : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hBo : forall i, Bc <= i -> i < Bc + 26 -> Nat.beq i Kc = false /\ Nat.beq i F_c = false /\ Nat.beq i Pv = false /\ (i < R2 \/ R2 + 92 <= i) /\ Nat.beq i Jv = false /\ Nat.beq i Jn = false)
    (m s Q0 nJ : Nat)
    (hs : forall i, i + 1 < nJ -> binV (jE xs k (binV pj) (2 * (h + 1)) i) < binV (jE xs k (binV pj) (2 * (h + 1)) (i + 1)))
    (x : Nat -> List Bool)
    (hz : forall c, c < 92 -> Nat.beq c 16 = false -> x (R + c) = [])
    (x16 : binV (x (R + 16)) = Q0)
    (hji : JI xs k R2 (2 * (h + 1)) Jv Jn x (binV pj) nJ 0)
    (xW : x WS = onesL (2 * (h + 1)))
    (xS : x SS = onesL s)
    (xK : x Kc = [])
    (xM : x M = onesL m)
    (hE_c : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = [])
    (hxS : x S = onesL b)
    (hxt : x t = [])
    (hxu : x u = [])
    (xF : x F_c = [])
    (hxv : x vr = [])
    (x0_c : forall c, 1 <= c -> c <= 11 -> x (Kt + c) = [])
    (xL : forall c, 1 <= c -> c <= 10 -> x (L0 + c) = [])
    (hBx : forall i, Bc <= i -> i < Bc + 26 -> x i = [])
    (Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B0 : Nat)
    (rI : Nat)
    (qb : List Bool)
    (zc : forall c, c < 92 -> x (Rc + c) = [])
    (z4 : forall c, c < 92 -> x (R4 + c) = [])
    (z5 : forall c, c < 92 -> x (R5 + c) = [])
    (z6 : forall c, c < 92 -> x (R6 + c) = [])
    (xW2 : x WS2 = onesL (2 * (h + 1)))
    (xR : x RS = onesL rI)
    (xV : x WC = onesL (2 * (h + 1)))
    (xB : x QB = qb)
    (hqb : binV qb = Q0)
    (xPJ : x PJs = pj)
    (xnJ : x nJs = onesL nJ)
    (xQ : x Qs = [])
    (xC : x Cnt = [])
    (Nn_2 : Nat)
    (hok_2 : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hreg_2 : forall r, r < T -> (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k Q0 (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).regs r = decN xs k (itemP (Q0 + 1 * (2 * (h + 1)) + binV (fN xs k Q0 (2 * (h + 1)) 0) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * r) (2 * (h + 1)) ((fun r => Wps (2 * r + 0)) r) ((fun r => Wps (2 * r + 1)) r) (Ps r) (fN xs k (Q0 + 1 * (2 * (h + 1)) + binV (fN xs k Q0 (2 * (h + 1)) 0) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))
    (hpc_2 : (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k Q0 (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps).pc = binV (fN xs k ((Q0 + 1 * (2 * (h + 1)) + binV (fN xs k Q0 (2 * (h + 1)) 0) * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0))
    (DS : Nat)
    (qpR : forall c, c < 92 -> ((R + c < Rc /\ Nat.beq (R + c) Cnt = false /\ Nat.beq (R + c) Qs = false) \/ R6 + 92 <= R + c))
    (qpE : forall i, i < T -> ((i < Rc /\ Nat.beq (i) Cnt = false /\ Nat.beq (i) Qs = false) \/ R6 + 92 <= i) /\ ((Ab T i < Rc /\ Nat.beq (Ab T i) Cnt = false /\ Nat.beq (Ab T i) Qs = false) \/ R6 + 92 <= Ab T i) /\ ((Be T i < Rc /\ Nat.beq (Be T i) Cnt = false /\ Nat.beq (Be T i) Qs = false) \/ R6 + 92 <= Be T i))
    (qpK : forall c, 1 <= c -> c <= 11 -> ((Kt + c < Rc /\ Nat.beq (Kt + c) Cnt = false /\ Nat.beq (Kt + c) Qs = false) \/ R6 + 92 <= Kt + c))
    (qpL : forall c, 1 <= c -> c <= 10 -> ((L0 + c < Rc /\ Nat.beq (L0 + c) Cnt = false /\ Nat.beq (L0 + c) Qs = false) \/ R6 + 92 <= L0 + c))
    (qpB : forall i, Bc <= i -> i < Bc + 26 -> ((i < Rc /\ Nat.beq (i) Cnt = false /\ Nat.beq (i) Qs = false) \/ R6 + 92 <= i))
    (hTc : T <= K)
    (hTn : T <= K)
    (hTK : T <= K)
    (hkT : K <= T)
    (hW : 1 <= 2 * (h + 1))
    (hall : forall j r e w', j <= B -> r < K -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) r e (j + 1)) (j + 1) (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).1 (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).2 w')
    (hza : forall r, r < T -> allF (rdL xs k (binV (rA (Ps r) [])) (2 * (h + 1)) []) = true)
    (hl1 : forall r, (P1 r).length = (psK r).length)
    (hl2 : forall r, (P2 r).length = (psK r).length)
    (hv1 : forall r, Found.Pnp676.val (P1 r) = Found.Pnp676.val (psK r) + s)
    (hv2 : forall r, Found.Pnp676.val (P2 r) = Found.Pnp676.val (psK r) + s + 2 * (h + 1))
    (hc : forall r, r < T -> c.regs r = [])
    (hP : ClosedP Pg)
    (hWr : 2 * (h + 1) + rI = itemL (2 * (h + 1)) T)
    (hj : binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = j + 1)
    (hcov : CovW (prP K (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps)) (jAny xs k (binV pj) (2 * (h + 1)) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k Q0 (2 * (h + 1)) 0))) (j + 1))
    (a N : Nat)
    (Yacc : Nat)
    (Nr0 Eacc : Nat)
    (ya : Nat -> List Bool)
    (hrun : IRuns xs q Nr0 o0 x Eacc ya)
    (hEl : q.length <= Eacc)
    (hNl : q.length <= Nn_2)
    (hne : Not (Eacc = Nn_2))
    (pr : Nat -> List Nat)
    (jt : Nat)
    (hpr : forall j i, i ∈ pr j -> i < j)
    (hJ0 : (jAny xs k (binV pj) (2 * (h + 1)) nJ) 0 = true)
    (hRep : Found.Pnp1732.JRep xs k pj (2 * (h + 1)) nJ (jAny xs k (binV pj) (2 * (h + 1)) nJ))
    (hp1 : forall w, w ∈ pr (w + 1))
    (hWc : forall i, i < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)).length -> Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) i + 1 < pw 2 (2 * (h + 1)))
    (hcount : binV (fN xs k Q0 (2 * (h + 1)) 0) = (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)).length)
    (zhok : Found.Pnp1256.ProgOK m xs Pg T)
    (hCl : forall i, i < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)).length -> forall dd, dd < 2 * K -> Exists fun bb => Exists fun uu =>
      rdL xs k (binV (rA (Wps dd) (bitsW (2 * (h + 1)) (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) i + 1)))) (2 * (h + 1)) [] = bb :: uu /\
      (bb = true -> binV uu ∈ pr (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) i + 1)))
    (hsz : m + b <= pw 2 s)
    (hb : 1 <= pw 2 s)
    (hcw : c.pc <= Pg.length)
    (hfix : forall r, r < T -> forall dd, dd < 2 ->
      Exists fun f => fixC (rdL xs k (binV (rA (Wps (2 * r + dd)) (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) = some f)
    (hacc : allA xs k s (2 * (h + 1)) (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) (itemP (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1))) (fun r => Wps (2 * r + 0))
      (fun r => Wps (2 * r + 1)) Ps psK P1 P2 P1 T = true)
    (dB : List Bool)
    (hend : mnL (irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k Q0 (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0)))
        xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).pc Pg.length =
      binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []))
    (hd : binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = binV dB + 1)
    (hdl : dB.length = 2 * (h + 1))
    (hst : binV (fN xs k ((Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA ps dB)) (2 * (h + 1)) []))
    (hle : binV (fN xs k ((Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) + 1 * (2 * (h + 1))) (2 * (h + 1)) 0) <= Pg.length)
    (psO : Nat -> List Bool)
    (hokS : forall r, r < K -> okOS xs k (oC (itemP (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) (2 * (h + 1)) (psO r) (Ps r) (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0)
      ((irunW m xs Pg b (cI (Found.Pnp746.winCfg c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))))
        (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k Q0 (2 * (h + 1)) 0))) K Wps j) (binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0)))
        xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) T (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps)).regs r) = true)
    (hlo : forall r, r < K ->
      segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + binV (fldA xs k (oC (itemP (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) =
        (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1)
    (hsrc : forall r, r < K -> forall e, e < binV (fldA xs k (oC (itemP (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 1) ->
      rdC c (pw 2 s) (skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (Found.Pnp1486.iVals xs k (h + 1) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1)) d (jAny xs k (binV pj) (2 * (h + 1)) nJ) (wOf (fun i => (fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1) (fun i => (tv xs k (2 * (h + 1)) K Ps (pcTab xs k (2 * (h + 1)) ps) (fun u => skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) ((fun i => binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) [])) i + 1)) (binV (fN xs k Q0 (2 * (h + 1)) 0))) K Wps j) (j + 1) r (segI (pw 2 s) (nthP ((skH s K (tbT xs k psK s (2 * (h + 1)) (2 * (h + 1)))) (j + 1)) r).1 * pw 2 s + e) =
        nthC (decC (lstC xs k (2 * (h + 1)) (psO r) (Ps r) (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (binV (fldA xs k (oC (itemP (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) + 8 * (2 * (h + 1)) * T) (2 * (h + 1)) r) (2 * (h + 1)) 0) + e))
    (hE : forall r, r < K -> SkEq xs k s (2 * (h + 1)) (psK r) (P1 r) (P2 r) (Ps r) (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))
    (hokP : Found.Pnp1256.ProgOK m xs Pg K)
    (hpd : binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0))) (2 * (h + 1)) []) + 1)
    (F : Nat -> Nat -> List Bool)
    (hG : forall r, r < K -> Found.Pnp1807.TabS xs k (2 * (h + 1)) (Wps (2 * r + 0)) (Ps r) (fN xs k (Q0 + 1 * (2 * (h + 1)) + (binV (fN xs k Q0 (2 * (h + 1)) 0)) * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0) m xs0 Pg b (pw 2 s) c r (j + 1) (binV (F r 1)) (binV (F r 0)))
    (hf0 : forall r, r < K -> F r 0 = bitsW (2 * (h + 1)) (Found.Pnp1713.kk m xs0 Pg b s c r (j + 1)))
    (hkv : forall r, r < K -> Found.Pnp1713.kk m xs0 Pg b s c r (j + 1) < pw 2 (2 * (h + 1)))
    (xsY : List (List Bool))
    (Y : Nat)
    (hA : Found.Pnp1880.AgB xs xsY k Y)
    (hPs : forall r, r < K -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Ps r))
    (hpK : forall i e, i < K -> e < 2 -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Wps (2 * i + e)))
    (hps : Found.Pnp1880.Bd Y (2 * (h + 1)) ps)
    (hpdB : Found.Pnp1880.Bd Y (2 * (h + 1)) psPd)
    (hLe : forall ix, ix < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)).length -> Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) ix + 1 <= (j + 1))
    (hB : forall i v, beta m xs0 Pg b (pw 2 s) c i v < pw 2 (s + (2 * (h + 1))))
    (hN : forall ix, ix < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)).length -> (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) ix) + 1 < pw 2 (2 * h + 1))
    (hb_x : b <= pw 2 s)
    (R_x : Nat -> List (List Bool))
    (hS_x : pw 2 s < pw 2 (2 * (h + 1)))
    (hR_x : forall ix, (R_x ix).length = 8 * T)
    (hAW : forall ix, Found.Pnp1653.AllW (2 * (h + 1)) (R_x ix))
    (hRT : forall ix, ix < (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)).length -> forall i, i < T -> Found.Pnp1857.RecT m xs0 Pg b s (2 * (h + 1)) (2 * h + 1) c (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) ix + 1)
      (fun i => bitsW (2 * (h + 1)) (((Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) ix + 1)).regs i).length - beta m xs0 Pg b (pw 2 s) c i (Found.Pnp1726.nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) ix + 1))) (R_x ix) i)
    (N_x : Nat)
    (g : Nat -> Bool)
    (cs : List (Prod Nat (List Bool)))
    (cnt : List Bool)
    (hcnt : cnt.length = (2 * (h + 1)))
    (hNb : Q0 + (1 + (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)).length * (2 + 10 * T)) * (2 * (h + 1)) <= N_x)
    (hPW : Pg.length < pw 2 (2 * (h + 1)))
    (xs1 : List (List Bool))
    (hxs : xs = Found.Pnp1865.setS xs1 k (Found.Pnp1898.fnL (putAll cs (putFs Q0 (2 * (h + 1)) (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt)) i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt)) ix + 1)).pc) i) (R_x i) ((roZ h s m xs0 Pg b c (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt))) i) T) (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt)).length) g)) N_x))
    (hxs0 : xs0 = Found.Pnp1865.setS xs1 k [])
    (hk1 : k < xs1.length)
    (hPk : forall n k' i e z o, Found.Pnp774.inthI Pg n = some (Found.Pnp774.IIns.rdx k' i e z o) -> Not (k' = k))
    (hBO : Found.Pnp1899.BlkOut Q0 (Q0 + (cnt :: catF (fun i => itemF (2 * (h + 1)) (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt)) i) ((fun ix => (Found.Pnp1244.St m xs0 Pg b c (Found.Pnp1726.nthN (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt)) ix + 1)).pc) i) (R_x i) ((roZ h s m xs0 Pg b c (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt))) i) T) (predL (cX pr (jAny xsY k (binV pj) (2 * (h + 1)) nJ) jt)).length).length * (2 * (h + 1))) cs)
    (hJY : binV pj + nJ * (2 * (h + 1)) <= Y)
    (Bw : Nat)
    (hTY : forall v, v <= j + 1 + 1 -> forall r, r < K -> Found.Pnp1415.cPos psK v r + s + (2 * (h + 1)) + (2 * (h + 1)) <= Y)
    (hHY : forall u, u <= j + 1 -> (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) u = Found.Pnp1254.skT m xs0 Pg b (pw 2 s) c K u)
    (hIY : forall u, u < j + 1 -> Found.Pnp1877.TFH xsY xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) u)
    (D P : Nat)
    (X1 X2 Y0 Y2 Z0 Z2 : Nat -> List Bool)
    (lqD : forall i, 2 * (P1 i).length + 2 * (Ps i).length + (psK i).length + (P1 i).length + (P2 i).length +
      3 * (Wps (2 * i + 0)).length + 3 * (Wps (2 * i + 1)).length + 1938 = D)
    (lqD2 : forall r, Found.Pnp1953.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (lqD2b : forall r, Found.Pnp1945.cLen (psK r) (X1 r) (X2 r) (Y0 r) (P1 r) (Y2 r) (Wps (2 * r + 0)) (Z0 r) (Z2 r) +
      (2 * (Ps r).length + (Wps (2 * r + 0)).length + 292) = D2)
    (lqP : forall d, (Wps d).length = P)
    (lqDS : forall r, 2 * (psK r).length + 2 * (P1 r).length + 2 * (P2 r).length + (Ps r).length + 631 = DS)
    (lqQ : Found.Pnp1921.CodeAt q o0 (Found.Pnp1956.QL o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd))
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
    (e_B : B0 = 3 * T + 1 + 336)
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
    (hjBi : forall i, i < (binV (fN xs k Q0 (2 * (h + 1)) 0)) -> (fun i => binV (fN xs k (Q0 + 1 * (2 * (h + 1)) + i * itemL (2 * (h + 1)) T) (2 * (h + 1)) 0)) i <= B + 1)
    (hprA : forall j i, i ∈ (prP K (Cof xs k (2 * (h + 1)) (2 * (h + 1)) Wps)) j -> i < j)
    (hjB : j <= B)
    (hjBc : forall i, (nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) i) <= B)
    (hpBc : forall i, ((nthN (predL (cX pr (jAny xs k (binV pj) (2 * (h + 1)) nJ) jt)) i) + 1) <= B + 1)
    (hpB : (j + 1) <= B + 1) :
    (forall w, (forall e, e ∈ w -> e.1 < j + 1) -> w.length <= Bw -> Cons d (prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (F2 m xs0 Pg b (pw 2 s) c K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) nJ) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) w ->
      CovW (prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) nJ) w (j + 1) ->
      Qc (F2 m xs0 Pg b (pw 2 s) c K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) nJ) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) (accPc a) N (j + 1)
        (valW d (prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (F2 m xs0 Pg b (pw 2 s) c K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (jAny xsY k (binV pj) (2 * (h + 1)) nJ) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) w (j + 1)) (look (vw d (jAny xsY k (binV pj) (2 * (h + 1)) nJ) (tv xsY k (2 * (h + 1)) K Ps (pcTab xsY k (2 * (h + 1)) ps) (fun u => skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))) (u + 1))) w) ((prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1))))) (j + 1)))) /\
    Found.Pnp1877.TFH xsY xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) (j + 1) :=
  Found.Pnp2056.chk_stepRB (B := B) (hjBi := hjBi) (hprA := hprA) (hjB := hjB) (hjBc := hjBc) (hpBc := hpBc) (hpB := hpB) xs0 h K psK d pj Wps c j xs q o0 WS SS Kc F_c Pv R2 Jv Jn k R M u T Nn S t D2 b vr Kt ps L0 psPd Ps P1 P2 Pg Bc hok_c hBo m s Q0 nJ hs x hz x16 hji xW xS xK xM hE_c hT hxS hxt hxu xF hxv x0_c xL hBx Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B0 rI qb zc z4 z5 z6 xW2 xR xV xB hqb xPJ xnJ xQ xC Nn_2 hok_2 hreg_2 hpc_2 DS qpR qpE qpK qpL qpB hTc hTn hTK hkT hW hall hza hl1 hl2 hv1 hv2 hc hP hWr hj hcov a N Yacc Nr0 Eacc ya hrun hEl hNl hne pr jt hpr hJ0 hRep hp1 hWc hcount zhok hCl hsz hb hcw hfix hacc dB hend hd hdl hst hle psO hokS hlo hsrc hE hokP hpd F hG hf0 hkv xsY Y hA hPs hpK hps hpdB hLe hB hN hb_x R_x hS_x hR_x hAW hRT N_x g cs cnt hcnt hNb hPW xs1 hxs hxs0 hk1 hPk hBO hJY Bw hTY hHY hIY D P X1 X2 Y0 Y2 Z0 Z2 lqD (Found.Pnp1959.n1 q o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd lqD lqD2 lqP lqQ hNn) (Found.Pnp1959.n2 q o0 k R WS SS Kc F_c M u T Nn S t vr Kt L0 Bc D D2 Pv R2 Jv Jn Rc R4 R5 R6 WS2 RS WC QB Qs Cnt PJs nJs Nn2 P K Nn_2 DS a Yacc Wps Ps psK P1 P2 X1 X2 Y0 Y2 Z0 Z2 Pg ps psPd lqD lqD2 lqD2b lqP lqQ hNl) lqD2 lqD2b lqP lqDS lqQ e_S e_t e_u e_M e_Kc e_F_c e_Pv e_Jv e_Jn e_vr e_WS e_SS e_R e_R2 e_L0 e_Kt e_Bc e_B e_WS2 e_RS e_WC e_QB e_PJs e_nJs e_Qs e_Cnt e_Rc e_R4 e_R5 e_R6

end Found.Pnp2057

#print axioms Found.Pnp2057.inth_of_lt
#print axioms Found.Pnp2057.code_lt
#print axioms Found.Pnp2057.rec_in
#print axioms Found.Pnp2057.codes
#print axioms Found.Pnp2057.n1
#print axioms Found.Pnp2057.n2
#print axioms Found.Pnp2057.chk_stepNB
