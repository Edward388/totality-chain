/-
  T330 piece 2092. found/Pnp2092 -- the window start bound from halting (route (a)-2, concrete checker
  H10 step (v)): sound_accG (Pnp2091) asks hB, a bound on the window start beta at every block v, and
  hRegW. A halted configuration is fixed by the run (irunW_halt), so once the run is halted at block N+1
  every later block is the same configuration (st_halt). The start registers eR are empty, so up to
  block N+1 a register has at most b (N+1) bits (st_len, Pnp2090); hB and hRegW then follow from
  b (N+1) < 2^W and the run being halted at block N+1. sound_accH is sound_accG with these two
  hypotheses in place of hB and hRegW.

  irunW_halt, st_halt, ex_add, mul_le_l, lt_or_ge', beta_le, beta_all, sound_accH.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2091

namespace Found.Pnp2092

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

theorem irunW_halt (mw : Nat) (xs : List (List Bool)) (p : List IIns) :
    forall (n : Nat) (c : Cfg), Found.Pnp774.inthI p c.pc = none -> Found.Pnp1237.irunW mw xs p n c = c
  | 0, _, _ => rfl
  | n + 1, c, h => by
    have e : Found.Pnp1237.istepW mw xs p c = c := by
      show Found.Pnp1237.iexecW mw xs c (Found.Pnp774.inthI p c.pc) = c
      rw [h]
      rfl
    show Found.Pnp1237.irunW mw xs p n (Found.Pnp1237.istepW mw xs p c) = c
    rw [e]
    exact irunW_halt mw xs p n c h

theorem st_halt (mw : Nat) (xs : List (List Bool)) (p : List IIns) (b : Nat) (c : Cfg) (j : Nat)
    (h : Found.Pnp774.inthI p (Found.Pnp1244.St mw xs p b c j).pc = none) :
    forall d, Found.Pnp1244.St mw xs p b c (j + d) = Found.Pnp1244.St mw xs p b c j
  | 0 => rfl
  | d + 1 => by
    show Found.Pnp1244.St mw xs p b c (j + d + 1) = _
    rw [Found.Pnp1244.st_succ, st_halt mw xs p b c j h d]
    exact irunW_halt mw xs p b _ h

theorem ex_add {m : Nat} : forall {n : Nat}, m <= n -> Exists fun k => n = m + k
  | _, Nat.le.refl => ⟨0, rfl⟩
  | _, Nat.le.step h => match ex_add h with
    | ⟨k, e⟩ => ⟨k + 1, congrArg Nat.succ e⟩

theorem mul_le_l (b : Nat) {v : Nat} : forall {n : Nat}, v <= n -> b * v <= b * n
  | _, Nat.le.refl => Nat.le_refl _
  | _, Nat.le.step h => Nat.le_trans (mul_le_l b h) (Nat.le_add_right _ b)

theorem lt_or_ge' (a v : Nat) : a < v \/ v <= a := by
  induction v with
  | zero => exact Or.inr (Nat.zero_le a)
  | succ v ih =>
    cases ih with
    | inl h => exact Or.inl (Nat.le.step h)
    | inr h =>
      cases h with
      | refl => exact Or.inl (Nat.le_refl _)
      | step h' => exact Or.inr (Nat.succ_le_succ h')

theorem beta_le (mw : Nat) (xs : List (List Bool)) (p : List IIns) (b sz : Nat) (P0l : Nat) (i v : Nat) :
    Found.Pnp1249.beta mw xs p b sz (Cfg.mk P0l Found.Pnp1775.eR) i v <= b * v :=
  Nat.le_trans (Found.Pnp2090.bot_le sz _)
    (Nat.le_trans (Found.Pnp2090.st_len mw xs p b (Cfg.mk P0l Found.Pnp1775.eR) v i)
      (Nat.le_of_eq (Nat.zero_add (b * v))))

theorem beta_all (mw : Nat) (xs : List (List Bool)) (p : List IIns) (b sz : Nat) (P0l N W : Nat)
    (hH : Found.Pnp774.inthI p (Found.Pnp1244.St mw xs p b (Cfg.mk P0l Found.Pnp1775.eR) (N + 1)).pc = none)
    (hR : b * (N + 1) < W) :
    forall i v, Found.Pnp1249.beta mw xs p b sz (Cfg.mk P0l Found.Pnp1775.eR) i v < W := by
  intro i v
  cases lt_or_ge' (N + 1) v with
  | inl hv =>
    obtain ⟨d, hd⟩ := ex_add (Nat.le_of_lt hv)
    have e : Found.Pnp1249.beta mw xs p b sz (Cfg.mk P0l Found.Pnp1775.eR) i v =
        Found.Pnp1249.beta mw xs p b sz (Cfg.mk P0l Found.Pnp1775.eR) i (N + 1) := by
      show (Found.Pnp671.bot sz ((Found.Pnp1244.St mw xs p b _ v).regs i)).length =
        (Found.Pnp671.bot sz ((Found.Pnp1244.St mw xs p b _ (N + 1)).regs i)).length
      rw [hd, st_halt mw xs p b _ (N + 1) hH d]
    rw [e]
    exact Nat.lt_of_le_of_lt (beta_le mw xs p b sz P0l i (N + 1)) hR
  | inr hv =>
    exact Nat.lt_of_le_of_lt (Nat.le_trans (beta_le mw xs p b sz P0l i v) (mul_le_l b hv)) hR

theorem sound_accH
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
    (rI : Nat)
    (Nn_2 : Nat)
    (DS : Nat)
    (hTc : T <= K)
    (hkT : K <= T)
    (hW : 1 <= 2 * (h + 1))
    (hc : forall r, r < T -> c.regs r = [])
    (hP : ClosedP Pg)
    (hWr : 2 * (h + 1) + rI = itemL (2 * (h + 1)) T)
    (a N : Nat)
    (Yacc : Nat)
    (hNl : q.length <= Nn_2)
    (hJ0 : (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xsY k 0 (2 * (h + 1)) 0))) 0 = true)
    (hRep : Found.Pnp1732.JRep xsY k pj (2 * (h + 1)) (binV (fN xsY k 0 (2 * (h + 1)) 0)) (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xsY k 0 (2 * (h + 1)) 0))))
    (zhok : Found.Pnp1256.ProgOK m xs0 Pg T)
    (hsz : m + b <= pw 2 s)
    (hb : 1 <= pw 2 s)
    (hcw : c.pc <= Pg.length)
    (hokP : Found.Pnp1256.ProgOK m xs0 Pg K)
    (Y : Nat)
    (hPs : forall r, r < K -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Ps r))
    (hpK : forall i e, i < K -> e < 2 -> Found.Pnp1880.Bd Y (2 * (h + 1)) (Wps (2 * i + e)))
    (hps : Found.Pnp1880.Bd Y (2 * (h + 1)) ps)
    (hpdB : Found.Pnp1880.Bd Y (2 * (h + 1)) psPd)
    (hb_x : b <= pw 2 s)
    (hS_x : pw 2 s < pw 2 (2 * (h + 1)))
    (hPW : Pg.length < pw 2 (2 * (h + 1)))
    (xs1 : List (List Bool))
    (hxs0 : xs0 = Found.Pnp1865.setS xs1 k [])
    (hk1 : k < xs1.length)
    (hPk : forall n k' i e z o, Found.Pnp774.inthI Pg n = some (Found.Pnp774.IIns.rdx k' i e z o) -> Not (k' = k))
    (hJY : binV pj + (binV (fN xsY k 0 (2 * (h + 1)) 0)) * (2 * (h + 1)) <= Y)
    (Bw : Nat)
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
    (hH : CodeAt q oH (Found.Pnp1971.HeadL oH k Nn (2 * (h + 1)) (L + 40) T (3 * T + 1) s m b rI Ps pj))
    (e_o0 : o0 = oH + Found.Pnp1961.hlen (Found.Pnp1968.csA (3 * T + 1 + 10) (3 * T + 1 + 712) (2 * (h + 1))) + 44 + 199 + 24 + (L + 40) * T + Found.Pnp1961.hlen (Found.Pnp1971.csH (3 * T + 1) s m b (2 * (h + 1)) rI pj))
    (ho : o0 < q.length)
    (hpj : binV pj = 0 + 1 * (2 * (h + 1)))
    (hbP : forall r, Found.Pnp676.val (psK r) + s + (2 * (h + 1)) < Found.Pnp676.p2 L)
    (hNN2 : q.length <= Nn2)
    (hYb : forall p, p < Y -> Exists fun bb => Found.Pnp774.strAt xsY k p = some bb)
    (hYQ : Y <= (0 + 1 * (2 * (h + 1)) + binV (fN xsY k 0 (2 * (h + 1)) 0) * (2 * (h + 1))))
    (hWY : (2 * (h + 1)) <= Y)
    (hallY : forall j r e w', r < K -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) r e (j + 1)) (j + 1) (Cof xsY k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).1 (Cof xsY k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).2 w')
    (hsW : s + 2 <= (2 * (h + 1)))
    (P0 : List IIns)
    (b0 M0 : Nat)
    (hPg : Pg = dlyP P0 (b0 + 1))
    (hbb : b = b0 + 1)
    (hcc : c = Cfg.mk (P0.length + 1) eR)
    (c_hP : ClosedP P0)
    (c_hokP : ProgOK m xs0 P0 K)
    (c_hN : 1 <= N)
    (c_hB : forall j, (prH (pw 2 s) K (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) j).length * M0 <= Bw)
    (c_h0 : (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) 0 = skT m xs0 (dlyP P0 (b0 + 1)) (b0 + 1) (pw 2 s) (Cfg.mk (P0.length + 1) eR) K 0)
    (c_hcone : forall j, j < N + 1 -> forall l, Up (prP K (Cof xsY k (2 * (h + 1)) (2 * (h + 1)) Wps)) (jOff (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xsY k 0 (2 * (h + 1)) 0)))) j l -> Inc l -> l.length <= M0)
    (c_hsk1 : (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) 1 = Found.Pnp740.skL (fun _ => (0, 0)) K)
    (c_hpc : Found.Pnp1354.allF (Found.Pnp1289.rdL xsY k (binV (Found.Pnp1294.rA ps [])) (2 * (h + 1)) []) = true)
    (c_hz : forall r, r < K -> Found.Pnp1354.allF (Found.Pnp1289.rdL xsY k (binV (Found.Pnp1294.rA (Ps r) [])) (2 * (h + 1)) []) = true)
    (c_hT0 : (fun u => Found.Pnp1877.TFH xsY xs0 h k s T K (fun r => Wps (2 * r + 0)) (fun r => Wps (2 * r + 1)) Ps Wps c m b ps psPd Pg (fun u => (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) (u + 1)) u) 0)
    (hAccZ : forall (z : List Bool) (xs : List (List Bool)), xs = Found.Pnp1865.setS xs1 k z -> Exists fun Nr : Nat => Exists fun Eacc : Nat => Exists fun ya : Nat -> List Bool => (q.length <= Eacc) /\ (Not (Eacc = Nn_2)) /\ (IRuns xs q Nr oH (fun _ => []) Eacc ya) /\ (Not (Eacc = Nn)) /\ (Not (Eacc = Nn2)))
    (hNW : N + 1 < pw 2 (2 * h + 1))
    (hYpos : forall r, r < K -> Found.Pnp1415.cPos psK (N + 1) r + s + (2 * (h + 1)) + (2 * (h + 1)) <= Y)
    (hBw : Bw = (K + K + 1) * M0)
    (hq : 4 <= Found.Pnp1277.qOf (K + K + 1) (N + 1))
    (hM : forall x, Found.Pnp1277.qOf (K + K + 1) (N + 1) * x <= N + 1 -> x + 1 <= M0)
    (hHalt : Found.Pnp774.inthI Pg (Found.Pnp1244.St m xs0 Pg b c (N + 1)).pc = none)
    (hRun : b * (N + 1) < pw 2 (2 * (h + 1))) :
    accPc a (Found.Pnp1261.v2 m xs0 (dlyP P0 (b0 + 1)) (b0 + 1) (pw 2 s) (Cfg.mk (P0.length + 1) eR) K N) = true := by
  have hW2 : pw 2 (2 * (h + 1)) <= pw 2 (s + (2 * (h + 1))) := Found.Pnp1276.pw_mono' _ _ (Nat.le_add_left _ _)
  have hB : forall i v, beta m xs0 Pg b (pw 2 s) c i v < pw 2 (s + (2 * (h + 1))) := by
    rw [hcc] at hHalt
    rw [hcc]
    exact beta_all m xs0 Pg b (pw 2 s) (P0.length + 1) N _ hHalt (Nat.lt_of_lt_of_le hRun hW2)
  have hRegW : forall r, r < K -> (c.regs r).length + b * (N + 1) < pw 2 (2 * (h + 1)) := by
    intro r _
    rw [hcc]
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add _)) hRun
  exact Found.Pnp2091.sound_accG L xs0 h K psK d pj Wps c xsY q o0 WS SS Kc F_c Pv R2 Jv Jn k R M u T Nn S t D2 b vr Kt ps L0 psPd Ps Pg Bc hok_c m s Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B0 rI Nn_2 DS hTc hkT hW hc hP hWr a N Yacc hNl hJ0 hRep zhok hsz hb hcw hokP Y hPs hpK hps hpdB hB hb_x hS_x hPW xs1 hxs0 hk1 hPk hJY Bw D P lqQ e_S e_t e_u e_M e_Kc e_F_c e_Pv e_Jv e_Jn e_vr e_WS e_SS e_R e_R2 e_L0 e_Kt e_Bc _e_B e_WS2 e_RS e_WC e_QB e_PJs e_nJs e_Qs e_Cnt e_Rc e_R4 e_R5 e_R6 hNn hwK hwPs hwW eD eD2 eP eDS oH hH e_o0 ho hpj hbP hNN2 hYb hYQ hWY hallY hsW P0 b0 M0 hPg hbb hcc c_hP c_hokP c_hN c_hB c_h0 c_hcone c_hsk1 c_hpc c_hz c_hT0 hAccZ hNW hYpos hBw hq hM hRegW

end Found.Pnp2092

#print axioms Found.Pnp2092.irunW_halt
#print axioms Found.Pnp2092.st_halt
#print axioms Found.Pnp2092.ex_add
#print axioms Found.Pnp2092.mul_le_l
#print axioms Found.Pnp2092.lt_or_ge'
#print axioms Found.Pnp2092.beta_le
#print axioms Found.Pnp2092.beta_all
#print axioms Found.Pnp2092.sound_accH
