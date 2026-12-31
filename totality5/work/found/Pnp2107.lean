/-
  T330 piece 2107. found/Pnp2107 -- the cone test (route (a)-2, concrete checker H10 step (v), part (E4)
  of PNP_MAP note 91 progress 723): a big-cone witness (Up and Inc, Pnp1282) is a finite object, and
  coneB decides it (memB, anyB, allLt; up_coneB and inc_incB: a witness passes the test). Since a
  witness can be cut to any shorter length (up_trunc), the cone bound "every witness for j has at most
  M members" follows from "no list of length M + 1 passes coneB" (cone_bound). sound_accC is sound_accJ
  (Pnp2106) with the cone hypothesis replaced by this test over lists of length N + 3.

  memB, memB_of, anyB, anyB_of, allLt, allLt_of, upB, incB, coneB, up_upB, inc_incB, cone_bound,
  sound_accC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2106
import found.Pnp2098

namespace Found.Pnp2107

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

def memB (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: l => Nat.beq y x || memB x l

theorem memB_of (x : Nat) : forall l : List Nat, x ∈ l -> memB x l = true
  | [], h => nomatch h
  | _ :: l, h => by
    cases h with
    | head => exact Found.Pnp2106.or_l (Found.Pnp2106.beq_self x)
    | tail _ h' => exact Found.Pnp2106.or_r (memB_of x l h')

def anyB (p : Nat -> Bool) : List Nat -> Bool
  | [] => false
  | v :: l => p v || anyB p l

theorem anyB_of (p : Nat -> Bool) : forall (l : List Nat) (v : Nat), v ∈ l -> p v = true -> anyB p l = true
  | [], _, h, _ => nomatch h
  | _ :: l, v, h, hp => by
    cases h with
    | head => exact Found.Pnp2106.or_l hp
    | tail _ h' => exact Found.Pnp2106.or_r (anyB_of p l v h' hp)

def allLt (x : Nat) : List Nat -> Bool
  | [] => true
  | y :: l => Found.Pnp2098.ltB x y && allLt x l

theorem allLt_of (x : Nat) : forall l : List Nat, (forall y, y ∈ l -> x < y) -> allLt x l = true
  | [], _ => rfl
  | y :: l, h => by
    show (Found.Pnp2098.ltB x y && allLt x l) = true
    rw [Found.Pnp2098.ltB_of (h y (List.Mem.head l)), allLt_of x l (fun z hz => h z (List.Mem.tail y hz))]
    rfl

/-- The Up condition as a test. -/
def upB (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : List Nat -> Bool
  | [] => true
  | x :: l => upB pr J j l && (Nat.beq x j || (!(J x) && anyB (fun v => !(J v) && memB x (pr v)) l))

def incB : List Nat -> Bool
  | [] => true
  | x :: l => allLt x l && incB l

def coneB (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) (l : List Nat) : Bool := upB pr J j l && incB l

theorem not_t {b : Bool} (h : b = false) : (!b) = true := by rw [h]; rfl

theorem up_upB (pr : Nat -> List Nat) (J : Nat -> Bool) (j : Nat) : forall l : List Nat, Up pr J j l -> upB pr J j l = true
  | [], _ => rfl
  | _ :: _, Up.cons x l hu hx => by
    show (upB pr J j l && (Nat.beq x j || (!(J x) && anyB (fun v => !(J v) && memB x (pr v)) l))) = true
    rw [up_upB pr J j l hu]
    cases hx with
    | inl e =>
      rw [e, Found.Pnp2106.beq_self j]
      rfl
    | inr hr =>
      obtain ⟨hJ, v, hv, hJv, hp⟩ := hr
      have ha : anyB (fun v => !(J v) && memB x (pr v)) l = true := by
        refine anyB_of _ l v hv ?_
        show (!(J v) && memB x (pr v)) = true
        rw [not_t hJv, memB_of x (pr v) hp]
        rfl
      rw [not_t hJ, ha]
      exact Found.Pnp2106.or_r rfl

theorem inc_incB : forall l : List Nat, Inc l -> incB l = true
  | [], _ => rfl
  | _ :: _, Inc.cons x l hl hi => by
    show (allLt x l && incB l) = true
    rw [allLt_of x l hl, inc_incB l hi]
    rfl

theorem cone_bound (pr : Nat -> List Nat) (J : Nat -> Bool) (j M : Nat)
    (h : forall l : List Nat, l.length = M + 1 -> coneB pr J j l = false) :
    forall l : List Nat, Up pr J j l -> Inc l -> l.length <= M := by
  intro l hu hi
  cases Found.Pnp2092.lt_or_ge' M l.length with
  | inr hle => exact hle
  | inl hlt =>
    obtain ⟨l', hu', hi', hl'⟩ := Found.Pnp1282.up_trunc pr J j l hu hi (M + 1) hlt
    have t : coneB pr J j l' = true := by
      show (upB pr J j l' && incB l') = true
      rw [up_upB pr J j l' hu', inc_incB l' hi']
      rfl
    have f := h l' hl'
    rw [t] at f
    cases f

theorem sound_accC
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
    (hallY : forall j r e w', r < K -> e < 2 -> LCk (tp (pw 2 s) (skH s K (tbT xsY k psK s (2 * (h + 1)) (2 * (h + 1)))) r e (j + 1)) (j + 1) (Cof xsY k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).1 (Cof xsY k (2 * (h + 1)) (2 * (h + 1)) Wps (j + 1) r e).2 w')
    (hsW : s + 2 <= (2 * (h + 1)))
    (P0 : List IIns)
    (b0 : Nat)
    (hPg : Pg = dlyP P0 (b0 + 1))
    (hbb : b = b0 + 1)
    (hcc : c = Cfg.mk (P0.length + 1) eR)
    (c_hP : ClosedP P0)
    (c_hokP : ProgOK m xs0 P0 K)
    (c_hN : 1 <= N)
    (hConeB : forall j, j < N + 1 -> forall l : List Nat, l.length = N + 3 -> coneB (prP K (Cof xsY k (2 * (h + 1)) (2 * (h + 1)) Wps)) (jOff (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xsY k 0 (2 * (h + 1)) 0)))) j l = false)
    (hAccZ : forall (z : List Bool) (xs : List (List Bool)), xs = Found.Pnp1865.setS xs1 k z -> Exists fun Nr : Nat => Exists fun Eacc : Nat => Exists fun ya : Nat -> List Bool => (q.length <= Eacc) /\ (Not (Eacc = Nn_2)) /\ (IRuns xs q Nr oH (fun _ => []) Eacc ya) /\ (Not (Eacc = Nn)) /\ (Not (Eacc = Nn2)))
    (hNW : N + 1 < pw 2 (2 * h + 1))
    (hHalt : Found.Pnp774.inthI Pg (Found.Pnp1244.St m xs0 Pg b c (N + 1)).pc = none)
    (hRun : b * (N + 1) < pw 2 (2 * (h + 1)))
    (hTh : Found.Pnp1277.th (K + K + 1) 4 <= N + 1)
    (hwps : ps.length = L)
    (hwpd : psPd.length = L)
    (hYL : pw 2 (L + (2 * (h + 1))) + s + (2 * (h + 1)) + (2 * (h + 1)) <= (binV pj + (binV (fN xsY k 0 (2 * (h + 1)) 0)) * (2 * (h + 1))))
    (hHdr : Found.Pnp2104.hdrB xsY k psK Ps ps s (2 * (h + 1)) K = true)
    (hnJ : 0 < (binV (fN xsY k 0 (2 * (h + 1)) 0)))
    (hJ0b : Found.Pnp1354.allF (Found.Pnp1446.jE xsY k (binV pj) (2 * (h + 1)) 0) = true) :
    accPc a (Found.Pnp1261.v2 m xs0 (dlyP P0 (b0 + 1)) (b0 + 1) (pw 2 s) (Cfg.mk (P0.length + 1) eR) K N) = true :=
  Found.Pnp2106.sound_accJ L xs0 h K psK d pj Wps c xsY q o0 WS SS Kc F_c Pv R2 Jv Jn k R M u T Nn S t D2 b vr Kt ps L0 psPd Ps Pg Bc hok_c m s Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Nn2 B0 Nn_2 DS hTc hkT hc hP a N Yacc hNl zhok hsz hcw hokP hb_x hPW xs1 hxs0 hk1 hPk D P lqQ e_S e_t e_u e_M e_Kc e_F_c e_Pv e_Jv e_Jn e_vr e_WS e_SS e_R e_R2 e_L0 e_Kt e_Bc _e_B e_WS2 e_RS e_WC e_QB e_PJs e_nJs e_Qs e_Cnt e_Rc e_R4 e_R5 e_R6 hNn hwK hwPs hwW eD eD2 eP eDS oH hH e_o0 ho hpj hbP hNN2 hYb hallY hsW P0 b0 hPg hbb hcc c_hP c_hokP c_hN (fun j hj => cone_bound (prP K (Cof xsY k (2 * (h + 1)) (2 * (h + 1)) Wps)) (jOff (jAny xsY k (binV pj) (2 * (h + 1)) (binV (fN xsY k 0 (2 * (h + 1)) 0)))) j (N + 2) (hConeB j hj)) hAccZ hNW hHalt hRun hTh hwps hwpd hYL hHdr hnJ hJ0b

end Found.Pnp2107

#print axioms Found.Pnp2107.memB_of
#print axioms Found.Pnp2107.anyB_of
#print axioms Found.Pnp2107.allLt_of
#print axioms Found.Pnp2107.up_upB
#print axioms Found.Pnp2107.inc_incB
#print axioms Found.Pnp2107.cone_bound
#print axioms Found.Pnp2107.sound_accC
#print axioms Found.Pnp2107.not_t
