/-
  T330 piece 1734. found/Pnp1734 -- checks (C1) and (C2) with reject reasons (route (a)-2, PNP_MAP note 91
  progress 383, completeness step H6z-1): c12_run (Pnp1627) joined c1_runR (Pnp1622), whose two failure
  exits carry no reason. c12_runD joins the decision form c1_runRD (Pnp1649) instead, through c1_preF
  (c1_pre of Pnp1626 with the failure part of the run as any predicate Fl), so the failure exits of check
  (C1) in the joined run come with VWhy (value pass) or an entry with CWhy (cover pass); for the honest
  cone refutation both are false (c1_hon_cone, Pnp1733), which leaves the end of check (C2) or its own
  reject exit.

  c1_preF, c12_runD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1622
import found.Pnp1649
import found.Pnp1625
import found.Pnp1626

namespace Found.Pnp1734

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

theorem c1_preF (xs : List (List Bool)) (q : List IIns) (o0 Ex Ex2 Rc R6 Cnt Qs : Nat)
    (R W s M m T S b t u vr K L0 B Qg : Nat) (x : Nat -> List Bool)
    (I X : Prop) (Fl : Nat -> (Nat -> List Bool) -> Prop) (G : (Nat -> List Bool) -> Prop) (gR : forall y, G y -> Rdy R W s M m T S b t u vr K L0 B y)
    (pR : forall c, c < 92 -> (R + c < Rc /\ Nat.beq (R + c) Cnt = false /\ Nat.beq (R + c) Qs = false) \/ R6 + 92 <= R + c)
    (pM : (M < Rc /\ Nat.beq M Cnt = false /\ Nat.beq M Qs = false) \/ R6 + 92 <= M)
    (pE : forall i, i < T ->
      ((i < Rc /\ Nat.beq i Cnt = false /\ Nat.beq i Qs = false) \/ R6 + 92 <= i) /\
      ((Ab T i < Rc /\ Nat.beq (Ab T i) Cnt = false /\ Nat.beq (Ab T i) Qs = false) \/ R6 + 92 <= Ab T i) /\
      ((Be T i < Rc /\ Nat.beq (Be T i) Cnt = false /\ Nat.beq (Be T i) Qs = false) \/ R6 + 92 <= Be T i))
    (pT : (T < Rc /\ Nat.beq T Cnt = false /\ Nat.beq T Qs = false) \/ R6 + 92 <= T)
    (pS : (S < Rc /\ Nat.beq S Cnt = false /\ Nat.beq S Qs = false) \/ R6 + 92 <= S)
    (pt : (t < Rc /\ Nat.beq t Cnt = false /\ Nat.beq t Qs = false) \/ R6 + 92 <= t)
    (pu : (u < Rc /\ Nat.beq u Cnt = false /\ Nat.beq u Qs = false) \/ R6 + 92 <= u)
    (pv : (vr < Rc /\ Nat.beq vr Cnt = false /\ Nat.beq vr Qs = false) \/ R6 + 92 <= vr)
    (pK : forall c, 1 <= c -> c <= 11 ->
      (K + c < Rc /\ Nat.beq (K + c) Cnt = false /\ Nat.beq (K + c) Qs = false) \/ R6 + 92 <= K + c)
    (pL : forall c, 1 <= c -> c <= 10 ->
      (L0 + c < Rc /\ Nat.beq (L0 + c) Cnt = false /\ Nat.beq (L0 + c) Qs = false) \/ R6 + 92 <= L0 + c)
    (pB : forall i, B <= i -> i < B + 26 -> (i < Rc /\ Nat.beq i Cnt = false /\ Nat.beq i Qs = false) \/ R6 + 92 <= i)
    (h : Exists fun N => Exists fun y =>
      ((Exists fun N1 => Exists fun y1 => ((forall z, z < Rc -> Nat.beq z Cnt = false -> Nat.beq z Qs = false -> y z = y1 z) /\
        (forall z, R6 + 92 <= z -> y z = y1 z)) /\ IRuns xs q N1 o0 x Ex y1 /\ I /\ OSt R W y1 Qg /\ G y1) /\
        IRuns xs q N o0 x Ex2 y /\ X) \/
      Fl N y) :
    Exists fun N => Exists fun y =>
      (((Exists fun N1 => Exists fun y1 => IRuns xs q N1 o0 x Ex y1 /\ I /\ OSt R W y1 Qg /\ G y1) /\ X) /\
        IRuns xs q N o0 x Ex2 y /\ (Rdy R W s M m T S b t u vr K L0 B y /\ OSt R W y Qg)) \/
      Fl N y := by
  obtain ⟨N, y, r⟩ := h
  cases r with
  | inr F => exact ⟨N, y, Or.inr F⟩
  | inl P =>
    obtain ⟨⟨N1, y1, ⟨fl, fh⟩, R1, i1, o1, g1⟩, R2, xx⟩ := P
    have hk : forall z, ((z < Rc /\ Nat.beq z Cnt = false /\ Nat.beq z Qs = false) \/ R6 + 92 <= z) -> y z = y1 z :=
      fun z hz => by
        cases hz with
        | inl a => exact fl z a.1 a.2.1 a.2.2
        | inr a => exact fh z a
    exact ⟨N, y, Or.inl ⟨⟨⟨N1, y1, R1, i1, o1, g1⟩, xx⟩, R2,
      Found.Pnp1623.rdy_keep R W s M m T S b t u vr K L0 B _ y1 y hk pR pM pE pT pS pt pu pv pK pL pB (gR y1 g1),
      Found.Pnp1623.ost_keep R W Qg _ y1 y hk pR o1⟩⟩

theorem c12_runD (xs : List (List Bool)) (q : List IIns) (o0 WS SS b1 b2 b3 b4 b5 hp0 : Nat) (h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn : Nat)
    (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (vr Z ee Kt pa1 pa2 Yc : Nat) (ps : List Bool)
    (L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo : Nat) (psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (hp : PreAt q o0 k R WS SS Kc b1 b2 b3 b4 b5 hp0) (hpush : inthI q hp0 = some (.base (.push F true)))
    (hh : hp0 + 1 = h)
    (Bc : Nat) (Qa Qb Qc : Nat -> List Bool)
    (he : Found.Pnp1600.ItemAtP3o q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg vr Z ee Kt pa1 pa2 Yc ps
      L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd Bc Qa Qb Qc)
    (hl : LoopAt q h Kc Ex o ed) (ho : OrdAt q (e1 + D2 * T) R F Pv d1 d2 dc d3 d4 Nn j0)
    (hj : JStepAt q j0 k R R2 Jv Jn ed Nn j1 jc jo j3 j4 j5 j6)
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hKT : 3 * T + 1 <= Kc)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hKS : Nat.beq Kc S = false) (hKt : Nat.beq Kc t = false) (hKu : Nat.beq Kc u = false) (hKM : Nat.beq Kc M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hKR : Kc < R \/ R + 92 <= Kc) (hWS : WS < R \/ R + 92 <= WS) (hSS : SS < R \/ R + 92 <= SS)
    (hFT : 3 * T + 1 <= F) (hPT : 3 * T + 1 <= Pv) (hFR : F < R \/ R + 92 <= F) (hPR : Pv < R \/ R + 92 <= Pv)
    (hPF : Nat.beq Pv F = false) (hFS : Nat.beq F S = false) (hFt : Nat.beq F t = false) (hFu : Nat.beq F u = false)
    (hFM : Nat.beq F M = false) (hFK : Nat.beq F Kc = false) (hPS : Nat.beq Pv S = false) (hPt : Nat.beq Pv t = false)
    (hPu : Nat.beq Pv u = false) (hPM : Nat.beq Pv M = false) (hPK : Nat.beq Pv Kc = false)
    (hR2 : R + 92 <= R2) (hS2 : S < R2) (ht2 : t < R2) (hu2 : u < R2) (hM2 : M < R2) (hK2 : Kc < R2) (hF2 : F < R2)
    (hP2 : Pv < R2) (hvT : 3 * T + 1 <= Jv) (hnT : 3 * T + 1 <= Jn) (hvR : Jv < R \/ R + 92 <= Jv)
    (hnR : Jn < R \/ R + 92 <= Jn) (hv2 : Jv < R2 \/ R2 + 92 <= Jv) (hn2 : Jn < R2 \/ R2 + 92 <= Jn)
    (hvn : Nat.beq Jv Jn = false) (hvu : Nat.beq Jv u = false) (hnu : Nat.beq Jn u = false)
    (hvS : Nat.beq Jv S = false) (hnS : Nat.beq Jn S = false) (hvt : Nat.beq Jv t = false) (hnt : Nat.beq Jn t = false)
    (hvM : Nat.beq Jv M = false) (hnM : Nat.beq Jn M = false) (hvK : Nat.beq Jv Kc = false) (hnK : Nat.beq Jn Kc = false)
    (hvF : Nat.beq Jv F = false) (hnF : Nat.beq Jn F = false) (hvP : Nat.beq Jv Pv = false) (hnP : Nat.beq Jn Pv = false)
    (qv : 3 * T + 1 <= vr) (qvR : vr < R \/ R + 92 <= vr) (qSv : Nat.beq S vr = false) (qtv : Nat.beq t vr = false)
    (quv : Nat.beq u vr = false) (qvM : Nat.beq vr M = false) (qK : R2 + 92 <= Kt) (quK : u < Kt) (qvK : vr < Kt)
    (qMK : M < Kt) (qvKc : Nat.beq vr Kc = false) (qKcK : Kc < Kt) (qvF : Nat.beq vr F = false) (qvP : Nat.beq vr Pv = false)
    (qvJv : Nat.beq vr Jv = false) (qvJn : Nat.beq vr Jn = false) (qvR2 : vr < R2 \/ R2 + 92 <= vr) (qFK : F < Kt)
    (qPK : Pv < Kt) (qJvK : Jv < Kt) (qJnK : Jn < Kt)
    (qL : R2 + 92 <= L0) (quL : u < L0) (qKcL : Kc < L0) (qFL : F < L0) (qPL : Pv < L0) (qJvL : Jv < L0)
    (qJnL : Jn < L0) (qLK : L0 + 11 <= Kt)
    (hRB : R + 92 <= Bc) (huB : u < Bc \/ Bc + 26 <= u) (hMB : M < Bc \/ Bc + 26 <= M)
    (hBo : forall i, Bc <= i -> i < Bc + 26 -> Nat.beq i Kc = false /\ Nat.beq i F = false /\ Nat.beq i Pv = false /\
      (i < R2 \/ R2 + 92 <= i) /\ Nat.beq i Jv = false /\ Nat.beq i Jn = false)
    (W m s Q0 PJ nJ : Nat) (hs : forall i, i + 1 < nJ -> binV (jE xs k PJ W i) < binV (jE xs k PJ W (i + 1)))
    (x : Nat -> List Bool)
    (hz : forall c, c < 92 -> Nat.beq c 16 = false -> x (R + c) = []) (x16 : binV (x (R + 16)) = Q0)
    (hji : JI xs k R2 W Jv Jn x PJ nJ 0) (xW : x WS = onesL W) (xS : x SS = onesL s) (xK : x Kc = [])
    (xM : x M = onesL m) (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = []) (xF : x F = []) (hxv : x vr = [])
    (x0 : forall c, 1 <= c -> c <= 11 -> x (Kt + c) = []) (xL : forall c, 1 <= c -> c <= 10 -> x (L0 + c) = [])
    (hBx : forall i, Bc <= i -> i < Bc + 26 -> x i = [])
    (hG : forall i, i < binV (fN xs k Q0 W 0) ->
      GoodItem xs k W T C0 C1 Ps (cf (Q0 + 1 * W + i * itemL W T)) (Q0 + 1 * W + i * itemL W T)) 
    (Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx B : Nat)
    (cb : Nat -> Nat) (cD : Nat -> Nat) (cps : Nat -> List Bool) (cL : Nat -> Nat -> Nat) (cm : Nat) (cA : Nat -> Nat)
    (cp : CovPreAt q Ex k Rc R4 R5 R6 WS2 RS WC QB Qs Cnt cb)
    (cl : CovLoopAt q (cb 11) k Rc R4 R5 R6 PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx cD cps cL cm cA)
    (h4 : Rc + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6)
    (cWS : WS2 < Rc) (cRS : RS < Rc) (cWC : WC < Rc) (cQB : QB < Rc)
    (cPJ : PJs < Rc) (cnJ : nJs < Rc) (cQ : Qs < Rc) (cC : Cnt < Rc)
    (dQC : Nat.beq Qs Cnt = false) (dQW : Nat.beq Qs WS2 = false) (dQR : Nat.beq Qs RS = false)
    (dQV : Nat.beq Qs WC = false) (dQP : Nat.beq Qs PJs = false)
    (dQn : Nat.beq Qs nJs = false) (dCW : Nat.beq Cnt WS2 = false) (dCR : Nat.beq Cnt RS = false)
    (dCV : Nat.beq Cnt WC = false) (dCP : Nat.beq Cnt PJs = false)
    (dCn : Nat.beq Cnt nJs = false)
    (hBR : R + 92 <= B) (hB2 : R2 + 92 <= B) (hBT : 3 * T + 1 <= B) (hBu : u < B) (hBK : Kc < B) (hBF : F < B)
    (hBP : Pv < B) (hBv : Jv < B) (hBn : Jn < B)
    (bWS : B <= WS2) (bRS : B <= RS) (bWC : B <= WC) (bQB : B <= QB) (bPJ : B <= PJs) (bnJ : B <= nJs) (bQ : B <= Qs)
    (bC : B <= Cnt) (bRc : B <= Rc)
    (rI Wc nJ2 : Nat) (cpj qb : List Bool)
    (zc : forall c, c < 92 -> x (Rc + c) = []) (z4 : forall c, c < 92 -> x (R4 + c) = [])
    (z5 : forall c, c < 92 -> x (R5 + c) = []) (z6 : forall c, c < 92 -> x (R6 + c) = [])
    (xW2 : x WS2 = onesL W) (xR : x RS = onesL rI) (xV : x WC = onesL Wc) (xB : x QB = qb) (hqb : binV qb = Q0)
    (xPJ : x PJs = cpj) (xnJ : x nJs = onesL nJ2) (xQ : x Qs = []) (xC : x Cnt = [])
    (a1_2 a2_2 a3_2 a4_2 e0_2 : Nat) (ob_2 : Nat -> Nat) (Nn_2 wB_2 E_2 e1_2 D2_2 : Nat)
    (Z_2 ee_2 pa1_2 pa2_2 Yc_2 : Nat) (ps_2 : List Bool) (pd0_2 po1_2 qa1_2 qa2_2 qY1_2 qY2_2 qY3_2 lo_2 : Nat)
    (psPd_2 : List Bool) (C0_2 C1_2 Ps_2 K0_2 P1_2 P2_2 Hh_2 psO_2 psG_2 : Nat -> List Bool) (Pg_2 : List IIns)
    (cfg_2 : Cfg)
    (he_2 : Found.Pnp1601.ItemAtSo q Ex2 k R M u a1_2 a2_2 a3_2 a4_2 e0_2 ob_2 T Nn_2 S t wB_2 E_2 e1_2 D2_2 C0_2 C1_2 Ps_2 K0_2 P1_2 P2_2 Hh_2 psO_2 psG_2 Pg_2 vr Z_2 ee_2 Kt pa1_2 pa2_2 Yc_2 ps_2
      L0 pd0_2 po1_2 qa1_2 qa2_2 qY1_2 qY2_2 qY3_2 lo_2 psPd_2 Bc Qa Qb Qc)
    (hok_2 : forall n ins, inthI Pg_2 n = some ins -> SOk T ins) (hR_2 : 3 * T + 1 <= R) (hS_2 : 3 * T + 1 <= S)
    (ht_2 : 3 * T + 1 <= t) (hu_2 : 3 * T + 1 <= u) (hMT_2 : 3 * T + 1 <= M) (hSt_2 : Nat.beq S t = false)
    (hSu_2 : Nat.beq S u = false) (htu_2 : Nat.beq t u = false) (hSM_2 : Nat.beq S M = false)
    (htM_2 : Nat.beq t M = false) (huM_2 : Nat.beq u M = false) (hSR_2 : S < R \/ R + 92 <= S)
    (htR_2 : t < R \/ R + 92 <= t) (huR_2 : u < R \/ R + 92 <= u) (hMR_2 : M < R \/ R + 92 <= M)
    (hv_2 : 3 * T + 1 <= vr) (hvR_2 : vr < R \/ R + 92 <= vr) (hSv_2 : Nat.beq S vr = false)
    (htv_2 : Nat.beq t vr = false) (huv_2 : Nat.beq u vr = false) (hvM_2 : Nat.beq vr M = false) (hK_2 : R + 92 <= Kt)
    (huK_2 : u < Kt) (hvK_2 : vr < Kt) (hMK_2 : M < Kt) (hL0_2 : R + 92 <= L0) (huL_2 : u < L0)
    (hLK_2 : L0 + 11 <= Kt)
    (hreg_2 : forall r, r < T -> cfg_2.regs r = decN xs k (itemP (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W + 8 * W * r) W (C0_2 r) (C1_2 r) (Ps_2 r) (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0))
    (hpc_2 : cfg_2.pc = binV (fN xs k ((Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) + 1 * W) W 0))
    (hRB_2 : R + 92 <= Bc) (huB_2 : u < Bc \/ Bc + 26 <= u) (hMB_2 : M < Bc \/ Bc + 26 <= M) (DS_2 : Nat)
    (psS0_2 psS1_2 psS2_2 psS3_2 : Nat -> List Bool) (KS_2 : Nat)
    (heS_2 : Found.Pnp1543.SkAllAt q (e1_2 + D2_2 * T) DS_2 k (R + 24) Nn_2 KS_2 psS0_2 psS1_2 psS2_2 psS3_2)
    (qpR : forall c, c < 92 -> ((R + c < Rc /\ Nat.beq (R + c) Cnt = false /\ Nat.beq (R + c) Qs = false) \/ R6 + 92 <= R + c))
    (qpM : ((M < Rc /\ Nat.beq (M) Cnt = false /\ Nat.beq (M) Qs = false) \/ R6 + 92 <= M))
    (qpE : forall i, i < T -> ((i < Rc /\ Nat.beq (i) Cnt = false /\ Nat.beq (i) Qs = false) \/ R6 + 92 <= i) /\ ((Ab T i < Rc /\ Nat.beq (Ab T i) Cnt = false /\ Nat.beq (Ab T i) Qs = false) \/ R6 + 92 <= Ab T i) /\ ((Be T i < Rc /\ Nat.beq (Be T i) Cnt = false /\ Nat.beq (Be T i) Qs = false) \/ R6 + 92 <= Be T i))
    (qpT : ((T < Rc /\ Nat.beq (T) Cnt = false /\ Nat.beq (T) Qs = false) \/ R6 + 92 <= T))
    (qpS : ((S < Rc /\ Nat.beq (S) Cnt = false /\ Nat.beq (S) Qs = false) \/ R6 + 92 <= S))
    (qpt : ((t < Rc /\ Nat.beq (t) Cnt = false /\ Nat.beq (t) Qs = false) \/ R6 + 92 <= t))
    (qpu : ((u < Rc /\ Nat.beq (u) Cnt = false /\ Nat.beq (u) Qs = false) \/ R6 + 92 <= u))
    (qpv : ((vr < Rc /\ Nat.beq (vr) Cnt = false /\ Nat.beq (vr) Qs = false) \/ R6 + 92 <= vr))
    (qpK : forall c, 1 <= c -> c <= 11 -> ((Kt + c < Rc /\ Nat.beq (Kt + c) Cnt = false /\ Nat.beq (Kt + c) Qs = false) \/ R6 + 92 <= Kt + c))
    (qpL : forall c, 1 <= c -> c <= 10 -> ((L0 + c < Rc /\ Nat.beq (L0 + c) Cnt = false /\ Nat.beq (L0 + c) Qs = false) \/ R6 + 92 <= L0 + c))
    (qpB : forall i, Bc <= i -> i < Bc + 26 -> ((i < Rc /\ Nat.beq (i) Cnt = false /\ Nat.beq (i) Qs = false) \/ R6 + 92 <= i)) :
    Exists fun N => Exists fun z =>
      ((((Exists fun N1 => Exists fun y1 => IRuns xs q N1 o0 x Ex y1 /\
        (forall i, i < binV (fN xs k Q0 W 0) ->
          allA xs k s W (fN xs k (Q0 + 1 * W + i * itemL W T) W 0) (itemP (Q0 + 1 * W + i * itemL W T) W)
            C0 C1 Ps K0 P1 P2 Hh T = true /\
          mnL (irunW m xs Pg b (cf (Q0 + 1 * W + i * itemL W T))).pc Pg.length =
            binV (rdL xs k (binV (rA ps (fN xs k (Q0 + 1 * W + i * itemL W T) W 0))) W []) /\
          binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * W + i * itemL W T) W 0))) W []) + 1 /\
          (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * W + i * itemL W T) W 0))) W []).length = W /\
          (cf (Q0 + 1 * W + i * itemL W T)).pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k (Q0 + 1 * W + i * itemL W T) W 0))) W []))) W []) /\
          (cf (Q0 + 1 * W + i * itemL W T)).pc <= Pg.length /\
          (forall r, r < T -> okOC xs k (oC (itemP (Q0 + 1 * W + i * itemL W T) W + 8 * W * T) W r) W W (psO r) (psG r)
            (fN xs k (Q0 + 1 * W + i * itemL W T) W 0) ((irunW m xs Pg b (cf (Q0 + 1 * W + i * itemL W T))).regs r) = true) /\
          forall r, r < T -> Found.Pnp1596.coRd xs k s W W (itemP (Q0 + 1 * W + i * itemL W T) W + 8 * W * T) Qa Qb Qc
            (fN xs k (Q0 + 1 * W + i * itemL W T) W 0) r = true) /\
        OSt R W y1 (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) /\ y1 Kc = [] /\
        (forall i, i + 1 < binV (fN xs k Q0 W 0) -> binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0) <
          binV (fN xs k (Q0 + 1 * W + (i + 1) * itemL W T) W 0)) /\
        (forall i, i < binV (fN xs k Q0 W 0) -> forall e, e < nJ ->
          binV (jE xs k PJ W e) ≠ binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0)) /\
        (forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          Nat.beq i F = false -> Nat.beq i Pv = false -> (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jv = false ->
          Nat.beq i Jn = false -> y1 i = x i) /\ Found.Pnp1620.Rdy R W s M m T S b t u vr Kt L0 Bc y1)) /\ Exists fun qs => binV qs = Q0 + 1 * W /\
          forall i, i < binV (fN xs k Q0 W 0) ->
            ItemOK xs k W rI Wc nJ2 (binV (fN xs k Q0 W 0)) cm cpj qs cps (ent xs k (Q0 + 1 * W) W rI i)) /\
        (Exists fun y => (Found.Pnp1620.Rdy R W s M m T S b t u vr Kt L0 Bc y /\ OSt R W y (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T)) /\
          Exists fun N2 => Exists fun w => (allA xs k s W (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0) (itemP (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W) C0_2 C1_2 Ps_2 K0_2 P1_2 P2_2 Hh_2 T = true /\
        mnL (irunW m xs Pg_2 b cfg_2).pc Pg_2.length = binV (rdL xs k (binV (rA ps_2 (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0))) W []) /\
        binV (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0) = binV (rdL xs k (binV (rA psPd_2 (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0))) W []) + 1 /\
        (rdL xs k (binV (rA psPd_2 (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0))) W []).length = W /\
        cfg_2.pc = binV (rdL xs k (binV (rA ps_2 (rdL xs k (binV (rA psPd_2 (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0))) W []))) W []) /\
        cfg_2.pc <= Pg_2.length /\
        (forall r, r < T -> okOS xs k (oC (itemP (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W + 8 * W * T) W r) W W (psO_2 r) (psG_2 r) (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0)
            ((irunW m xs Pg_2 b cfg_2).regs r) = true /\ w r = [] /\ w (Ab T r) = [] /\ w (Be T r) = []) /\
        w T = [] /\ w u = [] /\ WReady R W s (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0) w /\ OSt R W w (oC (itemP (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W + 8 * W * T) W T) /\
        w (R + 23) = fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0 /\
        (forall r, r < T -> Found.Pnp1596.coRd xs k s W W (itemP (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W + 8 * W * T) Qa Qb Qc (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0) r = true) /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> w i = y i) /\ IRuns xs q N2 Ex2 y (e1_2 + D2_2 * T + DS_2 * KS_2) z /\
        (forall r, r < KS_2 -> Found.Pnp1543.SkEq xs k s W (psS0_2 r) (psS1_2 r) (psS2_2 r) (psS3_2 r) (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0)) /\
        WReady R W s (fN xs k (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) W 0) z /\ forall i, i < R + 24 \/ R + 24 + 23 <= i -> z i = w i) /\
        IRuns xs q N o0 x (e1_2 + D2_2 * T + DS_2 * KS_2) z) \/
      IRuns xs q N o0 x Nn_2 z \/
      (IRuns xs q N o0 x Nn z /\ Found.Pnp1642.VWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Qa Qb Qc Pg cf PJ nJ
        (Q0 + 1 * W) (binV (fN xs k Q0 W 0))) \/
      (IRuns xs q N o0 x Nn2 z /\ Exists fun qs => binV qs = Q0 + 1 * W /\ Exists fun i => i < binV (fN xs k Q0 W 0) /\
        Found.Pnp1646.CWhy xs k W rI Wc nJ2 (binV (fN xs k Q0 W 0)) cm cpj qs cps (Found.Pnp1454.ent xs k (Q0 + 1 * W) W rI i)) := by
  have H1 := Found.Pnp1649.c1_runRD xs q o0 WS SS b1 b2 b3 b4 b5 hp0 h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee Kt pa1 pa2 Yc ps L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd C0 C1 Ps K0 P1 P2 Hh psO psG Pg cf hp hpush hh Bc Qa Qb Qc he hl ho hj hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR hMR hKR hWS hSS hFT hPT hFR hPR hPF hFS hFt hFu hFM hFK hPS hPt hPu hPM hPK hR2 hS2 ht2 hu2 hM2 hK2 hF2 hP2 hvT hnT hvR hnR hv2 hn2 hvn hvu hnu hvS hnS hvt hnt hvM hnM hvK hnK hvF hnF hvP hnP qv qvR qSv qtv quv qvM qK quK qvK qMK qvKc qKcK qvF qvP qvJv qvJn qvR2 qFK qPK qJvK qJnK qL quL qKcL qFL qPL qJvL qJnL qLK hRB huB hMB hBo W m s Q0 PJ nJ hs x hz x16 hji xW xS xK xM hE hT hxS hxt hxu xF hxv x0 xL hBx hG Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx B cb cD cps cL cm cA cp cl h4 h5 h6 cWS cRS cWC cQB cPJ cnJ cQ cC dQC dQW dQR dQV dQP dQn dCW dCR dCV dCP dCn hBR hB2 hBT hBu hBK hBF hBP hBv hBn bWS bRS bWC bQB bPJ bnJ bQ bC bRc rI Wc nJ2 cpj qb zc z4 z5 z6 xW2 xR xV xB hqb xPJ xnJ xQ xC
  have H2 := c1_preF xs q o0 Ex Ex2 Rc R6 Cnt Qs R W s M m T S b t u vr Kt L0 Bc
    (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) x _ _ (fun NN yy =>
      (IRuns xs q NN o0 x Nn yy /\ Found.Pnp1642.VWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Qa Qb Qc Pg cf PJ nJ
        (Q0 + 1 * W) (binV (fN xs k Q0 W 0))) \/
      (IRuns xs q NN o0 x Nn2 yy /\ Exists fun qs => binV qs = Q0 + 1 * W /\ Exists fun i => i < binV (fN xs k Q0 W 0) /\
        Found.Pnp1646.CWhy xs k W rI Wc nJ2 (binV (fN xs k Q0 W 0)) cm cpj qs cps (Found.Pnp1454.ent xs k (Q0 + 1 * W) W rI i))) _ (fun _ g => g.2.2.2.2) qpR qpM qpE qpT qpS qpt qpu qpv qpK qpL qpB H1
  obtain ⟨N1, y, r1⟩ := H2
  cases r1 with
  | inr F => exact ⟨N1, y, Or.inr (Or.inr F)⟩
  | inl P =>
    obtain ⟨A, R1, rd, os⟩ := P
    obtain ⟨N2, z, r2⟩ := Found.Pnp1625.c2_rdy xs q Ex2 k R M u a1_2 a2_2 a3_2 a4_2 e0_2 ob_2 T Nn_2 S t wB_2 E_2 e1_2 D2_2 b vr Z_2 ee_2 Kt pa1_2 pa2_2 Yc_2 ps_2 L0 pd0_2 po1_2 qa1_2 qa2_2 qY1_2 qY2_2 qY3_2 lo_2 psPd_2 C0_2 C1_2 Ps_2 K0_2 P1_2 P2_2 Hh_2 psO_2 psG_2 Pg_2 cfg_2 Bc Qa Qb Qc he_2 hok_2 hR_2 hS_2 ht_2 hu_2 hMT_2 hSt_2 hSu_2 htu_2 hSM_2 htM_2 huM_2 hSR_2 htR_2 huR_2 hMR_2 hv_2 hvR_2 hSv_2 htv_2 huv_2 hvM_2 hK_2 huK_2 hvK_2 hMK_2 hL0_2 huL_2 hLK_2 W m s (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) y os hreg_2 hpc_2 hRB_2 huB_2 hMB_2 DS_2 psS0_2 psS1_2 psS2_2 psS3_2 KS_2 heS_2 rd
    cases r2 with
    | inr F2 => exact ⟨N1 + N2, z, Or.inr (Or.inl (iruns_seq xs q N1 N2 o0 Ex2 Nn_2 x y z R1 F2))⟩
    | inl P2 =>
      obtain ⟨w, bw⟩ := P2
      exact ⟨N1 + N2, z, Or.inl ⟨A, ⟨y, ⟨rd, os⟩, N2, w, bw⟩, iruns_seq xs q N1 N2 o0 Ex2 _ x y z R1 bw.2.1⟩⟩

end Found.Pnp1734

#print axioms Found.Pnp1734.c1_preF
#print axioms Found.Pnp1734.c12_runD
