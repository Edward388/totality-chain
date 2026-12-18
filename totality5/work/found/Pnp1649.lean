/-
  T330 piece 1649. found/Pnp1649 -- check (C1) as a decision (route (a)-2, PNP_MAP note 91 progress
  291, completeness step D10): c1_runRD is c1_runR (Pnp1622) with valsJ_runRD (Pnp1642) and cov_passD
  (Pnp1648), so each of its two reject exits also says why: the value pass exit Nn comes with VWhy, the
  cover pass exit Nn2 comes with an entry of the item list having the cover reason CWhy.

  c1_runRD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1622
import found.Pnp1619
import found.Pnp1621
import found.Pnp1642
import found.Pnp1648

namespace Found.Pnp1649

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

/-- Check (C1) as one run with the start pc and the end pc checked. -/
theorem c1_runRD (xs : List (List Bool)) (q : List IIns) (o0 WS SS b1 b2 b3 b4 b5 hp0 : Nat) (h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn : Nat)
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
    (xPJ : x PJs = cpj) (xnJ : x nJs = onesL nJ2) (xQ : x Qs = []) (xC : x Cnt = []):
    Exists fun N => Exists fun y =>
      ((Exists fun N1 => Exists fun y1 => ((forall z, z < Rc -> Nat.beq z Cnt = false -> Nat.beq z Qs = false -> y z = y1 z) /\
        (forall z, R6 + 92 <= z -> y z = y1 z)) /\ IRuns xs q N1 o0 x Ex y1 /\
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
          Nat.beq i Jn = false -> y1 i = x i) /\ Found.Pnp1620.Rdy R W s M m T S b t u vr Kt L0 Bc y1) /\
        IRuns xs q N o0 x Ex2 y /\ Exists fun qs => binV qs = Q0 + 1 * W /\
          forall i, i < binV (fN xs k Q0 W 0) ->
            ItemOK xs k W rI Wc nJ2 (binV (fN xs k Q0 W 0)) cm cpj qs cps (ent xs k (Q0 + 1 * W) W rI i)) \/
      (IRuns xs q N o0 x Nn y /\ Found.Pnp1642.VWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Qa Qb Qc Pg cf PJ nJ
        (Q0 + 1 * W) (binV (fN xs k Q0 W 0))) \/
      (IRuns xs q N o0 x Nn2 y /\ Exists fun qs => binV qs = Q0 + 1 * W /\ Exists fun i => i < binV (fN xs k Q0 W 0) /\
        Found.Pnp1646.CWhy xs k W rI Wc nJ2 (binV (fN xs k Q0 W 0)) cm cpj qs cps (Found.Pnp1454.ent xs k (Q0 + 1 * W) W rI i)) := by
  obtain ⟨N1, y1, r1⟩ := Found.Pnp1642.valsJ_runRD xs q o0 WS SS b1 b2 b3 b4 b5 hp0 h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn
    o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee Kt pa1 pa2 Yc ps L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd C0 C1 Ps K0 P1 P2 Hh psO psG Pg cf hp hpush hh Bc Qa Qb Qc he hl ho hj hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR hMR hKR hWS hSS hFT hPT hFR hPR hPF hFS hFt hFu hFM hFK hPS hPt hPu hPM hPK hR2 hS2 ht2 hu2 hM2 hK2 hF2 hP2 hvT hnT hvR hnR hv2 hn2 hvn hvu hnu hvS hnS hvt hnt hvM hnM hvK hnK hvF hnF hvP hnP qv qvR qSv qtv quv qvM qK quK qvK qMK qvKc qKcK qvF qvP qvJv qvJn qvR2 qFK qPK qJvK qJnK qL quL qKcL qFL qPL qJvL qJnL qLK hRB huB hMB hBo W m s Q0 PJ nJ hs x hz x16 hji xW xS xK xM hE hT hxS hxt hxu xF hxv x0 xL hBx hG
  cases r1 with
  | inr F1 => exact ⟨N1, y1, Or.inr (Or.inl F1)⟩
  | inl A1 =>
    have fr := A1.2.2.2.2.2.2.1
    have up : forall z, B <= z -> y1 z = x z := fun z hz =>
      fr z (Or.inr (Nat.le_trans hBR hz)) (Nat.le_trans hBT hz) (nb_gt _ _ (Nat.lt_of_lt_of_le hBu hz))
        (nb_gt _ _ (Nat.lt_of_lt_of_le hBK hz)) (nb_gt _ _ (Nat.lt_of_lt_of_le hBF hz)) (nb_gt _ _ (Nat.lt_of_lt_of_le hBP hz))
        (Or.inr (Nat.le_trans hB2 hz)) (nb_gt _ _ (Nat.lt_of_lt_of_le hBv hz)) (nb_gt _ _ (Nat.lt_of_lt_of_le hBn hz))
    have bR4 : B <= R4 := Nat.le_trans bRc (Nat.le_trans (Nat.le_add_right Rc 92) h4)
    have bR5 : B <= R5 := Nat.le_trans bR4 (Nat.le_trans (Nat.le_add_right R4 92) h5)
    have bR6 : B <= R6 := Nat.le_trans bR5 (Nat.le_trans (Nat.le_add_right R5 92) h6)
    obtain ⟨N2, y2, r2⟩ := Found.Pnp1648.cov_passD xs q Ex k Rc R4 R5 R6 WS2 RS WC QB PJs nJs Qs Cnt Ex2 Nn2 ca1 ca2 cnx cb cD cps cL cm cA
      cp cl h4 h5 h6 cWS cRS cWC cQB cPJ cnJ cQ cC dQC dQW dQR dQV dQP dQn dCW dCR dCV dCP dCn W rI Wc nJ2 Q0 cpj qb y1
      (fun c hc => (up _ (Nat.le_trans bRc (Nat.le_add_right Rc c))).trans (zc c hc))
      (fun c hc => (up _ (Nat.le_trans bR4 (Nat.le_add_right R4 c))).trans (z4 c hc))
      (fun c hc => (up _ (Nat.le_trans bR5 (Nat.le_add_right R5 c))).trans (z5 c hc))
      (fun c hc => (up _ (Nat.le_trans bR6 (Nat.le_add_right R6 c))).trans (z6 c hc))
      ((up _ bWS).trans xW2) ((up _ bRS).trans xR) ((up _ bWC).trans xV) ((up _ bQB).trans xB) hqb
      ((up _ bPJ).trans xPJ) ((up _ bnJ).trans xnJ) ((up _ bQ).trans xQ) ((up _ bC).trans xC)
    cases r2 with
    | inr F2 => exact ⟨_, y2, Or.inr (Or.inr ⟨iruns_seq xs q N1 N2 _ _ _ _ _ _ A1.1 F2.1, F2.2⟩)⟩
    | inl A2 =>
      obtain ⟨R2r, ok, fl, fh⟩ := A2
      exact ⟨_, y2, Or.inl ⟨⟨N1, y1, ⟨fl, fh⟩, A1⟩, iruns_seq xs q N1 N2 _ _ _ _ _ _ A1.1 R2r, ok⟩⟩

end Found.Pnp1649

#print axioms Found.Pnp1649.c1_runRD
