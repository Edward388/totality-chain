/-
  T330 piece 1642. found/Pnp1642 -- the value pass of the J items as a decision (route (a)-2, PNP_MAP
  note 91 progress 284, completeness step D8): VWhy is the reject reason of the value pass over n items
  from Q: some item has its item reason (IWhy, Pnp1641) or a J entry equal to its node, or some item is
  not above the one before it. valsJ_runRD is valsJ_runR (Pnp1621) with loopJ_runRD (Pnp1641); the
  first-item flag is pushed before the loop, so the order reason of the first item cannot occur.

  VWhy, valsJ_runRD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1621
import found.Pnp1604
import found.Pnp1620
import found.Pnp1641

namespace Found.Pnp1642

set_option autoImplicit false

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (Ab Be mnL)
open Found.Pnp1305 (SOk nb_lt nb_gt)
open Found.Pnp1341 (below2)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1363 (hi3)
open Found.Pnp1430 (fN)
open Found.Pnp1431 (allA)
open Found.Pnp1434 (OSt)
open Found.Pnp1437 (itemP)
open Found.Pnp1438 (itemL LoopAt GoodItem ost_tr wr_tr)
open Found.Pnp1440 (PreAt)
open Found.Pnp1451 (pre_runQ)
open Found.Pnp1443 (OrdAt)
open Found.Pnp1446 (jE)
open Found.Pnp1447 (JStepAt)
open Found.Pnp1449 (JI)
open Found.Pnp1450 (ji_tr)
open Found.Pnp1523 (ItemAtP3)
open Found.Pnp1524 (loopJ_runP3)

/-- The reject reason of the value pass over n items from Q. -/
def VWhy (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (PJ nJ : Nat) (Q : Nat) (n : Nat) : Prop :=
  (Exists fun i => i < n /\ (Found.Pnp1641.IWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T) (cf (Q + i * itemL W T)) \/
    Exists fun e => e < nJ /\ binV (jE xs k PJ W e) = binV (fN xs k (Q + i * itemL W T) W 0))) \/
  (Exists fun i => i + 1 < n /\ binV (fN xs k (Q + (i + 1) * itemL W T) W 0) <= binV (fN xs k (Q + i * itemL W T) W 0))

/-- The value part of check (A) with the start pc and the end pc checked. -/
theorem valsJ_runRD (xs : List (List Bool)) (q : List IIns) (o0 WS SS b1 b2 b3 b4 b5 hp0 : Nat) (h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn : Nat)
    (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (vr Z ee Kt pa1 pa2 Yc : Nat) (ps : List Bool)
    (L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo : Nat) (psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (hp : PreAt q o0 k R WS SS Kc b1 b2 b3 b4 b5 hp0) (hpush : inthI q hp0 = some (.base (.push F true)))
    (hh : hp0 + 1 = h)
    (B : Nat) (Qa Qb Qc : Nat -> List Bool)
    (he : Found.Pnp1600.ItemAtP3o q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg vr Z ee Kt pa1 pa2 Yc ps
      L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd B Qa Qb Qc)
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
    (hRB : R + 92 <= B) (huB : u < B \/ B + 26 <= u) (hMB : M < B \/ B + 26 <= M)
    (hBo : forall i, B <= i -> i < B + 26 -> Nat.beq i Kc = false /\ Nat.beq i F = false /\ Nat.beq i Pv = false /\
      (i < R2 \/ R2 + 92 <= i) /\ Nat.beq i Jv = false /\ Nat.beq i Jn = false)
    (W m s Q0 PJ nJ : Nat) (hs : forall i, i + 1 < nJ -> binV (jE xs k PJ W i) < binV (jE xs k PJ W (i + 1)))
    (x : Nat -> List Bool)
    (hz : forall c, c < 92 -> Nat.beq c 16 = false -> x (R + c) = []) (x16 : binV (x (R + 16)) = Q0)
    (hji : JI xs k R2 W Jv Jn x PJ nJ 0) (xW : x WS = onesL W) (xS : x SS = onesL s) (xK : x Kc = [])
    (xM : x M = onesL m) (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = []) (xF : x F = []) (hxv : x vr = [])
    (x0 : forall c, 1 <= c -> c <= 11 -> x (Kt + c) = []) (xL : forall c, 1 <= c -> c <= 10 -> x (L0 + c) = [])
    (hBx : forall i, B <= i -> i < B + 26 -> x i = [])
    (hG : forall i, i < binV (fN xs k Q0 W 0) ->
      GoodItem xs k W T C0 C1 Ps (cf (Q0 + 1 * W + i * itemL W T)) (Q0 + 1 * W + i * itemL W T)) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o0 x Ex y /\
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
        OSt R W y (Q0 + 1 * W + binV (fN xs k Q0 W 0) * itemL W T) /\ y Kc = [] /\
        (forall i, i + 1 < binV (fN xs k Q0 W 0) -> binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0) <
          binV (fN xs k (Q0 + 1 * W + (i + 1) * itemL W T) W 0)) /\
        (forall i, i < binV (fN xs k Q0 W 0) -> forall e, e < nJ ->
          binV (jE xs k PJ W e) ≠ binV (fN xs k (Q0 + 1 * W + i * itemL W T) W 0)) /\
        (forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          Nat.beq i F = false -> Nat.beq i Pv = false -> (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jv = false ->
          Nat.beq i Jn = false -> y i = x i) /\ Found.Pnp1620.Rdy R W s M m T S b t u vr Kt L0 B y) \/
      (IRuns xs q N o0 x Nn y /\ VWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Qa Qb Qc Pg cf PJ nJ (Q0 + 1 * W)
        (binV (fN xs k Q0 W 0))) := by
  obtain ⟨N1, y1, R1, os1, wr1, yK, k1⟩ := pre_runQ xs q o0 k R WS SS Kc b1 b2 b3 b4 b5 hp0 hp hWS hSS hKR W s Q0 x hz x16 xW xS xK
  have T3 : T < 3 * T + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq (by lib_nat)))
  have KP : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i Kc = false -> y1 i = x i := k1
  have Rp := Found.Pnp801.irun1_push xs q hp0 F true hpush y1
  rw [hh] at Rp
  have K : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i Kc = false -> Nat.beq i F = false ->
      upd y1 F (true :: y1 F) i = x i := fun i a b c => (upd_other y1 F i _ c).trans (KP i a b)
  have wa : forall c, c < 92 -> upd y1 F (true :: y1 F) (R + c) = y1 (R + c) := fun c hc => upd_other y1 F _ _ (by
    cases hFR with
    | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))
    | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v))
  have yF : upd y1 F (true :: y1 F) F = true :: [] := by
    rw [upd_same, KP F hFR hFK, xF]
  have nb2 : forall z, z < R2 -> forall c, Nat.beq (R2 + c) z = false := fun z hz c =>
    nb_gt _ _ (Nat.lt_of_lt_of_le hz (Nat.le_add_right R2 c))
  have R2o : forall c, R + 92 <= R2 + c := fun c => Nat.le_trans hR2 (Nat.le_add_right R2 c)
  have ji1 := ji_tr xs k R2 W Jv Jn x (upd y1 F (true :: y1 F)) PJ nJ 0 hji
    (fun c _ => K _ (Or.inr (R2o c)) (nb2 Kc hK2 c) (nb2 F hF2 c)) (K Jv hvR hvK hvF) (K Jn hnR hnK hnF)
  have qK' : R + 92 <= Kt := Nat.le_trans hR2 (Nat.le_trans (Nat.le_add_right R2 92) qK)
  have qL' : R + 92 <= L0 := Nat.le_trans hR2 (Nat.le_trans (Nat.le_add_right R2 92) qL)
  obtain ⟨N2, y2, r2⟩ := Found.Pnp1641.loopJ_runRD xs q h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn
    o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee Kt pa1 pa2 Yc ps L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd
    C0 C1 Ps K0 P1 P2 Hh psO psG Pg cf B Qa Qb Qc he hl ho hj hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR
    hMR hKR hFT hPT hFR hPR hPF hFS hFt hFu hFM hFK hPS hPt hPu hPM hPK hR2 hS2 ht2 hu2 hM2 hK2 hF2 hP2 hvT hnT hvR hnR
    hv2 hn2 hvn hvu hnu hvS hnS hvt hnt hvM hnM hvK hnK hvF hnF hvP hnP
    qv qvR qSv qtv quv qvM qK quK qvK qMK qvKc qKcK qvF qvP qvJv qvJn qvR2 qFK qPK qJvK qJnK qL quL qKcL qFL qPL qJvL qJnL qLK hRB huB hMB hBo W m s PJ nJ hs
    (binV (fN xs k Q0 W 0)) (Q0 + 1 * W) [] (upd y1 F (true :: y1 F)) 0 ((upd_other y1 F Kc _ (hcd' _ _ hFK)).trans yK)
    (ost_tr R W _ y1 _ wa os1) (wr_tr R W s [] y1 _ wa wr1) ((K M hMR (hcd' _ _ hKM) (hcd' _ _ hFM)).trans xM)
    (fun i hi => by
      obtain ⟨a, b', c⟩ := below2 T R i hi hR
      obtain ⟨k1', k2, k3⟩ := hi3 T Kc hKT i hi
      obtain ⟨f1, f2, f3⟩ := hi3 T F hFT i hi
      exact ⟨(K i (Or.inl a) (hcd' _ _ k1') (hcd' _ _ f1)).trans (hE i hi).1,
        (K _ (Or.inl b') (hcd' _ _ k2) (hcd' _ _ f2)).trans (hE i hi).2.1,
        (K _ (Or.inl c) (hcd' _ _ k3) (hcd' _ _ f3)).trans (hE i hi).2.2⟩)
    ((K T (Or.inl (Nat.lt_of_lt_of_le T3 hR)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hKT)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hFT))).trans hT)
    ((K S hSR (hcd' _ _ hKS) (hcd' _ _ hFS)).trans hxS) ((K t htR (hcd' _ _ hKt) (hcd' _ _ hFt)).trans hxt)
    ((K u huR (hcd' _ _ hKu) (hcd' _ _ hFu)).trans hxu) ((K vr qvR qvKc qvF).trans hxv)
    (fun c a b' => (K (Kt + c) (Or.inr (Nat.le_trans qK' (Nat.le_add_right Kt c))) (Found.Pnp1507.ln' Kc Kt c qKcK)
      (Found.Pnp1507.ln' F Kt c qFK)).trans (x0 c a b'))
    (fun c a b' => (K (L0 + c) (Or.inr (Nat.le_trans qL' (Nat.le_add_right L0 c))) (Found.Pnp1507.ln' Kc L0 c qKcL)
      (Found.Pnp1507.ln' F L0 c qFL)).trans (xL c a b'))
    (fun i h1 h2 => (K i (Or.inr (Nat.le_trans hRB h1)) (hBo i h1 h2).1 (hBo i h1 h2).2.1).trans (hBx i h1 h2))
    (Or.inr yF) hG
    ji1 (fun _ => Nat.zero_le _) (fun _ => rfl)
  have R1p := iruns_seq xs q N1 1 _ _ _ _ _ _ R1 Rp
  cases r2 with
  | inr Fl =>
    obtain ⟨FR, d⟩ := Fl
    refine ⟨_, y2, Or.inr ⟨iruns_seq xs q _ N2 _ _ _ _ _ _ R1p FR, ?_⟩⟩
    cases d with
    | inl d1 => exact Or.inl d1
    | inr d =>
      cases d with
      | inl d2 =>
        have hF := d2.2.1
        rw [yF] at hF
        exact nomatch hF
      | inr d3 => exact Or.inr d3
  | inl OK =>
    obtain ⟨R2r, I2, os2, yK2, _, ord2, _, nJ2, fr2, rd2⟩ := OK
    exact ⟨_, y2, Or.inl ⟨iruns_seq xs q _ N2 _ _ _ _ _ _ R1p R2r, I2, os2, yK2, ord2, nJ2,
      fun i a b' c d f g g1 g2 g3 => (fr2 i a b' c d f g g1 g2 g3).trans (K i a d f), rd2⟩⟩

end Found.Pnp1642

#print axioms Found.Pnp1642.valsJ_runRD
