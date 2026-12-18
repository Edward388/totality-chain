/-
  T330 piece 1641. found/Pnp1641 -- the item loop as a decision (route (a)-2, PNP_MAP note 91 progress
  283, completeness step D7): IWhy is the reject reason of one item check (item_runP3oD, Pnp1637) at
  position Q with configuration c; LoopWhy is the reject reason of the item loop over n items from Q:
  some item has its item reason or a J entry equal to its node, or the first item is not first and not
  above the previous node, or some item is not above the one before it. loopJ_runRD is loopJ_runR
  (Pnp1620) with item_runP3oD, ord_runD (Pnp1638) and jitemD (Pnp1640), so its reject branch also says
  LoopWhy.

  IWhy, LoopWhy, loopJ_runRD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1620
import found.Pnp1524
import found.Pnp1637
import found.Pnp1638
import found.Pnp1640
import found.Pnp1600

namespace Found.Pnp1641

set_option autoImplicit false

open Found.Pnp1620 (Rdy)

open Found.Pnp20 (Cfg upd upd_other upd_same)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp)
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
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (allA)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)
open Found.Pnp1437 (itemP)
open Found.Pnp1438 (itemL LoopAt GoodItem e_itemL e_step ost_tr wr_tr)
open Found.Pnp1443 (OrdAt ord_run)
open Found.Pnp1446 (jE)
open Found.Pnp1447 (JSt JStepAt)
open Found.Pnp1449 (JI jitem)
open Found.Pnp1450 (ji_tr)
open Found.Pnp1523 (ItemAtP3 item_runP3)


/-- The reject reason of one item check at position Q with configuration c (item_runP3oD). -/
def IWhy (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (Q : Nat) (c : Cfg) : Prop :=
  ((Found.Pnp1371.incB (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) (fN xs k Q W 0) = false \/ (Found.Pnp1371.incB (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []) (fN xs k Q W 0) = true /\ Found.Pnp1353.eqB (onesL (binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k Q W 0))) W []))) W []))) (onesL (binV (fN xs k (Q + 1 * W) W 0))) = false)) \/
  Pg.length < binV (fN xs k (Q + 1 * W) W 0) \/
  (allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = false \/ Found.Pnp1353.eqB (onesL (binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []))) (onesL (mnL (irunW m xs Pg b c).pc Pg.length)) = false \/
    Exists fun r => r < T /\ (Found.Pnp1596.coRd xs k s W W ((itemP Q W) + 8 * W * T) Q0 Q1 Cl (fN xs k Q W 0) r = false \/ okOC xs k (oC ((itemP Q W) + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0) ((irunW m xs Pg b c).regs r) = false)))

/-- The reject reason of the item loop over n items from Q in state x. -/
def LoopWhy (xs : List (List Bool)) (k s W T m b : Nat) (ps psPd : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (PJ nJ F Pv : Nat) (Q : Nat) (x : Nat -> List Bool) (n : Nat) : Prop :=
  (Exists fun i => i < n /\ (IWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg (Q + i * itemL W T) (cf (Q + i * itemL W T)) \/
    Exists fun e => e < nJ /\ binV (jE xs k PJ W e) = binV (fN xs k (Q + i * itemL W T) W 0))) \/
  (0 < n /\ x F = [] /\ binV (fN xs k Q W 0) <= binV (x Pv)) \/
  (Exists fun i => i + 1 < n /\ binV (fN xs k (Q + (i + 1) * itemL W T) W 0) <= binV (fN xs k (Q + i * itemL W T) W 0))

/-- The item loop with the order check, the J scan, the start pc and the end pc checked. -/
theorem loopJ_runRD (xs : List (List Bool)) (q : List IIns) (h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn : Nat) (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (vr Z ee K pa1 pa2 Yc : Nat) (ps : List Bool)
    (L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo : Nat) (psPd : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (B : Nat) (Q0 Q1 Cl : Nat -> List Bool)
    (he : Found.Pnp1600.ItemAtP3o q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg vr Z ee K pa1 pa2 Yc ps
      L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd B Q0 Q1 Cl)
    (hl : LoopAt q h Kc Ex o ed) (ho : OrdAt q (e1 + D2 * T) R F Pv d1 d2 dc d3 d4 Nn j0)
    (hj : JStepAt q j0 k R R2 Jv Jn ed Nn j1 jc jo j3 j4 j5 j6)
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hKT : 3 * T + 1 <= Kc)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hKS : Nat.beq Kc S = false) (hKt : Nat.beq Kc t = false) (hKu : Nat.beq Kc u = false) (hKM : Nat.beq Kc M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hKR : Kc < R \/ R + 92 <= Kc)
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
    (quv : Nat.beq u vr = false) (qvM : Nat.beq vr M = false) (qK : R2 + 92 <= K) (quK : u < K) (qvK : vr < K)
    (qMK : M < K) (qvKc : Nat.beq vr Kc = false) (qKcK : Kc < K) (qvF : Nat.beq vr F = false) (qvP : Nat.beq vr Pv = false)
    (qvJv : Nat.beq vr Jv = false) (qvJn : Nat.beq vr Jn = false) (qvR2 : vr < R2 \/ R2 + 92 <= vr) (qFK : F < K)
    (qPK : Pv < K) (qJvK : Jv < K) (qJnK : Jn < K)
    (qL : R2 + 92 <= L0) (quL : u < L0) (qKcL : Kc < L0) (qFL : F < L0) (qPL : Pv < L0) (qJvL : Jv < L0)
    (qJnL : Jn < L0) (qLK : L0 + 11 <= K)
    (hRB : R + 92 <= B) (huB : u < B \/ B + 26 <= u) (hMB : M < B \/ B + 26 <= M)
    (hBo : forall i, B <= i -> i < B + 26 -> Nat.beq i Kc = false /\ Nat.beq i F = false /\ Nat.beq i Pv = false /\
      (i < R2 \/ R2 + 92 <= i) /\ Nat.beq i Jv = false /\ Nat.beq i Jn = false)
    (W m s PJ nJ : Nat) (hs : forall i, i + 1 < nJ -> binV (jE xs k PJ W i) < binV (jE xs k PJ W (i + 1))) :
    forall (n Q : Nat) (jv0 : List Bool) (x : Nat -> List Bool) (lb : Nat), x Kc = onesL n ->
    OSt R W x Q -> WReady R W s jv0 x -> x M = onesL m ->
    (forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = []) ->
    x T = [] -> x S = onesL b -> x t = [] -> x u = [] -> x vr = [] -> (forall c, 1 <= c -> c <= 11 -> x (K + c) = []) ->
    (forall c, 1 <= c -> c <= 10 -> x (L0 + c) = []) ->
    (forall i, B <= i -> i < B + 26 -> x i = []) ->
    (x F = [] \/ x F = true :: []) ->
    (forall i, i < n -> GoodItem xs k W T C0 C1 Ps (cf (Q + i * itemL W T)) (Q + i * itemL W T)) ->
    JI xs k R2 W Jv Jn x PJ nJ lb -> (x F = [] -> lb <= binV (x Pv) + 1) -> (x F = true :: [] -> lb = 0) ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N h x Ex y /\
        (forall i, i < n -> allA xs k s W (fN xs k (Q + i * itemL W T) W 0) (itemP (Q + i * itemL W T) W)
            C0 C1 Ps K0 P1 P2 Hh T = true /\
          mnL (irunW m xs Pg b (cf (Q + i * itemL W T))).pc Pg.length =
            binV (rdL xs k (binV (rA ps (fN xs k (Q + i * itemL W T) W 0))) W []) /\
          binV (fN xs k (Q + i * itemL W T) W 0) = binV (rdL xs k (binV (rA psPd (fN xs k (Q + i * itemL W T) W 0))) W []) + 1 /\
          (rdL xs k (binV (rA psPd (fN xs k (Q + i * itemL W T) W 0))) W []).length = W /\
          (cf (Q + i * itemL W T)).pc = binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd (fN xs k (Q + i * itemL W T) W 0))) W []))) W []) /\
          (cf (Q + i * itemL W T)).pc <= Pg.length /\
          (forall r, r < T -> okOC xs k (oC (itemP (Q + i * itemL W T) W + 8 * W * T) W r) W W (psO r) (psG r)
            (fN xs k (Q + i * itemL W T) W 0) ((irunW m xs Pg b (cf (Q + i * itemL W T))).regs r) = true) /\
          forall r, r < T -> Found.Pnp1596.coRd xs k s W W (itemP (Q + i * itemL W T) W + 8 * W * T) Q0 Q1 Cl
            (fN xs k (Q + i * itemL W T) W 0) r = true) /\
        OSt R W y (Q + n * itemL W T) /\ y Kc = [] /\
        (0 < n -> x F = [] -> binV (x Pv) < binV (fN xs k Q W 0)) /\
        (forall i, i + 1 < n -> binV (fN xs k (Q + i * itemL W T) W 0) < binV (fN xs k (Q + (i + 1) * itemL W T) W 0)) /\
        (y F = [] \/ y F = x F) /\
        (forall i, i < n -> forall e, e < nJ -> binV (jE xs k PJ W e) ≠ binV (fN xs k (Q + i * itemL W T) W 0)) /\
        (forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          Nat.beq i F = false -> Nat.beq i Pv = false -> (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jv = false ->
          Nat.beq i Jn = false -> y i = x i) /\ Rdy R W s M m T S b t u vr K L0 B y) \/
      (IRuns xs q N h x Nn y /\ LoopWhy xs k s W T m b ps psPd C0 C1 Ps K0 P1 P2 Hh psO psG Q0 Q1 Cl Pg cf PJ nJ F Pv Q x n)
  | 0, Q, jv0, x, lb, xK, os, wr, xM, hE, hT, hxS, hxt, hxu, hxv, x0, xL, hBx, _, _, _, _, _ => by
    refine ⟨1, x, Or.inl ⟨irun1_pop_nil xs q h Kc Ex o o hl.hd x xK, fun i hi => absurd hi (Nat.not_lt_zero i), ?_, xK,
      fun hn => absurd hn (Nat.lt_irrefl 0), fun i hi => absurd hi (Nat.not_lt_zero _), Or.inr rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ _ _ _ _ _ _ _ _ => rfl,
      ⟨⟨jv0, wr⟩, xM, hE, hT, hxS, hxt, hxu, hxv, x0, xL, hBx⟩⟩⟩
    show OSt R W x (Q + 0 * itemL W T)
    rw [Nat.zero_mul, Nat.add_zero]; exact os
  | n + 1, Q, jv0, x, lb, xK, os, wr, xM, hE, hT, hxS, hxt, hxu, hxv, x0, xL, hBx, xF, hG, hji, hbF, hbT => by
    have qK' : R + 92 <= K := Nat.le_trans hR2 (Nat.le_trans (Nat.le_add_right R2 92) qK)
    have kK : forall c, 3 * T + 1 <= K + c := fun c => Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92)
      (Nat.le_trans qK' (Nat.le_add_right K c)))
    have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
    have qL' : R + 92 <= L0 := Nat.le_trans hR2 (Nat.le_trans (Nat.le_add_right R2 92) qL)
    have kL : forall c, 3 * T + 1 <= L0 + c := fun c => Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92)
      (Nat.le_trans qL' (Nat.le_add_right L0 c)))
    have R0 := irun1_pop_cons xs q h Kc Ex o o hl.hd x true (onesL n) xK
    have kc : forall i, Nat.beq i Kc = false -> upd x Kc (onesL n) i = x i := fun i hi => upd_other x Kc i (onesL n) hi
    have Kr : forall c, c < 92 -> Nat.beq (R + c) Kc = false := fun c hc => by
      cases hKR with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v)
    have wa : forall c, c < 92 -> upd x Kc (onesL n) (R + c) = x (R + c) := fun c hc => kc _ (Kr c hc)
    have oR' : forall z, (z < R \/ R + 92 <= z) -> forall c, c < 92 -> Nat.beq (R + c) z = false := fun z hz c hc => by
      cases hz with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v)
    have T3 : T < 3 * T + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq (by lib_nat)))
    have G0 := hG 0 (Nat.zero_lt_succ n)
    have e0' : Q + 0 * itemL W T = Q := by rw [Nat.zero_mul, Nat.add_zero]
    rw [e0'] at G0
    have hBx1 : forall i, B <= i -> i < B + 26 -> upd x Kc (onesL n) i = [] := fun i h1 h2 =>
      (kc i (hBo i h1 h2).1).trans (hBx i h1 h2)
    obtain ⟨N1, y1, r1⟩ := Found.Pnp1637.item_runP3oD xs q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee K pa1 pa2 Yc ps
      L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd
      C0 C1 Ps K0 P1 P2 Hh psO psG Pg
      (cf Q) B Q0 Q1 Cl he hok hR hS ht hu hMT hSt hSu htu hSM htM huM hSR htR huR hMR qv qvR qSv qtv quv qvM qK' quK qvK qMK
      qL' quL qLK W m s Q jv0 (upd x Kc (onesL n))
      (ost_tr R W Q x _ wa os) (wr_tr R W s jv0 x _ wa wr) ((kc M (hcd' _ _ hKM)).trans xM)
      (fun i hi => by
        obtain ⟨k1, k2, k3⟩ := hi3 T Kc hKT i hi
        rw [kc i (hcd' _ _ k1), kc _ (hcd' _ _ k2), kc _ (hcd' _ _ k3)]; exact hE i hi)
      ((kc T (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hKT))).trans hT) ((kc S (hcd' _ _ hKS)).trans hxS)
      ((kc t (hcd' _ _ hKt)).trans hxt) ((kc u (hcd' _ _ hKu)).trans hxu) ((kc vr qvKc).trans hxv)
      (fun c a b' => (kc (K + c) (Found.Pnp1507.ln' Kc K c qKcK)).trans (x0 c a b'))
      (fun c a b' => (kc (L0 + c) (Found.Pnp1507.ln' Kc L0 c qKcL)).trans (xL c a b')) G0.1 G0.2 hRB huB hMB hBx1
    cases r1 with
    | inr F => exact ⟨_, y1, Or.inr ⟨iruns_seq xs q _ N1 _ _ _ _ _ _ R0 F.1,
      Or.inl ⟨0, Nat.zero_lt_succ n, Or.inl (by rw [e0']; exact F.2)⟩⟩⟩
    | inl OK =>
      obtain ⟨R1, A, pcf, pj, pl, pc0, pc1, Bk, yT, yu, wr1, os1, y23, CO, fr1⟩ := OK
      have kF : upd x Kc (onesL n) F = x F := kc F hFK
      have yF1 : y1 F = x F := (fr1 F hFR hFT hFu).trans kF
      have yP1 : y1 Pv = x Pv := (fr1 Pv hPR hPT hPu).trans (kc Pv hPK)
      obtain ⟨Nd, yd, rd⟩ := Found.Pnp1638.ord_runD xs q (e1 + D2 * T) R F Pv d1 d2 dc d3 d4 Nn j0 ho hFR hPR hPF (fN xs k Q W 0) y1 y23
        os1.z19 os1.z20 os1.z21 (by rw [yF1]; exact xF)
      cases rd with
      | inr Fd => exact ⟨_, yd, Or.inr ⟨iruns_seq xs q _ Nd _ _ _ _ _ _ (iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 R1) Fd.1,
        Or.inr (Or.inl ⟨Nat.zero_lt_succ n, yF1 ▸ Fd.2.1, yP1 ▸ Fd.2.2⟩)⟩⟩
      | inl OKd =>
      obtain ⟨Rd, ordc, ydP, ydF, kd⟩ := OKd
      have nb2 : forall z, z < R2 -> forall c, Nat.beq (R2 + c) z = false := fun z hz c =>
        nb_gt _ _ (Nat.lt_of_lt_of_le hz (Nat.le_add_right R2 c))
      have Rlt : forall c, c < 92 -> R + c < R2 := fun c hc => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) hR2
      have R2o : forall c, R + 92 <= R2 + c := fun c => Nat.le_trans hR2 (Nat.le_add_right R2 c)
      have R2ge : forall c, 3 * T + 1 <= R2 + c := fun c => Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92) (R2o c))
      have W2 : forall c, c < 92 -> yd (R2 + c) = x (R2 + c) := fun c _ => by
        rw [kd _ (nb2 Pv hP2 c) (nb2 F hF2 c), fr1 _ (Or.inr (R2o c)) (R2ge c) (nb2 u hu2 c), kc _ (nb2 Kc hK2 c)]
      have ydv : yd Jv = x Jv := by rw [kd Jv hvP hvF, fr1 Jv hvR hvT hvu, kc Jv hvK]
      have ydn : yd Jn = x Jn := by rw [kd Jn hnP hnF, fr1 Jn hnR hnT hnu, kc Jn hnK]
      have jid := ji_tr xs k R2 W Jv Jn x yd PJ nJ lb hji W2 ydv ydn
      have yd23 : yd (R + 23) = fN xs k Q W 0 := by
        rw [kd _ (oR' Pv hPR 23 (L 23 rfl)) (oR' F hFR 23 (L 23 rfl))]; exact y23
      have hb : lb <= binV (fN xs k Q W 0) := by
        cases xF with
        | inl h0 =>
          have t1 := ordc (yF1.trans h0)
          rw [yP1] at t1
          exact Nat.le_trans (hbF h0) t1
        | inr h1 => rw [hbT h1]; exact Nat.zero_le _
      obtain ⟨Nj, yj, rj⟩ := Found.Pnp1640.jitemD xs q j0 k R R2 Jv Jn ed Nn j1 jc jo j3 j4 j5 j6 hj hv2 hn2 hvn
        (fun c _ => nb_lt _ _ (Nat.lt_of_lt_of_le (Rlt 23 (L 23 rfl)) (Nat.le_add_right R2 c)))
        (oR' Jn hnR 23 (L 23 rfl)) (oR' Jv hvR 23 (L 23 rfl)) W PJ nJ lb hs (fN xs k Q W 0) yd jid hb yd23
      have R01d := iruns_seq xs q _ Nd _ _ _ _ _ _ (iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 R1) Rd
      cases rj with
      | inr Fj => exact ⟨_, yj, Or.inr ⟨iruns_seq xs q _ Nj _ _ _ _ _ _ R01d Fj.1,
        Or.inl ⟨0, Nat.zero_lt_succ n, Or.inr (by rw [e0']; exact Fj.2)⟩⟩⟩
      | inl OKj =>
      obtain ⟨Rj, ji2, notJ, _, frj⟩ := OKj
      have kd2 : forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> Nat.beq i Jv = false ->
          Nat.beq i Pv = false -> Nat.beq i F = false -> yj i = y1 i := fun i a b' c d e => (frj i a b' c).trans (kd i d e)
      have wa1 : forall c, c < 92 -> yj (R + c) = y1 (R + c) := fun c hc =>
        kd2 _ (Or.inl (Rlt c hc)) (oR' Jn hnR c hc) (oR' Jv hvR c hc) (oR' Pv hPR c hc) (oR' F hFR c hc)
      have os1 := ost_tr R W _ y1 yj wa1 os1
      have wr1 := wr_tr R W s _ y1 yj wa1 wr1
      have fr1' : forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i F = false ->
          Nat.beq i Pv = false -> (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jv = false -> Nat.beq i Jn = false ->
          yj i = upd x Kc (onesL n) i := fun i a b' c d f g1 g2 g3 => (kd2 i g1 g3 g2 f d).trans (fr1 i a b' c)
      have lR2 : forall z, z < R -> z < R2 := fun z hz => Nat.lt_of_lt_of_le hz (Nat.le_trans (Nat.le_add_right R 92) hR2)
      have B' : forall r, r < T -> yj r = [] /\ yj (Ab T r) = [] /\ yj (Be T r) = [] := fun r hr => by
        obtain ⟨p1, p2, p3⟩ := hi3 T Pv hPT r hr
        obtain ⟨f1, f2, f3⟩ := hi3 T F hFT r hr
        obtain ⟨v1, v2, v3⟩ := hi3 T Jv hvT r hr
        obtain ⟨n1, n2, n3⟩ := hi3 T Jn hnT r hr
        obtain ⟨l1, l2, l3⟩ := below2 T R r hr hR
        rw [kd2 r (Or.inl (lR2 _ l1)) (hcd' _ _ n1) (hcd' _ _ v1) (hcd' _ _ p1) (hcd' _ _ f1),
          kd2 _ (Or.inl (lR2 _ l2)) (hcd' _ _ n2) (hcd' _ _ v2) (hcd' _ _ p2) (hcd' _ _ f2),
          kd2 _ (Or.inl (lR2 _ l3)) (hcd' _ _ n3) (hcd' _ _ v3) (hcd' _ _ p3) (hcd' _ _ f3)]
        exact ⟨(Bk r hr).2.1, (Bk r hr).2.2.1, (Bk r hr).2.2.2⟩
      have T3R : T < R := Nat.lt_of_lt_of_le T3 hR
      have yT' : yj T = [] := by
        rw [kd2 T (Or.inl (lR2 _ T3R)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hnT)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hvT))
          (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hPT)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hFT))]; exact yT
      have yu' : yj u = [] := by
        rw [kd2 u (Or.inl hu2) (hcd' _ _ hnu) (hcd' _ _ hvu) (hcd' _ _ hPu) (hcd' _ _ hFu)]; exact yu
      have yjF : yj F = [] := (frj F (Or.inl hF2) (hcd' _ _ hnF) (hcd' _ _ hvF)).trans ydF
      have yjP : yj Pv = fN xs k Q W 0 := (frj Pv (Or.inl hP2) (hcd' _ _ hnP) (hcd' _ _ hvP)).trans ydP
      have Rjm := irun1_jmp xs q ed h hl.bk yj
      rw [e_itemL] at os1
      have keep : forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          Nat.beq i F = false -> Nat.beq i Pv = false -> (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jv = false ->
          Nat.beq i Jn = false -> yj i = x i := fun i a b' c d f g g1 g2 g3 =>
        (fr1' i a b' c f g g1 g2 g3).trans (kc i d)
      have yK : yj Kc = onesL n := (fr1' Kc hKR hKT hKu (hcd' _ _ hFK) (hcd' _ _ hPK) (Or.inl hK2) (hcd' _ _ hvK)
        (hcd' _ _ hnK)).trans (upd_same x Kc (onesL n))
      obtain ⟨N3, y3, r3⟩ := loopJ_runRD xs q h Kc Ex F Pv d1 d2 dc d3 d4 ed j0 j1 jc jo j3 j4 j5 j6 R2 Jv Jn
        o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee K pa1 pa2 Yc ps L0 pd0 po1 qa1 qa2 qY1 qY2 qY3 lo psPd
        C0 C1 Ps K0 P1 P2 Hh psO psG Pg cf B Q0 Q1 Cl he hl ho hj hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR
        hMR hKR hFT hPT hFR hPR hPF hFS hFt hFu hFM hFK hPS hPt hPu hPM hPK hR2 hS2 ht2 hu2 hM2 hK2 hF2 hP2 hvT hnT hvR hnR
        hv2 hn2 hvn hvu hnu hvS hnS hvt hnt hvM hnM hvK hnK hvF hnF hvP hnP
        qv qvR qSv qtv quv qvM qK quK qvK qMK qvKc qKcK qvF qvP qvJv qvJn qvR2 qFK qPK qJvK qJnK qL quL qKcL qFL qPL qJvL qJnL qLK hRB huB hMB hBo W m s PJ nJ hs
        n (Q + itemL W T) (fN xs k Q W 0) yj (binV (fN xs k Q W 0) + 1) yK os1 wr1
        ((keep M hMR hMT (hcd' _ _ huM) (hcd' _ _ hKM) (hcd' _ _ hFM) (hcd' _ _ hPM) (Or.inl hM2) (hcd' _ _ hvM)
          (hcd' _ _ hnM)).trans xM)
        B' yT' ((keep S hSR hS hSu (hcd' _ _ hKS) (hcd' _ _ hFS) (hcd' _ _ hPS) (Or.inl hS2) (hcd' _ _ hvS)
          (hcd' _ _ hnS)).trans hxS)
        ((keep t htR ht htu (hcd' _ _ hKt) (hcd' _ _ hFt) (hcd' _ _ hPt) (Or.inl ht2) (hcd' _ _ hvt) (hcd' _ _ hnt)).trans hxt)
        yu'
        ((keep vr qvR qv (hcd' _ _ quv) qvKc qvF qvP qvR2 qvJv qvJn).trans hxv)
        (fun c a b' => (keep (K + c) (Or.inr (Nat.le_trans qK' (Nat.le_add_right K c))) (kK c)
          (Found.Pnp1507.ln' u K c quK) (Found.Pnp1507.ln' Kc K c qKcK) (Found.Pnp1507.ln' F K c qFK)
          (Found.Pnp1507.ln' Pv K c qPK) (Or.inr (Nat.le_trans qK (Nat.le_add_right K c)))
          (Found.Pnp1507.ln' Jv K c qJvK) (Found.Pnp1507.ln' Jn K c qJnK)).trans (x0 c a b'))
        (fun c a b' => (keep (L0 + c) (Or.inr (Nat.le_trans qL' (Nat.le_add_right L0 c))) (kL c)
          (Found.Pnp1507.ln' u L0 c quL) (Found.Pnp1507.ln' Kc L0 c qKcL) (Found.Pnp1507.ln' F L0 c qFL)
          (Found.Pnp1507.ln' Pv L0 c qPL) (Or.inr (Nat.le_trans qL (Nat.le_add_right L0 c)))
          (Found.Pnp1507.ln' Jv L0 c qJvL) (Found.Pnp1507.ln' Jn L0 c qJnL)).trans (xL c a b'))
        (fun i h1 h2 =>
          have bo := hBo i h1 h2
          have i92 : R + 92 <= i := Nat.le_trans hRB h1
          have i3 : 3 * T + 1 <= i := Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92) i92)
          have iu : Nat.beq i u = false := by
            cases huB with
            | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v h1)
            | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le h2 v)
          (keep i (Or.inr i92) i3 iu bo.1 bo.2.1 bo.2.2.1 bo.2.2.2.1 bo.2.2.2.2.1 bo.2.2.2.2.2).trans (hBx i h1 h2))
        (Or.inl yjF)
        (fun i hi => by rw [e_step]; exact hG (i + 1) (Nat.succ_lt_succ hi))
        ji2 (fun _ => by rw [yjP]; exact Nat.le_refl _) (fun h' => nomatch (yjF.symm.trans h'))
      have R012 := iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ Nj _ _ _ _ _ _ R01d Rj) Rjm
      cases r3 with
      | inr F =>
        refine ⟨_, y3, Or.inr ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R012 F.1, ?_⟩⟩
        have e1 : Q + (0 + 1) * itemL W T = Q + itemL W T := by lib_nat
        cases F.2 with
        | inl d1 =>
          obtain ⟨i, hi, w⟩ := d1
          exact Or.inl ⟨i + 1, Nat.succ_lt_succ hi, by rw [<- e_step Q (itemL W T) i]; exact w⟩
        | inr d =>
          cases d with
          | inl d2 =>
            obtain ⟨hn0, _, le2⟩ := d2
            rw [yjP] at le2
            exact Or.inr (Or.inr ⟨0, Nat.succ_lt_succ hn0, by rw [e1, e0']; exact le2⟩)
          | inr d3 =>
            obtain ⟨i, hi, w⟩ := d3
            exact Or.inr (Or.inr ⟨i + 1, Nat.succ_lt_succ hi, by
              rw [<- e_step Q (itemL W T) (i + 1), <- e_step Q (itemL W T) i]; exact w⟩)
      | inl OK3 =>
        obtain ⟨R3, I3, os3, yK3, first3, ord3, F3, nJ3, fr3, rd3⟩ := OK3
        refine ⟨_, y3, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R012 R3, fun i hi => ?_, ?_, yK3,
          fun _ hx => by have t2 := ordc (yF1.trans hx); rw [yP1] at t2; exact t2, fun i hi => ?_, ?_, fun i hi => ?_,
          fun i a b' c d f g g1 g2 g3 => (fr3 i a b' c d f g g1 g2 g3).trans (keep i a b' c d f g g1 g2 g3), rd3⟩⟩
        · cases i with
          | zero =>
            rw [e0']
            exact ⟨A, pcf, pj, pl, pc0, pc1, fun r hr => (Bk r hr).1, CO⟩
          | succ i =>
            have t := I3 i (Nat.lt_of_succ_lt_succ hi)
            rw [e_step] at t
            exact t
        · rw [<- e_step]; exact os3
        · cases i with
          | zero =>
            have t0 := first3 (Nat.lt_of_succ_lt_succ hi) yjF
            rw [yjP] at t0
            rw [e0']
            show binV (fN xs k Q W 0) < binV (fN xs k (Q + (0 + 1) * itemL W T) W 0)
            rw [<- e_step, Nat.zero_mul, Nat.add_zero]; exact t0
          | succ i =>
            have t1 := ord3 i (Nat.lt_of_succ_lt_succ hi)
            rw [e_step, e_step] at t1
            exact t1
        · cases F3 with
          | inl h' => exact Or.inl h'
          | inr h' => exact Or.inl (h'.trans yjF)
        · cases i with
          | zero => rw [e0']; exact notJ
          | succ i =>
            have t := nJ3 i (Nat.lt_of_succ_lt_succ hi)
            rw [e_step] at t
            exact t

end Found.Pnp1641

#print axioms Found.Pnp1641.loopJ_runRD
