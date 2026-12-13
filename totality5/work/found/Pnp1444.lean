/-
  T330 piece 1444. found/Pnp1444 -- the item loop with the order check (route (a)-2, PNP_MAP note 91
  progress 94): loop_run of Pnp1438 with the order check ord_run of Pnp1443 between the end of an
  item and the jump back to the head (the block number of the item is still in R + 23 and R + 19 ..
  R + 21 are empty there). loopO_run: the conclusions of loop_run, and moreover the block numbers of
  the items are strictly increasing, the first one is above the starting value of Pv when F starts
  empty, and F ends empty (or as it started, for an empty list); registers outside the work area
  other than u, Kc, F, Pv are kept.

  loopO_run.
    * loopO_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1443

namespace Found.Pnp1444

open Found.Pnp20 (Cfg upd upd_other upd_same)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd')
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (SOk nb_lt nb_gt)
open Found.Pnp1341 (below2)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC)
open Found.Pnp1363 (hi3)
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (allA)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)
open Found.Pnp1437 (itemP ItemAt item_run)
open Found.Pnp1438 (itemL LoopAt GoodItem e_itemL e_step ost_tr wr_tr)
open Found.Pnp1443 (OrdAt ord_run)

theorem loopO_run (xs : List (List Bool)) (q : List IIns) (h Kc Ex F Pv d1 d2 dc d3 d4 ed : Nat) (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (he : ItemAt q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg)
    (hl : LoopAt q h Kc Ex o ed) (ho : OrdAt q (e1 + D2 * T) R F Pv d1 d2 dc d3 d4 Nn ed)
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
    (hPu : Nat.beq Pv u = false) (hPM : Nat.beq Pv M = false) (hPK : Nat.beq Pv Kc = false) (W m s : Nat) :
    forall (n Q : Nat) (jv0 : List Bool) (x : Nat -> List Bool), x Kc = onesL n ->
    OSt R W x Q -> WReady R W s jv0 x -> x M = onesL m ->
    (forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = []) ->
    x T = [] -> x S = onesL b -> x t = [] -> x u = [] -> (x F = [] \/ x F = true :: []) ->
    (forall i, i < n -> GoodItem xs k W T C0 C1 Ps (cf (Q + i * itemL W T)) (Q + i * itemL W T)) ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N h x Ex y /\
        (forall i, i < n -> allA xs k s W (fN xs k (Q + i * itemL W T) W 0) (itemP (Q + i * itemL W T) W)
            C0 C1 Ps K0 P1 P2 Hh T = true /\
          forall r, r < T -> okOC xs k (oC (itemP (Q + i * itemL W T) W + 8 * W * T) W r) W W (psO r) (psG r)
            (fN xs k (Q + i * itemL W T) W 0) ((irunW m xs Pg b (cf (Q + i * itemL W T))).regs r) = true) /\
        OSt R W y (Q + n * itemL W T) /\ y Kc = [] /\
        (0 < n -> x F = [] -> binV (x Pv) < binV (fN xs k Q W 0)) /\
        (forall i, i + 1 < n -> binV (fN xs k (Q + i * itemL W T) W 0) < binV (fN xs k (Q + (i + 1) * itemL W T) W 0)) /\
        (y F = [] \/ y F = x F) /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          Nat.beq i F = false -> Nat.beq i Pv = false -> y i = x i) \/
      IRuns xs q N h x Nn y
  | 0, Q, jv0, x, xK, os, _, _, _, _, _, _, _, _, _ => by
    refine ⟨1, x, Or.inl ⟨irun1_pop_nil xs q h Kc Ex o o hl.hd x xK, fun i hi => absurd hi (Nat.not_lt_zero i), ?_, xK,
      fun hn => absurd hn (Nat.lt_irrefl 0), fun i hi => absurd hi (Nat.not_lt_zero _), Or.inr rfl, fun _ _ _ _ _ _ _ => rfl⟩⟩
    show OSt R W x (Q + 0 * itemL W T)
    rw [Nat.zero_mul, Nat.add_zero]; exact os
  | n + 1, Q, jv0, x, xK, os, wr, xM, hE, hT, hxS, hxt, hxu, xF, hG => by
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
    obtain ⟨N1, y1, r1⟩ := item_run xs q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b C0 C1 Ps K0 P1 P2 Hh psO psG Pg
      (cf Q) he hok hR hS ht hu hMT hSt hSu htu hSM htM huM hSR htR huR hMR W m s Q jv0 (upd x Kc (onesL n))
      (ost_tr R W Q x _ wa os) (wr_tr R W s jv0 x _ wa wr) ((kc M (hcd' _ _ hKM)).trans xM)
      (fun i hi => by
        obtain ⟨k1, k2, k3⟩ := hi3 T Kc hKT i hi
        rw [kc i (hcd' _ _ k1), kc _ (hcd' _ _ k2), kc _ (hcd' _ _ k3)]; exact hE i hi)
      ((kc T (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hKT))).trans hT) ((kc S (hcd' _ _ hKS)).trans hxS)
      ((kc t (hcd' _ _ hKt)).trans hxt) ((kc u (hcd' _ _ hKu)).trans hxu) G0.1 G0.2
    cases r1 with
    | inr F => exact ⟨_, y1, Or.inr (iruns_seq xs q _ N1 _ _ _ _ _ _ R0 F)⟩
    | inl OK =>
      obtain ⟨R1, A, B, yT, yu, wr1, os1, y23, fr1⟩ := OK
      have kF : upd x Kc (onesL n) F = x F := kc F hFK
      have yF1 : y1 F = x F := (fr1 F hFR hFT hFu).trans kF
      have yP1 : y1 Pv = x Pv := (fr1 Pv hPR hPT hPu).trans (kc Pv hPK)
      obtain ⟨Nd, yd, rd⟩ := ord_run xs q (e1 + D2 * T) R F Pv d1 d2 dc d3 d4 Nn ed ho hFR hPR hPF (fN xs k Q W 0) y1 y23
        os1.z19 os1.z20 os1.z21 (by rw [yF1]; exact xF)
      cases rd with
      | inr Fd => exact ⟨_, yd, Or.inr (iruns_seq xs q _ Nd _ _ _ _ _ _ (iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 R1) Fd)⟩
      | inl OKd =>
      obtain ⟨Rd, ordc, ydP, ydF, kd⟩ := OKd
      have wa1 : forall c, c < 92 -> yd (R + c) = y1 (R + c) := fun c hc =>
        kd _ (oR' Pv hPR c hc) (oR' F hFR c hc)
      have os1 := ost_tr R W _ y1 yd wa1 os1
      have wr1 := wr_tr R W s _ y1 yd wa1 wr1
      have fr1' : forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i F = false ->
          Nat.beq i Pv = false -> yd i = upd x Kc (onesL n) i := fun i a b' c d f => (kd i f d).trans (fr1 i a b' c)
      have B' : forall r, r < T -> yd r = [] /\ yd (Ab T r) = [] /\ yd (Be T r) = [] := fun r hr => by
        obtain ⟨p1, p2, p3⟩ := hi3 T Pv hPT r hr
        obtain ⟨f1, f2, f3⟩ := hi3 T F hFT r hr
        rw [kd r (hcd' _ _ p1) (hcd' _ _ f1), kd _ (hcd' _ _ p2) (hcd' _ _ f2), kd _ (hcd' _ _ p3) (hcd' _ _ f3)]
        exact ⟨(B r hr).2.1, (B r hr).2.2.1, (B r hr).2.2.2⟩
      have yT' : yd T = [] := by
        rw [kd T (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hPT)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hFT))]; exact yT
      have yu' : yd u = [] := by rw [kd u (hcd' _ _ hPu) (hcd' _ _ hFu)]; exact yu
      have R2 := irun1_jmp xs q ed h hl.bk yd
      rw [e_itemL] at os1
      have keep : forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          Nat.beq i F = false -> Nat.beq i Pv = false -> yd i = x i := fun i a b' c d f g => (fr1' i a b' c f g).trans (kc i d)
      have yK : yd Kc = onesL n := (fr1' Kc hKR hKT hKu (hcd' _ _ hFK) (hcd' _ _ hPK)).trans (upd_same x Kc (onesL n))
      obtain ⟨N3, y3, r3⟩ := loopO_run xs q h Kc Ex F Pv d1 d2 dc d3 d4 ed o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b
        C0 C1 Ps K0 P1 P2 Hh psO psG Pg cf he hl ho hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR
        hMR hKR hFT hPT hFR hPR hPF hFS hFt hFu hFM hFK hPS hPt hPu hPM hPK W m s
        n (Q + itemL W T) (fN xs k Q W 0) yd yK os1 wr1
        ((keep M hMR hMT (hcd' _ _ huM) (hcd' _ _ hKM) (hcd' _ _ hFM) (hcd' _ _ hPM)).trans xM)
        B' yT' ((keep S hSR hS hSu (hcd' _ _ hKS) (hcd' _ _ hFS) (hcd' _ _ hPS)).trans hxS)
        ((keep t htR ht htu (hcd' _ _ hKt) (hcd' _ _ hFt) (hcd' _ _ hPt)).trans hxt) yu' (Or.inl ydF)
        (fun i hi => by rw [e_step]; exact hG (i + 1) (Nat.succ_lt_succ hi))
      have R01 := iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 R1
      have R01d := iruns_seq xs q _ Nd _ _ _ _ _ _ R01 Rd
      have R012 := iruns_seq xs q _ 1 _ _ _ _ _ _ R01d R2
      cases r3 with
      | inr F => exact ⟨_, y3, Or.inr (iruns_seq xs q _ N3 _ _ _ _ _ _ R012 F)⟩
      | inl OK3 =>
        obtain ⟨R3, I3, os3, yK3, first3, ord3, F3, fr3⟩ := OK3
        refine ⟨_, y3, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R012 R3, fun i hi => ?_, ?_, yK3,
          fun _ hx => by have t2 := ordc (yF1.trans hx); rw [yP1] at t2; exact t2, fun i hi => ?_, ?_,
          fun i a b' c d f g => (fr3 i a b' c d f g).trans (keep i a b' c d f g)⟩⟩
        · cases i with
          | zero =>
            rw [e0']
            exact ⟨A, fun r hr => (B r hr).1⟩
          | succ i =>
            have t := I3 i (Nat.lt_of_succ_lt_succ hi)
            rw [e_step] at t
            exact t
        · rw [<- e_step]; exact os3
        · cases i with
          | zero =>
            have t0 := first3 (Nat.lt_of_succ_lt_succ hi) ydF
            rw [ydP] at t0
            rw [e0']
            show binV (fN xs k Q W 0) < binV (fN xs k (Q + (0 + 1) * itemL W T) W 0)
            rw [<- e_step, Nat.zero_mul, Nat.add_zero]; exact t0
          | succ i =>
            have t1 := ord3 i (Nat.lt_of_succ_lt_succ hi)
            rw [e_step, e_step] at t1
            exact t1
        · cases F3 with
          | inl h' => exact Or.inl h'
          | inr h' => exact Or.inl (h'.trans ydF)

end Found.Pnp1444

#print axioms Found.Pnp1444.loopO_run
