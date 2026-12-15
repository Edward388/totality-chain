/-
  T330 piece 1512. found/Pnp1512 -- the loop over the listed blocks with the end pc checked (route
  (a)-2, PNP_MAP note 91 progress 144): loop_runP is loop_run of Pnp1438 over items ItemAtP of
  Pnp1511 (item_runP). The fresh register vr and the temporaries K + 1 .. K + 11 of the pc check are
  empty before each item and again after it. The passing branch says, for every item i below the
  count, besides the records and readouts of loop_run, that the clamped end pc of the simulated
  block of item i is the value of the pc cell of the block number field of item i.

  loop_runP.
    * loop_runP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1511
import found.Pnp1438

namespace Found.Pnp1512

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
open Found.Pnp1438 (itemL e_itemL e_step ost_tr wr_tr LoopAt GoodItem)
open Found.Pnp1511 (ItemAtP item_runP)

/-- The loop over the listed blocks with the end pc checked. -/
theorem loop_runP (xs : List (List Bool)) (q : List IIns) (h Kc Ex : Nat) (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (vr Z ee K pa1 pa2 Yc : Nat) (ps : List Bool)
    (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (he : ItemAtP q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg vr Z ee K pa1 pa2 Yc ps)
    (hl : LoopAt q h Kc Ex o (e1 + D2 * T))
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hKT : 3 * T + 1 <= Kc)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hKS : Nat.beq Kc S = false) (hKt : Nat.beq Kc t = false) (hKu : Nat.beq Kc u = false) (hKM : Nat.beq Kc M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hKR : Kc < R \/ R + 92 <= Kc)
    (hv : 3 * T + 1 <= vr) (hvR : vr < R \/ R + 92 <= vr) (hSv : Nat.beq S vr = false) (htv : Nat.beq t vr = false)
    (huv : Nat.beq u vr = false) (hvM : Nat.beq vr M = false) (hK : R + 92 <= K) (huK : u < K) (hvK : vr < K)
    (hMK : M < K) (hvKc : Nat.beq vr Kc = false) (hKcK : Kc < K)
    (W m s : Nat) :
    forall (n Q : Nat) (jv0 : List Bool) (x : Nat -> List Bool), x Kc = onesL n ->
    OSt R W x Q -> WReady R W s jv0 x -> x M = onesL m ->
    (forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = []) ->
    x T = [] -> x S = onesL b -> x t = [] -> x u = [] -> x vr = [] -> (forall c, 1 <= c -> c <= 11 -> x (K + c) = []) ->
    (forall i, i < n -> GoodItem xs k W T C0 C1 Ps (cf (Q + i * itemL W T)) (Q + i * itemL W T)) ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N h x Ex y /\
        (forall i, i < n -> allA xs k s W (fN xs k (Q + i * itemL W T) W 0) (itemP (Q + i * itemL W T) W)
            C0 C1 Ps K0 P1 P2 Hh T = true /\
          mnL (irunW m xs Pg b (cf (Q + i * itemL W T))).pc Pg.length =
            binV (rdL xs k (binV (rA ps (fN xs k (Q + i * itemL W T) W 0))) W []) /\
          forall r, r < T -> okOC xs k (oC (itemP (Q + i * itemL W T) W + 8 * W * T) W r) W W (psO r) (psG r)
            (fN xs k (Q + i * itemL W T) W 0) ((irunW m xs Pg b (cf (Q + i * itemL W T))).regs r) = true) /\
        OSt R W y (Q + n * itemL W T) /\ y Kc = [] /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false -> y i = x i) \/
      IRuns xs q N h x Nn y
  | 0, Q, jv0, x, xK, os, _, _, _, _, _, _, _, _, _, _ => by
    refine ⟨1, x, Or.inl ⟨irun1_pop_nil xs q h Kc Ex o o hl.hd x xK, fun i hi => absurd hi (Nat.not_lt_zero i), ?_, xK,
      fun _ _ _ _ _ => rfl⟩⟩
    show OSt R W x (Q + 0 * itemL W T)
    rw [Nat.zero_mul, Nat.add_zero]; exact os
  | n + 1, Q, jv0, x, xK, os, wr, xM, hE, hT, hxS, hxt, hxu, hxv, x0, hG => by
    have R0 := irun1_pop_cons xs q h Kc Ex o o hl.hd x true (onesL n) xK
    have kc : forall i, Nat.beq i Kc = false -> upd x Kc (onesL n) i = x i := fun i hi => upd_other x Kc i (onesL n) hi
    have Kr : forall c, c < 92 -> Nat.beq (R + c) Kc = false := fun c hc => by
      cases hKR with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v)
    have wa : forall c, c < 92 -> upd x Kc (onesL n) (R + c) = x (R + c) := fun c hc => kc _ (Kr c hc)
    have T3 : T < 3 * T + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq (by lib_nat)))
    have G0 := hG 0 (Nat.zero_lt_succ n)
    have e0' : Q + 0 * itemL W T = Q := by rw [Nat.zero_mul, Nat.add_zero]
    rw [e0'] at G0
    obtain ⟨N1, y1, r1⟩ := item_runP xs q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee K pa1 pa2 Yc ps
      C0 C1 Ps K0 P1 P2 Hh psO psG Pg
      (cf Q) he hok hR hS ht hu hMT hSt hSu htu hSM htM huM hSR htR huR hMR hv hvR hSv htv huv hvM hK huK hvK hMK
      W m s Q jv0 (upd x Kc (onesL n))
      (ost_tr R W Q x _ wa os) (wr_tr R W s jv0 x _ wa wr) ((kc M (hcd' _ _ hKM)).trans xM)
      (fun i hi => by
        obtain ⟨k1, k2, k3⟩ := hi3 T Kc hKT i hi
        rw [kc i (hcd' _ _ k1), kc _ (hcd' _ _ k2), kc _ (hcd' _ _ k3)]; exact hE i hi)
      ((kc T (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hKT))).trans hT) ((kc S (hcd' _ _ hKS)).trans hxS)
      ((kc t (hcd' _ _ hKt)).trans hxt) ((kc u (hcd' _ _ hKu)).trans hxu) ((kc vr hvKc).trans hxv)
      (fun c a b' => (kc (K + c) (Found.Pnp1507.ln' Kc K c hKcK)).trans (x0 c a b')) G0.1 G0.2
    cases r1 with
    | inr F => exact ⟨_, y1, Or.inr (iruns_seq xs q _ N1 _ _ _ _ _ _ R0 F)⟩
    | inl OK =>
      obtain ⟨R1, A, pcf, B, yT, yu, wr1, os1, _, fr1⟩ := OK
      have R2 := irun1_jmp xs q (e1 + D2 * T) h hl.bk y1
      rw [e_itemL] at os1
      have keep : forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          y1 i = x i := fun i a b' c d => (fr1 i a b' c).trans (kc i d)
      have yK : y1 Kc = onesL n := (fr1 Kc hKR hKT hKu).trans (upd_same x Kc (onesL n))
      have kK : forall c, 3 * T + 1 <= K + c := fun c => Nat.le_trans hR (Nat.le_trans (Nat.le_add_right R 92)
        (Nat.le_trans hK (Nat.le_add_right K c)))
      obtain ⟨N3, y3, r3⟩ := loop_runP xs q h Kc Ex o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b vr Z ee K pa1 pa2 Yc ps
        C0 C1 Ps K0 P1 P2 Hh
        psO psG Pg cf he hl hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR hMR hKR
        hv hvR hSv htv huv hvM hK huK hvK hMK hvKc hKcK W m s
        n (Q + itemL W T) (fN xs k Q W 0) y1 yK os1 wr1
        ((keep M hMR hMT (hcd' _ _ huM) (hcd' _ _ hKM)).trans xM)
        (fun i hi => ⟨(B i hi).2.1, (B i hi).2.2.1, (B i hi).2.2.2⟩) yT
        ((keep S hSR hS hSu (hcd' _ _ hKS)).trans hxS) ((keep t htR ht htu (hcd' _ _ hKt)).trans hxt) yu
        ((keep vr hvR hv (hcd' _ _ huv) hvKc).trans hxv)
        (fun c a b' => (keep (K + c) (Or.inr (Nat.le_trans hK (Nat.le_add_right K c))) (kK c) (Found.Pnp1507.ln' u K c huK)
          (Found.Pnp1507.ln' Kc K c hKcK)).trans (x0 c a b'))
        (fun i hi => by rw [e_step]; exact hG (i + 1) (Nat.succ_lt_succ hi))
      have R01 := iruns_seq xs q 1 N1 _ _ _ _ _ _ R0 R1
      have R012 := iruns_seq xs q _ 1 _ _ _ _ _ _ R01 R2
      cases r3 with
      | inr F => exact ⟨_, y3, Or.inr (iruns_seq xs q _ N3 _ _ _ _ _ _ R012 F)⟩
      | inl OK3 =>
        obtain ⟨R3, I3, os3, yK3, fr3⟩ := OK3
        refine ⟨_, y3, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R012 R3, fun i hi => ?_, ?_, yK3,
          fun i a b' c d => (fr3 i a b' c d).trans (keep i a b' c d)⟩⟩
        · cases i with
          | zero =>
            rw [e0']
            exact ⟨A, pcf, fun r hr => (B r hr).1⟩
          | succ i =>
            have t := I3 i (Nat.lt_of_succ_lt_succ hi)
            rw [e_step] at t
            exact t
        · rw [<- e_step]; exact os3

end Found.Pnp1512

#print axioms Found.Pnp1512.loop_runP
