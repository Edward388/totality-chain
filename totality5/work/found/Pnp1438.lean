/-
  T330 piece 1438. found/Pnp1438 -- the loop over the listed blocks (route (a)-2, PNP_MAP note 91
  progress 92): the universal check (A) walks through the items of the list w one after the other
  (item_run of Pnp1437), with a unary counter register Kc holding the number of items left.
  LoopAt q h Kc Ex o e: at the head h, pop Kc (empty: leave to Ex; else the item check at o), and at
  the end label e of an item, jump back to h. Items are itemL W T apart (block number, pc, T records
  of 8 fields, T readouts of 2 fields). loop_run: from the state after an item at position value Q
  with Kc = onesL n, if every item i < n has a simulated configuration cf (Q + i itemL) whose registers
  are the decodes of its records and whose pc is its pc field, then the loop either leaves to Nn or
  reaches Ex with Kc empty, every item's records accepted and readouts passed, and the state after
  an item at Q + n itemL; registers above the counters, outside the work area, other than u and Kc,
  are kept. ost_tr, wr_tr: OSt and WReady only look at the work area.

  itemL, LoopAt, GoodItem; e_itemL, ost_tr, wr_tr, loop_run.
    * itemL, LoopAt; loop_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1437

namespace Found.Pnp1438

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

/-- The length (in position value) of one item. -/
def itemL (W T : Nat) : Nat := 1 * W + 1 * W + 8 * W * T + T * (2 * W)

theorem e_itemL (Q W T : Nat) : oC (itemP Q W + 8 * W * T) W T = Q + itemL W T := by
  show Q + 1 * W + 1 * W + 8 * W * T + T * (2 * W) = Q + (1 * W + 1 * W + 8 * W * T + T * (2 * W))
  lib_nat

theorem e_step (Q L i : Nat) : Q + L + i * L = Q + (i + 1) * L := by lib_nat

theorem ost_tr (R W Q : Nat) (x y : Nat -> List Bool) (h : forall c, c < 92 -> y (R + c) = x (R + c))
    (o : OSt R W x Q) : OSt R W y Q := by
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  exact ⟨fun j hj => (h j (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl))).trans (o.z j hj),
    (h 13 (L 13 rfl)).trans o.w13, (h 14 (L 14 rfl)).trans o.z14, (h 15 (L 15 rfl)).trans o.z15,
    by rw [h 16 (L 16 rfl)]; exact o.pos, (h 17 (L 17 rfl)).trans o.z17, (h 18 (L 18 rfl)).trans o.w18,
    (h 19 (L 19 rfl)).trans o.z19, (h 20 (L 20 rfl)).trans o.z20, (h 21 (L 21 rfl)).trans o.z21,
    (h 22 (L 22 rfl)).trans o.z22⟩

theorem wr_tr (R W s : Nat) (jv : List Bool) (x y : Nat -> List Bool) (h : forall c, c < 92 -> y (R + c) = x (R + c))
    (o : WReady R W s jv x) : WReady R W s jv y := by
  have V : forall c, c < 68 -> y (R + 24 + c) = x (R + 24 + c) := fun c hc => by
    rw [Nat.add_assoc]; exact h (24 + c) (Nat.add_lt_add_left hc 24)
  have l68 : forall c, Nat.ble (c + 1) 68 = true -> c < 68 := fun c h => Nat.le_of_ble_eq_true h
  exact ⟨(V 5 (l68 5 rfl)).trans o.v5, (V 6 (l68 6 rfl)).trans o.v6, (V 12 (l68 12 rfl)).trans o.v12,
    fun c a b d f g => (V c (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl))).trans (o.lo c a b d f g),
    fun c a b => (V c (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl))).trans (o.mid c a b),
    (V 63 (l68 63 rfl)).trans o.g63, (V 64 (l68 64 rfl)).trans o.g64, (V 65 (l68 65 rfl)).trans o.g65,
    (V 66 (l68 66 rfl)).trans o.g66, (V 67 (l68 67 rfl)).trans o.g67⟩

/-- The loop head and the jump back. -/
structure LoopAt (q : List IIns) (h Kc Ex o e : Nat) : Prop where
  hd : inthI q h = some (.base (.pop Kc Ex o o))
  bk : inthI q e = some (.base (.jmp h))

/-- The simulated configuration of the item at Q fits its records and its pc field. -/
def GoodItem (xs : List (List Bool)) (k W T : Nat) (C0 C1 Ps : Nat -> List Bool) (cfg : Cfg) (Q : Nat) : Prop :=
  (forall r, r < T -> cfg.regs r = decN xs k (itemP Q W + 8 * W * r) W (C0 r) (C1 r) (Ps r) (fN xs k Q W 0)) /\
  cfg.pc = binV (fN xs k (Q + 1 * W) W 0)

theorem loop_run (xs : List (List Bool)) (q : List IIns) (h Kc Ex : Nat) (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (he : ItemAt q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg)
    (hl : LoopAt q h Kc Ex o (e1 + D2 * T))
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hKT : 3 * T + 1 <= Kc)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hKS : Nat.beq Kc S = false) (hKt : Nat.beq Kc t = false) (hKu : Nat.beq Kc u = false) (hKM : Nat.beq Kc M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hKR : Kc < R \/ R + 92 <= Kc) (W m s : Nat) :
    forall (n Q : Nat) (jv0 : List Bool) (x : Nat -> List Bool), x Kc = onesL n ->
    OSt R W x Q -> WReady R W s jv0 x -> x M = onesL m ->
    (forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = []) ->
    x T = [] -> x S = onesL b -> x t = [] -> x u = [] ->
    (forall i, i < n -> GoodItem xs k W T C0 C1 Ps (cf (Q + i * itemL W T)) (Q + i * itemL W T)) ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N h x Ex y /\
        (forall i, i < n -> allA xs k s W (fN xs k (Q + i * itemL W T) W 0) (itemP (Q + i * itemL W T) W)
            C0 C1 Ps K0 P1 P2 Hh T = true /\
          forall r, r < T -> okOC xs k (oC (itemP (Q + i * itemL W T) W + 8 * W * T) W r) W W (psO r) (psG r)
            (fN xs k (Q + i * itemL W T) W 0) ((irunW m xs Pg b (cf (Q + i * itemL W T))).regs r) = true) /\
        OSt R W y (Q + n * itemL W T) /\ y Kc = [] /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false -> y i = x i) \/
      IRuns xs q N h x Nn y
  | 0, Q, jv0, x, xK, os, _, _, _, _, _, _, _, _ => by
    refine ⟨1, x, Or.inl ⟨irun1_pop_nil xs q h Kc Ex o o hl.hd x xK, fun i hi => absurd hi (Nat.not_lt_zero i), ?_, xK,
      fun _ _ _ _ _ => rfl⟩⟩
    show OSt R W x (Q + 0 * itemL W T)
    rw [Nat.zero_mul, Nat.add_zero]; exact os
  | n + 1, Q, jv0, x, xK, os, wr, xM, hE, hT, hxS, hxt, hxu, hG => by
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
      obtain ⟨R1, A, B, yT, yu, wr1, os1, _, fr1⟩ := OK
      have R2 := irun1_jmp xs q (e1 + D2 * T) h hl.bk y1
      rw [e_itemL] at os1
      have keep : forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i Kc = false ->
          y1 i = x i := fun i a b' c d => (fr1 i a b' c).trans (kc i d)
      have yK : y1 Kc = onesL n := (fr1 Kc hKR hKT hKu).trans (upd_same x Kc (onesL n))
      obtain ⟨N3, y3, r3⟩ := loop_run xs q h Kc Ex o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b C0 C1 Ps K0 P1 P2 Hh
        psO psG Pg cf he hl hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR hMR hKR W m s
        n (Q + itemL W T) (fN xs k Q W 0) y1 yK os1 wr1
        ((keep M hMR hMT (hcd' _ _ huM) (hcd' _ _ hKM)).trans xM)
        (fun i hi => ⟨(B i hi).2.1, (B i hi).2.2.1, (B i hi).2.2.2⟩) yT
        ((keep S hSR hS hSu (hcd' _ _ hKS)).trans hxS) ((keep t htR ht htu (hcd' _ _ hKt)).trans hxt) yu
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
            exact ⟨A, fun r hr => (B r hr).1⟩
          | succ i =>
            have t := I3 i (Nat.lt_of_succ_lt_succ hi)
            rw [e_step] at t
            exact t
        · rw [<- e_step]; exact os3

end Found.Pnp1438

#print axioms Found.Pnp1438.e_itemL
#print axioms Found.Pnp1438.ost_tr
#print axioms Found.Pnp1438.wr_tr
#print axioms Found.Pnp1438.loop_run
#print axioms Found.Pnp1438.e_step
