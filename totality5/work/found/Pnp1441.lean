/-
  T330 piece 1441. found/Pnp1441 -- the value part of check (A) as one run (route (a)-2, PNP_MAP
  note 91 progress 93): pre_run of Pnp1440 followed by loop_run of Pnp1438, the start code ending at
  the loop head. vals_run: from an empty work area with the supplies onesL W, onesL s, the fixed
  register M holding onesL m, the step register S holding onesL b, and the simulated registers,
  counters, T, t, u and the loop counter empty, if every item i below the count n (the value of the
  count field at position 0) has a good configuration, then the run leaves to Nn or reaches the loop
  exit Ex with every item's records accepted and readouts passed (on the simulation of its good
  configuration), and the state after an item at position W + n itemL.

  vals_run.
    * vals_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1440

namespace Found.Pnp1441

open Found.Pnp20 (Cfg)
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
open Found.Pnp1438 (itemL LoopAt GoodItem loop_run)
open Found.Pnp1440 (PreAt pre_run)

theorem vals_run (xs : List (List Bool)) (q : List IIns) (o0 WS SS b1 b2 b3 b4 b5 : Nat) (h Kc Ex : Nat)
    (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (hp : PreAt q o0 k R WS SS Kc b1 b2 b3 b4 b5 h)
    (he : ItemAt q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg)
    (hl : LoopAt q h Kc Ex o (e1 + D2 * T))
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hKT : 3 * T + 1 <= Kc)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hKS : Nat.beq Kc S = false) (hKt : Nat.beq Kc t = false) (hKu : Nat.beq Kc u = false) (hKM : Nat.beq Kc M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hKR : Kc < R \/ R + 92 <= Kc) (hWS : WS < R \/ R + 92 <= WS) (hSS : SS < R \/ R + 92 <= SS)
    (W m s : Nat) (x : Nat -> List Bool)
    (hz : forall c, c < 92 -> x (R + c) = []) (xW : x WS = onesL W) (xS : x SS = onesL s) (xK : x Kc = [])
    (xM : x M = onesL m) (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = [])
    (hG : forall i, i < binV (fN xs k 0 W 0) ->
      GoodItem xs k W T C0 C1 Ps (cf (0 + 1 * W + i * itemL W T)) (0 + 1 * W + i * itemL W T)) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o0 x Ex y /\
        (forall i, i < binV (fN xs k 0 W 0) ->
          allA xs k s W (fN xs k (0 + 1 * W + i * itemL W T) W 0) (itemP (0 + 1 * W + i * itemL W T) W)
            C0 C1 Ps K0 P1 P2 Hh T = true /\
          forall r, r < T -> okOC xs k (oC (itemP (0 + 1 * W + i * itemL W T) W + 8 * W * T) W r) W W (psO r) (psG r)
            (fN xs k (0 + 1 * W + i * itemL W T) W 0) ((irunW m xs Pg b (cf (0 + 1 * W + i * itemL W T))).regs r) = true) /\
        OSt R W y (0 + 1 * W + binV (fN xs k 0 W 0) * itemL W T) /\ y Kc = []) \/
      IRuns xs q N o0 x Nn y := by
  obtain ⟨N1, y1, R1, os1, wr1, yK, k1⟩ := pre_run xs q o0 k R WS SS Kc b1 b2 b3 b4 b5 h hp hWS hSS hKR W s x hz xW xS xK
  have T3 : T < 3 * T + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq (by lib_nat)))
  have K : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i Kc = false -> y1 i = x i := k1
  obtain ⟨N2, y2, r2⟩ := loop_run xs q h Kc Ex o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b C0 C1 Ps K0 P1 P2 Hh psO psG Pg
    cf he hl hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR hMR hKR W m s
    (binV (fN xs k 0 W 0)) (0 + 1 * W) [] y1 yK os1 wr1 ((K M hMR (hcd' _ _ hKM)).trans xM)
    (fun i hi => by
      obtain ⟨a, b', c⟩ := below2 T R i hi hR
      obtain ⟨k1', k2, k3⟩ := hi3 T Kc hKT i hi
      exact ⟨(K i (Or.inl a) (hcd' _ _ k1')).trans (hE i hi).1, (K _ (Or.inl b') (hcd' _ _ k2)).trans (hE i hi).2.1,
        (K _ (Or.inl c) (hcd' _ _ k3)).trans (hE i hi).2.2⟩)
    ((K T (Or.inl (Nat.lt_of_lt_of_le T3 hR)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hKT))).trans hT)
    ((K S hSR (hcd' _ _ hKS)).trans hxS) ((K t htR (hcd' _ _ hKt)).trans hxt) ((K u huR (hcd' _ _ hKu)).trans hxu) hG
  cases r2 with
  | inr F => exact ⟨_, y2, Or.inr (iruns_seq xs q _ N2 _ _ _ _ _ _ R1 F)⟩
  | inl OK =>
    obtain ⟨R2, I2, os2, yK2, _⟩ := OK
    exact ⟨_, y2, Or.inl ⟨iruns_seq xs q _ N2 _ _ _ _ _ _ R1 R2, I2, os2, yK2⟩⟩

end Found.Pnp1441

#print axioms Found.Pnp1441.vals_run
