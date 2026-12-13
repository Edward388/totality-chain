/-
  T330 piece 1445. found/Pnp1445 -- the value part of check (A) with the order check (route (a)-2,
  PNP_MAP note 91 progress 94): pre_run of Pnp1440, one instruction push F true (the first-item flag),
  then loopO_run of Pnp1444. valsO_run: the conclusions of vals_run of Pnp1441, and moreover the
  block numbers of the listed items are strictly increasing.

  valsO_run.
    * valsO_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1444
import found.Pnp1441

namespace Found.Pnp1445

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
open Found.Pnp1440 (PreAt pre_run)
open Found.Pnp1443 (OrdAt)
open Found.Pnp1444 (loopO_run)

theorem valsO_run (xs : List (List Bool)) (q : List IIns) (o0 WS SS b1 b2 b3 b4 b5 hp0 : Nat) (h Kc Ex F Pv d1 d2 dc d3 d4 ed : Nat)
    (o k R M u a1 a2 a3 a4 e0 : Nat)
    (ob : Nat -> Nat) (T Nn S t wB E e1 D2 b : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool)
    (Pg : List IIns) (cf : Nat -> Cfg)
    (hp : PreAt q o0 k R WS SS Kc b1 b2 b3 b4 b5 hp0) (hpush : inthI q hp0 = some (.base (.push F true)))
    (hh : hp0 + 1 = h)
    (he : ItemAt q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg)
    (hl : LoopAt q h Kc Ex o ed) (ho : OrdAt q (e1 + D2 * T) R F Pv d1 d2 dc d3 d4 Nn ed)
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
    (W m s : Nat) (x : Nat -> List Bool)
    (hz : forall c, c < 92 -> x (R + c) = []) (xW : x WS = onesL W) (xS : x SS = onesL s) (xK : x Kc = [])
    (xM : x M = onesL m) (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = []) (xF : x F = [])
    (hG : forall i, i < binV (fN xs k 0 W 0) ->
      GoodItem xs k W T C0 C1 Ps (cf (0 + 1 * W + i * itemL W T)) (0 + 1 * W + i * itemL W T)) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o0 x Ex y /\
        (forall i, i < binV (fN xs k 0 W 0) ->
          allA xs k s W (fN xs k (0 + 1 * W + i * itemL W T) W 0) (itemP (0 + 1 * W + i * itemL W T) W)
            C0 C1 Ps K0 P1 P2 Hh T = true /\
          forall r, r < T -> okOC xs k (oC (itemP (0 + 1 * W + i * itemL W T) W + 8 * W * T) W r) W W (psO r) (psG r)
            (fN xs k (0 + 1 * W + i * itemL W T) W 0) ((irunW m xs Pg b (cf (0 + 1 * W + i * itemL W T))).regs r) = true) /\
        OSt R W y (0 + 1 * W + binV (fN xs k 0 W 0) * itemL W T) /\ y Kc = [] /\
        (forall i, i + 1 < binV (fN xs k 0 W 0) -> binV (fN xs k (0 + 1 * W + i * itemL W T) W 0) <
          binV (fN xs k (0 + 1 * W + (i + 1) * itemL W T) W 0))) \/
      IRuns xs q N o0 x Nn y := by
  obtain ⟨N1, y1, R1, os1, wr1, yK, k1⟩ := pre_run xs q o0 k R WS SS Kc b1 b2 b3 b4 b5 hp0 hp hWS hSS hKR W s x hz xW xS xK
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
  obtain ⟨N2, y2, r2⟩ := loopO_run xs q h Kc Ex F Pv d1 d2 dc d3 d4 ed o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 b
    C0 C1 Ps K0 P1 P2 Hh psO psG Pg cf he hl ho hok hR hS ht hu hMT hKT hSt hSu htu hSM htM huM hKS hKt hKu hKM hSR htR huR
    hMR hKR hFT hPT hFR hPR hPF hFS hFt hFu hFM hFK hPS hPt hPu hPM hPK W m s
    (binV (fN xs k 0 W 0)) (0 + 1 * W) [] (upd y1 F (true :: y1 F)) ((upd_other y1 F Kc _ (hcd' _ _ hFK)).trans yK)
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
    ((K u huR (hcd' _ _ hKu) (hcd' _ _ hFu)).trans hxu) (Or.inr yF) hG
  have R1p := iruns_seq xs q N1 1 _ _ _ _ _ _ R1 Rp
  cases r2 with
  | inr Fl => exact ⟨_, y2, Or.inr (iruns_seq xs q _ N2 _ _ _ _ _ _ R1p Fl)⟩
  | inl OK =>
    obtain ⟨R2, I2, os2, yK2, _, ord2, _⟩ := OK
    exact ⟨_, y2, Or.inl ⟨iruns_seq xs q _ N2 _ _ _ _ _ _ R1p R2, I2, os2, yK2, ord2⟩⟩

end Found.Pnp1445

#print axioms Found.Pnp1445.valsO_run
