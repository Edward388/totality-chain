/-
  T330 piece 1511. found/Pnp1511 -- one item of the listed blocks with the end pc checked (route
  (a)-2, PNP_MAP note 91 progress 143): ItemAtP is ItemAt of Pnp1437 with the block simulation
  SimAt replaced by SimPAt of Pnp1508 (the width supply R + 13 and the node bits R + 23 of the
  ready state, a fresh register vr for the end pc, temporaries K + 1 .. K + 11 above the work area).
  item_runP is item_run with blkO_runP of Pnp1510: the passing branch has one more conjunct, the
  clamped end pc of the simulated block equal to the value of the pc cell of the block number field
  of the item.

  ItemAtP; item_runP.
    * ItemAtP; item_runP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1510
import found.Pnp1437

namespace Found.Pnp1511

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1304 (Ab Be mnL)
open Found.Pnp1305 (SOk nb_lt nb_gt)
open Found.Pnp1341 (below2)
open Found.Pnp1508 (SimPAt)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC OutAllC)
open Found.Pnp1363 (hi3)
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (RecsAt allA)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt ItemHdAt item_hd)
open Found.Pnp1510 (blkO_runP)
open Found.Pnp1436 (PcLdAt pc_ld)
open Found.Pnp1437 (itemP)

/-- The labels of one item with the end pc checked. -/
structure ItemAtP (q : List IIns) (o k R M u a1 a2 a3 a4 e0 : Nat) (ob : Nat -> Nat) (T Nn S t wB E e1 D2 : Nat)
    (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool) (Pg : List IIns) (vr Z ee K pa1 pa2 Yc : Nat)
    (ps : List Bool) : Prop where
  hd : ItemHdAt q o k R M a1 a2 a3 a4 e0
  pc : PcLdAt q e0 k R u (ob 0)
  rc : RecsAt q ob k R T Nn T C0 C1 Ps K0 P1 P2 Hh
  sm : SimPAt q (ob T) S t u vr T wB Z E ee k K (R + 13) (R + 23) pa1 pa2 Yc e1 Nn Pg ps
  ou : OutAllC q e1 D2 k R T Nn psO psG

/-- One item with the end pc checked. -/
theorem item_runP (xs : List (List Bool)) (q : List IIns) (o k R M u a1 a2 a3 a4 e0 : Nat) (ob : Nat -> Nat)
    (T Nn S t wB E e1 D2 b : Nat) (vr Z ee K pa1 pa2 Yc : Nat) (ps : List Bool) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool) (Pg : List IIns) (cfg : Cfg)
    (he : ItemAtP q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg vr Z ee K pa1 pa2 Yc ps)
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (hv : 3 * T + 1 <= vr) (hvR : vr < R \/ R + 92 <= vr) (hSv : Nat.beq S vr = false) (htv : Nat.beq t vr = false)
    (huv : Nat.beq u vr = false) (hvM : Nat.beq vr M = false) (hK : R + 92 <= K) (huK : u < K) (hvK : vr < K)
    (hMK : M < K)
    (W m s Q : Nat) (jv0 : List Bool) (x : Nat -> List Bool)
    (os : OSt R W x Q) (wr : WReady R W s jv0 x) (xM : x M = onesL m)
    (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = []) (hxv : x vr = [])
    (x0 : forall c, 1 <= c -> c <= 11 -> x (K + c) = [])
    (hreg : forall r, r < T -> cfg.regs r = decN xs k (itemP Q W + 8 * W * r) W (C0 r) (C1 r) (Ps r) (fN xs k Q W 0))
    (hpc : cfg.pc = binV (fN xs k (Q + 1 * W) W 0)) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x (e1 + D2 * T) y /\ allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = true /\
        mnL (irunW m xs Pg b cfg).pc Pg.length = binV (rdL xs k (binV (rA ps (fN xs k Q W 0))) W []) /\
        (forall r, r < T -> okOC xs k (oC (itemP Q W + 8 * W * T) W r) W W (psO r) (psG r) (fN xs k Q W 0)
            ((irunW m xs Pg b cfg).regs r) = true /\ y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = []) /\
        y T = [] /\ y u = [] /\ WReady R W s (fN xs k Q W 0) y /\ OSt R W y (oC (itemP Q W + 8 * W * T) W T) /\
        y (R + 23) = fN xs k Q W 0 /\
        forall i, (i < R \/ R + 92 <= i) -> 3 * T + 1 <= i -> Nat.beq i u = false -> y i = x i) \/
      IRuns xs q N o x Nn y := by
  obtain ⟨N1, y1, R1, rd1, k1, kM⟩ := item_hd xs q o k R M a1 a2 a3 a4 e0 he.hd hMR W m s Q jv0 x os wr xM
  have u1 : y1 u = [] := (k1 u huR huM).trans hxu
  obtain ⟨N2, y2, R2, rd2, pu, k2⟩ := pc_ld xs q e0 k R u (ob 0) he.pc huR W m s (Q + 1 * W) (fN xs k Q W 0) y1 rd1 u1
  have F' : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i u = false -> y2 i = x i := fun i hi b => by
    rw [k2 i hi b]
    cases hm : Nat.beq i M with
    | false => exact k1 i hi hm
    | true => rw [Found.Pnp115.beq_eq i M hm]; exact kM
  have F : forall i, (i < R \/ R + 92 <= i) -> Nat.beq i M = false -> Nat.beq i u = false -> y2 i = x i :=
    fun i hi _ b => F' i hi b
  have T3 : T < 3 * T + 1 := Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_of_eq (by lib_nat)))
  have hE2 : forall i, i < T -> y2 i = [] /\ y2 (Ab T i) = [] /\ y2 (Be T i) = [] := fun i hi => by
    obtain ⟨a, b, c⟩ := below2 T R i hi hR
    obtain ⟨m1, m2, m3⟩ := hi3 T M hMT i hi
    obtain ⟨u1', u2, u3⟩ := hi3 T u hu i hi
    exact ⟨(F i (Or.inl a) (hcd' _ _ m1) (hcd' _ _ u1')).trans (hE i hi).1,
      (F _ (Or.inl b) (hcd' _ _ m2) (hcd' _ _ u2)).trans (hE i hi).2.1,
      (F _ (Or.inl c) (hcd' _ _ m3) (hcd' _ _ u3)).trans (hE i hi).2.2⟩
  have hT2 : y2 T = [] := (F T (Or.inl (Nat.lt_of_lt_of_le T3 hR)) (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hMT))
    (nb_lt _ _ (Nat.lt_of_lt_of_le T3 hu))).trans hT
  have hS2 : y2 S = onesL b := (F S hSR hSM hSu).trans hxS
  have ht2 : y2 t = [] := (F t htR htM htu).trans hxt
  have hu2 : y2 u = onesL cfg.pc := by rw [hpc]; exact pu
  have hv2 : y2 vr = [] := (F vr hvR hvM (hcd' _ _ huv)).trans hxv
  have h02 : forall c, 1 <= c -> c <= 11 -> y2 (K + c) = [] := fun c a b' =>
    (F (K + c) (Or.inr (Nat.le_trans hK (Nat.le_add_right K c))) (Found.Pnp1507.ln' M K c hMK)
      (Found.Pnp1507.ln' u K c huK)).trans (x0 c a b')
  obtain ⟨N3, y3, r3⟩ := blkO_runP xs q ob D2 k R T Nn m s W (itemP Q W) S t u wB E e1 b vr Z ee K pa1 pa2 Yc ps
    C0 C1 Ps K0 P1 P2 Hh psO psG
    (fN xs k Q W 0) Pg cfg he.rc he.sm he.ou hok hR hS ht hu hSt hSu htu hSR htR huR hv hvR hSv htv huv hK huK hvK
    y2 rd2 hE2 hreg hT2 hS2 ht2 hu2 hv2 h02
  have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
  cases r3 with
  | inr F' => exact ⟨_, y3, Or.inr (iruns_seq xs q _ N3 _ _ _ _ _ _ R12 F')⟩
  | inl OK =>
    obtain ⟨R3, A, pcf, B, C, D, E', G, H, I⟩ := OK
    exact ⟨_, y3, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R12 R3, A, pcf, B, C, D, E', G, H,
      fun i hi h3 hiu => (I i hi h3 hiu).trans (F' i hi hiu)⟩⟩

end Found.Pnp1511

#print axioms Found.Pnp1511.item_runP
