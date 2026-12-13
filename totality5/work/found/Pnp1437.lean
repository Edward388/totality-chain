/-
  T330 piece 1437. found/Pnp1437 -- one item of the listed blocks (route (a)-2, PNP_MAP note 91
  progress 92): an item at position value Q is a block number field (width W), a pc field (width W),
  the T records of the block (8 fields of width W each) and its T readout records (2 fields each).
  item_run puts item_hd (Pnp1434), pc_ld (Pnp1436) and blkO_run (Pnp1435) together. From the state
  after the previous item (OSt at Q, WReady, the fixed register M holding onesL m, the simulated
  registers, counters, T and u empty), for a simulated configuration cfg whose registers are the
  decodes of the records (block value jv = fN xs k Q W 0) and whose pc is the pc field, the item
  check either leaves to Nn or reaches the end label, and then all records accepted, all readouts
  passed, and the state is again the state after an item, at the end of the readouts; registers
  above the counters, outside the work area R .. R + 91, other than u are kept (M too).

  itemP, ItemAt; item_run.
    * ItemAt; item_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1436

namespace Found.Pnp1437

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd')
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (SOk nb_lt nb_gt)
open Found.Pnp1341 (below2)
open Found.Pnp1342 (SimAt)
open Found.Pnp1361 (okOC)
open Found.Pnp1362 (oC OutAllC)
open Found.Pnp1363 (hi3)
open Found.Pnp1430 (decN fN)
open Found.Pnp1431 (RecsAt allA)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt ItemHdAt item_hd)
open Found.Pnp1435 (blkO_run)
open Found.Pnp1436 (PcLdAt pc_ld)

/-- The position value of the first record of the item at Q. -/
def itemP (Q W : Nat) : Nat := Q + 1 * W + 1 * W

/-- The labels of one item: head, pc load, records, simulation, readouts. -/
structure ItemAt (q : List IIns) (o k R M u a1 a2 a3 a4 e0 : Nat) (ob : Nat -> Nat) (T Nn S t wB E e1 D2 : Nat)
    (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool) (Pg : List IIns) : Prop where
  hd : ItemHdAt q o k R M a1 a2 a3 a4 e0
  pc : PcLdAt q e0 k R u (ob 0)
  rc : RecsAt q ob k R T Nn T C0 C1 Ps K0 P1 P2 Hh
  sm : SimAt q (ob T) S t u T wB E e1 Pg
  ou : OutAllC q e1 D2 k R T Nn psO psG

theorem item_run (xs : List (List Bool)) (q : List IIns) (o k R M u a1 a2 a3 a4 e0 : Nat) (ob : Nat -> Nat)
    (T Nn S t wB E e1 D2 b : Nat) (C0 C1 Ps K0 P1 P2 Hh psO psG : Nat -> List Bool) (Pg : List IIns) (cfg : Cfg)
    (he : ItemAt q o k R M u a1 a2 a3 a4 e0 ob T Nn S t wB E e1 D2 C0 C1 Ps K0 P1 P2 Hh psO psG Pg)
    (hok : forall n ins, inthI Pg n = some ins -> SOk T ins)
    (hR : 3 * T + 1 <= R) (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u) (hMT : 3 * T + 1 <= M)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hSM : Nat.beq S M = false) (htM : Nat.beq t M = false) (huM : Nat.beq u M = false)
    (hSR : S < R \/ R + 92 <= S) (htR : t < R \/ R + 92 <= t) (huR : u < R \/ R + 92 <= u) (hMR : M < R \/ R + 92 <= M)
    (W m s Q : Nat) (jv0 : List Bool) (x : Nat -> List Bool)
    (os : OSt R W x Q) (wr : WReady R W s jv0 x) (xM : x M = onesL m)
    (hE : forall i, i < T -> x i = [] /\ x (Ab T i) = [] /\ x (Be T i) = [])
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = [])
    (hreg : forall r, r < T -> cfg.regs r = decN xs k (itemP Q W + 8 * W * r) W (C0 r) (C1 r) (Ps r) (fN xs k Q W 0))
    (hpc : cfg.pc = binV (fN xs k (Q + 1 * W) W 0)) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x (e1 + D2 * T) y /\ allA xs k s W (fN xs k Q W 0) (itemP Q W) C0 C1 Ps K0 P1 P2 Hh T = true /\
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
  obtain ⟨N3, y3, r3⟩ := blkO_run xs q ob D2 k R T Nn m s W (itemP Q W) S t u wB E e1 b C0 C1 Ps K0 P1 P2 Hh psO psG
    (fN xs k Q W 0) Pg cfg he.rc he.sm he.ou hok hR hS ht hu hSt hSu htu hSR htR huR y2 rd2 hE2 hreg hT2 hS2 ht2 hu2
  have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
  cases r3 with
  | inr F' => exact ⟨_, y3, Or.inr (iruns_seq xs q _ N3 _ _ _ _ _ _ R12 F')⟩
  | inl OK =>
    obtain ⟨R3, A, B, C, D, E', G, H, I⟩ := OK
    exact ⟨_, y3, Or.inl ⟨iruns_seq xs q _ N3 _ _ _ _ _ _ R12 R3, A, B, C, D, E', G, H,
      fun i hi h3 hiu => (I i hi h3 hiu).trans (F' i hi hiu)⟩⟩

end Found.Pnp1437

#print axioms Found.Pnp1437.item_run
