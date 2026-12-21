/-
  T330 piece 2139. found/Pnp2139 -- the predecessor test (route (a)-2, concrete checker H10 step (v), part
  (E6) F5 (c)). The cone test asks memB x (prP K (Cof xs k W W Wps) v): is x in the predecessor list of
  node v. For v = 0 the list is empty; for v = u + 1 it is u followed by the claim entries of node v
  (mem_prP, Pnp2131). HdAt tests x + 1 = v (copy x, add one, compare with v, clear). PrAt first compares v
  with an empty register (v = 0 goes to No), runs the head test (yes goes to Yes) and then the chain of 2K
  claim-cell tests (CellAt, Pnp2137; or_chain, Pnp2138), whose end is No. pr_run: the run ends at
  tB (memB x (prP K (Cof xs k W W Wps) v)) Yes No and leaves every register as it was.

  HdAt, hd_run, PrAt, prB, pr_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2138

namespace Found.Pnp2139

set_option autoImplicit false

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL incL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1294 (CopyAt copy_run app_nil2 rA)
open Found.Pnp1287 (prP)
open Found.Pnp1471 (Cof)
open Found.Pnp2098 (ltB)
open Found.Pnp2107 (memB)
open Found.Pnp2121 (gg)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2125 (lt_id split)
open Found.Pnp2136 (EqCpAt eq_id beq_comm)
open Found.Pnp2137 (CellAt CDis cellV cellB cell_run)
open Found.Pnp2138 (mOr mem_split or_chain)

structure HdAt (q : List IIns) (o G V Xr T m hy hn Yes No : Nat) : Prop where
  cx : CopyAt q o Xr T (G + 2) (o + 12)
  ic : IIncAt q (o + 12) T (G + 2)
  eq : EqCpAt q (o + 19) T V (G + 1) (G + 4) (G + 2) m hy hn
  cy : ClrAt q hy T Yes
  cn : ClrAt q hn T No

def hdB (Lv Lx : Nat) : Nat := (7 * Lx + 2) + ((6 * Lx + 3) + ((18 * ((Lx + 1) + Lv) + 12) + (Lx + 1 + 1)))

theorem hd_run (xs : List (List Bool)) (q : List IIns) (o G V Xr T m hy hn Yes No : Nat) (he : HdAt q o G V Xr T m hy hn Yes No)
    (gV : forall j, 1 <= j -> j <= 4 -> Nat.beq V (G + j) = false) (gX : forall j, 1 <= j -> j <= 4 -> Nat.beq Xr (G + j) = false)
    (gT : forall j, 1 <= j -> j <= 4 -> Nat.beq T (G + j) = false) (VT : Nat.beq V T = false)
    (XT : Nat.beq Xr T = false) (Lv Lx : Nat) (x : Nat -> List Bool) (hLv : (x V).length <= Lv) (hLx : (x Xr).length <= Lx)
    (hT0 : x T = []) (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g4 : x (G + 4) = []) :
    Exists fun N => Exists fun y => N <= hdB Lv Lx /\
      IRuns xs q N o x (tB (Nat.beq (binV (x Xr) + 1) (binV (x V))) Yes No) y /\ forall i, y i = x i := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g12 : Nat.beq (G + 1) (G + 4) = false := hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl))
  have g1t : Nat.beq (G + 1) (G + 2) = false := hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))
  have g2t : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
  obtain ⟨N3, y3, b3, R3, a3, c3, t3, k3⟩ := copy_run xs q o Xr T (G + 2) (o + 12) he.cx (gX 2 l2 u2) (gT 2 l2 u2) XT
    (hcd' _ _ XT) (hcd' _ _ (gX 2 l2 u2)) (x Xr) [] x rfl hT0 g2
  rw [app_nil2] at c3
  obtain ⟨N4, y4, b4, R4, c4, t4, k4⟩ := iinc_run xs q (o + 12) T (G + 2) he.ic (gT 2 l2 u2) (x Xr) y3 c3 t3
  have a4 : forall i, Nat.beq i T = false -> Nat.beq i (G + 2) = false -> y4 i = x i := fun i a b =>
    split i Xr (fun e => by rw [e, k4 Xr XT (gX 2 l2 u2), a3]) fun f => by rw [k4 i a b, k3 i f a b]
  obtain ⟨N5, y5, b5, R5, e5⟩ := eq_id xs q (o + 19) T V (G + 1) (G + 4) (G + 2) m hy hn he.eq (hcd' _ _ VT)
    (gT 1 l1 l4) (gT 4 l4 u4) (gT 2 l2 u2) (gV 1 l1 l4) (gV 4 l4 u4) (gV 2 l2 u2) g12 g1t g2t y4
    (by rw [a4 _ (hcd' _ _ (gT 1 l1 l4)) g1t]; exact g1) (by rw [a4 _ (hcd' _ _ (gT 4 l4 u4)) g2t]; exact g4) t4
  have vT : binV (y4 T) = binV (x Xr) + 1 := by rw [c4]; exact Found.Pnp779.binV_inc (x Xr)
  have vV : y4 V = x V := a4 V VT (gV 2 l2 u2)
  rw [vT, vV] at R5
  have lT : (y4 T).length <= Lx + 1 := by rw [c4]; exact Nat.le_trans (Found.Pnp804.len_incL _) (Nat.add_le_add_right hLx 1)
  have fin : forall (a F : Nat), ClrAt q a T F -> IRuns xs q N5 (o + 19) y4 a y5 ->
      Exists fun N => Exists fun y => N <= hdB Lv Lx /\ IRuns xs q N o x F y /\ forall i, y i = x i := by
    intro a F ca R5'
    obtain ⟨y6, R6, w6, k6⟩ := clr_run xs q a T F ca (y5 T) y5 rfl
    refine ⟨N3 + (N4 + (N5 + ((y5 T).length + 1))), y6, ?_, iruns_seq xs q N3 _ _ _ _ _ _ _ R3 (iruns_seq xs q N4 _ _ _ _ _ _ _ R4
      (iruns_seq xs q N5 _ _ _ _ _ _ _ R5' R6)), ?_⟩
    · rw [e5 T]
      exact Nat.add_le_add (Nat.le_trans b3 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hLx) 2))
        (Nat.add_le_add (Nat.le_trans b4 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (Found.Pnp804.lead_le _) hLx)) 3))
        (Nat.add_le_add (Nat.le_trans b5 (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.add_le_add lT (by rw [vV]; exact hLv))) 12))
          (Nat.add_le_add_right lT 1)))
    · intro i
      exact split i T (fun e => by rw [e, w6, hT0]) fun f =>
        split i (G + 2) (fun e => by rw [e, k6 _ (hcd' _ _ (gT 2 l2 u2)), e5, t4, g2]) fun g => by
          rw [k6 i f, e5 i]; exact a4 i f g
  cases hb : Nat.beq (binV (x Xr) + 1) (binV (x V)) with
  | true => rw [hb] at R5; exact fin hy Yes he.cy R5
  | false => rw [hb] at R5; exact fin hn No he.cn R5

structure PrAt (q : List IIns) (o k S G V Xr D P T Z oH m hy hn K Yes No : Nat) (a : Nat -> Nat -> Nat) (Wps : Nat -> List Bool) : Prop where
  z0 : LtCpAt q o Z V (G + 1) (G + 4) (G + 2) oH No
  hd : HdAt q oH G V Xr T m hy hn Yes (a 0 0)
  c0 : forall r, r < K -> Exists fun e1 => Exists fun tr => Exists fun nd => Exists fun m1 => Exists fun m2 => Exists fun hT =>
    Exists fun mT => Exists fun hN => Exists fun mN => Exists fun hN2 => Exists fun mN2 =>
      CellAt q (a r 0) k S G V Xr D P T e1 tr nd m1 m2 hT mT hN mN hN2 mN2 Yes (a r 1) (Wps (2 * r + 0))
  c1 : forall r, r < K -> Exists fun e1 => Exists fun tr => Exists fun nd => Exists fun m1 => Exists fun m2 => Exists fun hT =>
    Exists fun mT => Exists fun hN => Exists fun mN => Exists fun hN2 => Exists fun mN2 =>
      CellAt q (a r 1) k S G V Xr D P T e1 tr nd m1 m2 hT mT hN mN hN2 mN2 Yes (a (r + 1) 0) (Wps (2 * r + 1))
  en : a K 0 = No

def prB (Lv Lx W L K : Nat) : Nat := 9 * Lv + 6 + (hdB Lv Lx + K * (cellB Lv Lx W L + cellB Lv Lx W L))

theorem pr_run (xs : List (List Bool)) (q : List IIns) (o k S G V Xr D P T Z oH m hy hn K Yes No : Nat) (a : Nat -> Nat -> Nat)
    (Wps : Nat -> List Bool) (he : PrAt q o k S G V Xr D P T Z oH m hy hn K Yes No a Wps) (d : CDis G S V Xr D P T)
    (gZ : forall j, 1 <= j -> j <= 4 -> Nat.beq Z (G + j) = false) (ZV : Nat.beq Z V = false)
    (W Lv Lx L : Nat) (hL : forall r e, (Wps (2 * r + e)).length <= L)
    (x : Nat -> List Bool) (hLv : (x V).length <= Lv) (hLx : (x Xr).length <= Lx)
    (hS : x S = onesL W) (hD : x D = []) (hP : x P = []) (hT0 : x T = []) (hZ : x Z = [])
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = []) (g4 : x (G + 4) = []) :
    Exists fun N => Exists fun y => N <= prB Lv Lx W L K /\
      IRuns xs q N o x (tB (memB (binV (x Xr)) (prP K (Cof xs k W W Wps) (binV (x V)))) Yes No) y /\ forall i, y i = x i := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g12 : Nat.beq (G + 1) (G + 4) = false := hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl))
  have g1t : Nat.beq (G + 1) (G + 2) = false := hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))
  have g2t : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
  obtain ⟨N0, y0, b0, R0, e0⟩ := lt_id xs q o Z V (G + 1) (G + 4) (G + 2) oH No he.z0 ZV (gZ 1 l1 l4) (gZ 4 l4 u4) (gZ 2 l2 u2)
    (d.gV 1 l1 l4) (d.gV 4 l4 u4) (d.gV 2 l2 u2) g12 g1t g2t x g1 g4 g2
  rw [hZ] at b0 R0
  have bb0 : N0 <= 9 * Lv + 6 := Nat.le_trans b0 (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (by
    show 0 + (x V).length <= Lv
    rw [Nat.zero_add]; exact hLv)) 6)
  cases hv : binV (x V) with
  | zero =>
    rw [hv] at R0
    exact ⟨N0, y0, Nat.le_trans bb0 (Nat.le_add_right _ _), R0, e0⟩
  | succ u =>
    rw [hv] at R0
    have r0 : IRuns xs q N0 o x oH y0 := R0
    have Iq : forall y : Nat -> List Bool, (forall i, y i = x i) -> (y V).length <= Lv /\ (y Xr).length <= Lx /\ y S = onesL W /\
        y D = [] /\ y P = [] /\ y T = [] /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
        binV (y V) = u + 1 /\ binV (y Xr) = binV (x Xr) := fun y e => by
      rw [e V, e Xr, e S, e D, e P, e T, e (G + 1), e (G + 2), e (G + 3), e (G + 4)]
      exact ⟨hLv, hLx, hS, hD, hP, hT0, g1, g2, g3, g4, hv, rfl⟩
    obtain ⟨N1, y1, b1, R1, e1⟩ := hd_run xs q oH G V Xr T m hy hn Yes (a 0 0) he.hd d.gV d.gX d.gT d.VT d.XT Lv Lx y0
      (by rw [e0]; exact hLv) (by rw [e0]; exact hLx) (by rw [e0]; exact hT0) (by rw [e0]; exact g1) (by rw [e0]; exact g2)
      (by rw [e0]; exact g4)
    rw [e0 Xr, e0 V, hv, Found.Pnp2136.beq_succ, beq_comm] at R1
    have cellT : forall (r e : Nat) (o1 nx : Nat) (ps : List Bool), (Wps (2 * r + e)) = ps ->
        (Exists fun e1 => Exists fun tr => Exists fun nd => Exists fun m1 => Exists fun m2 => Exists fun hT =>
          Exists fun mT => Exists fun hN => Exists fun mN => Exists fun hN2 => Exists fun mN2 =>
            CellAt q o1 k S G V Xr D P T e1 tr nd m1 m2 hT mT hN mN hN2 mN2 Yes nx ps) ->
        forall y, (forall i, y i = x i) -> Exists fun N => Exists fun y' => N <= cellB Lv Lx W L /\
          IRuns xs q N o1 y (tB (Nat.beq (Found.Pnp741.dflt (Found.Pnp1286.clm (Cof xs k W W Wps (u + 1) r e).1
            (Cof xs k W W Wps (u + 1) r e).2) u) (binV (x Xr))) Yes nx) y' /\ forall i, y' i = y i := by
      intro r e o1 nx ps hps hc y ey
      obtain ⟨e1, tr, nd, m1, m2, hT, mT, hN, mN, hN2, mN2, hc'⟩ := hc
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := Iq y ey
      obtain ⟨N, y', bN, RN, eN⟩ := cell_run xs q o1 k S G V Xr D P T e1 tr nd m1 m2 hT mT hN mN hN2 mN2 Yes nx ps hc' d W u Lv Lx y
        i11 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10
      rw [i12] at RN
      refine ⟨N, y', Nat.le_trans bN ?_, ?_, eN⟩
      · show 64 * (Lv + W + ps.length + 1) + _ <= 64 * (Lv + W + L + 1) + _
        rw [<- hps]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add_left (hL r e) _) 1)) _
      · rw [<- hps] at RN; exact RN
    have ch := or_chain xs q a Yes K (cellB Lv Lx W L) (fun y => forall i, y i = x i)
      (fun r e => Nat.beq (Found.Pnp741.dflt (Found.Pnp1286.clm (Cof xs k W W Wps (u + 1) r e).1 (Cof xs k W W Wps (u + 1) r e).2) u)
        (binV (x Xr)))
      (fun y1 y2 e h i => by rw [e i, h i])
      (fun r hr y hy => match cellT r 0 (a r 0) (a r 1) _ rfl (he.c0 r hr) y hy with
        | ⟨N, y', b, R, e⟩ => ⟨N, y', b, R, fun i => by rw [e i, hy i]⟩)
      (fun r hr y hy => match cellT r 1 (a r 1) (a (r + 1) 0) _ rfl (he.c1 r hr) y hy with
        | ⟨N, y', b, R, e⟩ => ⟨N, y', b, R, fun i => by rw [e i, hy i]⟩)
      K 0 (Nat.zero_add K)
    have vmem : memB (binV (x Xr)) (prP K (Cof xs k W W Wps) (u + 1)) = (Nat.beq u (binV (x Xr)) ||
        mOr (fun r e => Nat.beq (Found.Pnp741.dflt (Found.Pnp1286.clm (Cof xs k W W Wps (u + 1) r e).1
          (Cof xs k W W Wps (u + 1) r e).2) u) (binV (x Xr))) 0 K) := by
      rw [Found.Pnp2131.mem_prP]
      have h := mem_split (Cof xs k W W Wps (u + 1)) u (binV (x Xr)) K 0
      rw [Nat.zero_add] at h
      rw [h]
      rfl
    rw [vmem]
    have top : forall N1 N2, N1 <= hdB Lv Lx -> N2 <= K * (cellB Lv Lx W L + cellB Lv Lx W L) ->
        N0 + (N1 + N2) <= prB Lv Lx W L K := fun N1 N2 h1 h2 => Nat.add_le_add bb0 (Nat.add_le_add h1 h2)
    cases hu : Nat.beq u (binV (x Xr)) with
    | true =>
      rw [hu] at R1
      exact ⟨N0 + (N1 + 0), y1, top N1 0 b1 (Nat.zero_le _), iruns_seq xs q N0 _ _ _ _ _ _ _ r0 R1,
        fun i => by rw [e1 i, e0 i]⟩
    | false =>
      rw [hu] at R1
      have R1' : IRuns xs q N1 oH y0 (a 0 0) y1 := R1
      obtain ⟨N2, y2, b2, R2, e2⟩ := ch y1 (fun i => by rw [e1 i, e0 i])
      rw [he.en] at R2
      rw [Bool.false_or]
      exact ⟨N0 + (N1 + N2), y2, top N1 N2 b1 b2, iruns_seq xs q N0 _ _ _ _ _ _ _ r0 (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1' R2),
        fun i => by rw [e2 i, e1 i, e0 i]⟩

end Found.Pnp2139

#print axioms Found.Pnp2139.hd_run
#print axioms Found.Pnp2139.pr_run
