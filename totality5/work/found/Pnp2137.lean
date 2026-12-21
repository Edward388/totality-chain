/-
  T330 piece 2137. found/Pnp2137 -- one claim cell in the predecessor test (route (a)-2, concrete checker
  H10 step (v), part (E6) F5 (c)). For a node v = u + 1 and a register-slot pair, the predecessor list of v
  holds dflt (clm (decC c).1 (decC c).2) u for the claim cell c read at v (prP, Pnp1287; Cof, Pnp1471), so
  x is that entry exactly when cellV c u x. CellAt reads the cell (Cof0At, Pnp2135) into D, pops its first
  bit: on a true bit it compares the rest with x (EqCpAt, Pnp2136); on an empty cell or a false bit it
  copies x, adds one and compares with v; then it clears what it used. cell_run: the run ends at
  tB (cellV c u (binV (x Xr))) Yes No and leaves every register as it was, within cellB steps.

  cellV, cellB, CellAt, CDis, cell_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2136
import found.Pnp2135
import found.Pnp2134

namespace Found.Pnp2137

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL incL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1294 (CopyAt copy_run app_nil2 rA)
open Found.Pnp1286 (clm)
open Found.Pnp741 (dflt)
open Found.Pnp1466 (decC)
open Found.Pnp2121 (gg)
open Found.Pnp2123 (tB)
open Found.Pnp2125 (split)
open Found.Pnp2134 (gfree)
open Found.Pnp2135 (Cof0At cof0_run)
open Found.Pnp2136 (EqCpAt eq_id beq_comm)

/-- x is the predecessor entry of the claim cell c at node u + 1. -/
def cellV (c : List Bool) (u x : Nat) : Bool := Nat.beq (dflt (clm (decC c).1 (decC c).2) u) x

def cellB (Lv Lx W pl : Nat) : Nat :=
  64 * (Lv + W + pl + 1) + (1 + (((7 * Lx + 2) + ((6 * Lx + 3) + ((18 * ((Lx + 1) + Lv) + 12) + ((Lx + 1 + 1) + (W + 1))))) +
    ((18 * (W + Lx) + 12) + (W + 1))))

structure CellAt (q : List IIns) (o k S G V Xr D P T e1 tr nd m1 m2 hT mT hN mN hN2 mN2 Yes No : Nat) (ps : List Bool) : Prop where
  cf : Cof0At q o k S G V P D e1 ps
  pp : inthI q e1 = some (.base (.pop D nd nd tr))
  eT : EqCpAt q tr D Xr (G + 1) (G + 4) (G + 2) m1 hT mT
  cT : ClrAt q hT D Yes
  cM : ClrAt q mT D No
  cx : CopyAt q nd Xr T (G + 2) (nd + 12)
  ic : IIncAt q (nd + 12) T (G + 2)
  eN : EqCpAt q (nd + 19) T V (G + 1) (G + 4) (G + 2) m2 hN mN
  n1 : ClrAt q hN T hN2
  n2 : ClrAt q hN2 D Yes
  o1 : ClrAt q mN T mN2
  o2 : ClrAt q mN2 D No

structure CDis (G S V Xr D P T : Nat) : Prop where
  gS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false
  gV : forall j, 1 <= j -> j <= 4 -> Nat.beq V (G + j) = false
  gX : forall j, 1 <= j -> j <= 4 -> Nat.beq Xr (G + j) = false
  gD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false
  gP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false
  gT : forall j, 1 <= j -> j <= 4 -> Nat.beq T (G + j) = false
  VP : Nat.beq V P = false
  VS : Nat.beq V S = false
  VD : Nat.beq V D = false
  VX : Nat.beq V Xr = false
  VT : Nat.beq V T = false
  SD : Nat.beq S D = false
  PD : Nat.beq P D = false
  PS : Nat.beq P S = false
  XD : Nat.beq Xr D = false
  XT : Nat.beq Xr T = false
  TD : Nat.beq T D = false
  XP : Nat.beq Xr P = false
  XS : Nat.beq Xr S = false

theorem cell_run (xs : List (List Bool)) (q : List IIns) (o k S G V Xr D P T e1 tr nd m1 m2 hT mT hN mN hN2 mN2 Yes No : Nat)
    (ps : List Bool) (he : CellAt q o k S G V Xr D P T e1 tr nd m1 m2 hT mT hN mN hN2 mN2 Yes No ps) (d : CDis G S V Xr D P T)
    (W u Lv Lx : Nat) (x : Nat -> List Bool) (hv : binV (x V) = u + 1) (hLv : (x V).length <= Lv) (hLx : (x Xr).length <= Lx)
    (hS : x S = onesL W) (hD : x D = []) (hP : x P = []) (hT0 : x T = [])
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = []) (g4 : x (G + 4) = []) :
    Exists fun N => Exists fun y => N <= cellB Lv Lx W ps.length /\
      IRuns xs q N o x (tB (cellV (rdL xs k (binV (rA ps (Found.Pnp1385.bitsW W (u + 1)))) W []) u (binV (x Xr))) Yes No) y /\
      forall i, y i = x i := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g12 : Nat.beq (G + 1) (G + 4) = false := hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl))
  have g1t : Nat.beq (G + 1) (G + 2) = false := hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))
  have g2t : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
  obtain ⟨N1, y1, b1, R1, y1D, y1V, y1S, y1P, z1, z2, z3, z4, k1⟩ := cof0_run xs q o k S G V P D e1 ps he.cf d.gV d.gD d.gS d.gP
    d.VP d.VS d.VD d.SD d.PD d.PS W (x V) [] x rfl hS g1 g2 g3 g4 hP hD
  rw [hv] at y1D
  -- y1 agrees with x outside D
  have a1 : forall i, Nat.beq i D = false -> y1 i = x i := fun i a =>
    split i (G + 1) (fun e => by rw [e, z1, g1]) fun c1 =>
    split i (G + 2) (fun e => by rw [e, z2, g2]) fun c2 =>
    split i (G + 3) (fun e => by rw [e, z3, g3]) fun c3 =>
    split i (G + 4) (fun e => by rw [e, z4, g4]) fun c4 =>
    split i S (fun e => by rw [e, y1S, hS]) fun c5 =>
    split i P (fun e => by rw [e, y1P, hP]) fun c6 =>
    split i V (fun e => by rw [e, y1V]) fun c7 => k1 i (gfree G i c1 c2 c3 c4) a c5 c6 c7
  -- the path for an empty cell or a false first bit
  have ndp : forall (y : Nat -> List Bool), (forall i, Nat.beq i D = false -> y i = x i) -> (y D).length <= W ->
      Exists fun N => Exists fun y' => N <= (7 * Lx + 2) + ((6 * Lx + 3) + ((18 * ((Lx + 1) + Lv) + 12) + ((Lx + 1 + 1) + (W + 1)))) /\
        IRuns xs q N nd y (tB (Nat.beq u (binV (x Xr))) Yes No) y' /\ forall i, y' i = x i := by
    intro y ay hyD
    obtain ⟨N3, y3, b3, R3, a3, c3, t3, k3⟩ := copy_run xs q nd Xr T (G + 2) (nd + 12) he.cx (d.gX 2 l2 u2) (d.gT 2 l2 u2) d.XT
      (hcd' _ _ d.XT) (hcd' _ _ (d.gX 2 l2 u2)) (x Xr) [] y (ay Xr d.XD) (by rw [ay T d.TD]; exact hT0)
      (by rw [ay _ (hcd' _ _ (d.gD 2 l2 u2))]; exact g2)
    rw [app_nil2] at c3
    obtain ⟨N4, y4, b4, R4, c4, t4, k4⟩ := iinc_run xs q (nd + 12) T (G + 2) he.ic (d.gT 2 l2 u2) (x Xr) y3 c3 t3
    have a4 : forall i, Nat.beq i T = false -> Nat.beq i (G + 2) = false -> Nat.beq i D = false -> y4 i = x i := fun i a b c =>
      split i Xr (fun e => by rw [e, k4 Xr d.XT (d.gX 2 l2 u2), a3]) fun f => by
        rw [k4 i a b, k3 i f a b, ay i c]
    obtain ⟨N5, y5, b5, R5, e5⟩ := eq_id xs q (nd + 19) T V (G + 1) (G + 4) (G + 2) m2 hN mN he.eN (hcd' _ _ d.VT)
      (d.gT 1 l1 u1) (d.gT 4 l4 u4) (d.gT 2 l2 u2) (d.gV 1 l1 u1) (d.gV 4 l4 u4) (d.gV 2 l2 u2) g12 g1t g2t y4
      (by rw [a4 _ (hcd' _ _ (d.gT 1 l1 u1)) g1t (hcd' _ _ (d.gD 1 l1 u1))]; exact g1)
      (by rw [a4 _ (hcd' _ _ (d.gT 4 l4 u4)) g2t (hcd' _ _ (d.gD 4 l4 u4))]; exact g4) t4
    have vT : binV (y4 T) = binV (x Xr) + 1 := by rw [c4]; exact Found.Pnp779.binV_inc (x Xr)
    have vV : binV (y4 V) = u + 1 := by rw [a4 V d.VT (d.gV 2 l2 u2) d.VD]; exact hv
    have bb : Nat.beq (binV (y4 T)) (binV (y4 V)) = Nat.beq u (binV (x Xr)) := by
      rw [vT, vV]; exact beq_comm _ _
    rw [bb] at R5
    have lT : (y4 T).length <= Lx + 1 := by rw [c4]; exact Nat.le_trans (Found.Pnp804.len_incL _) (Nat.add_le_add_right hLx 1)
    have lV : (y4 V).length <= Lv := by rw [a4 V d.VT (d.gV 2 l2 u2) d.VD]; exact hLv
    have lD : (y4 D).length <= W := by rw [k4 D (hcd' _ _ d.TD) (d.gD 2 l2 u2), k3 D (hcd' _ _ d.XD) (hcd' _ _ d.TD) (d.gD 2 l2 u2)]; exact hyD
    have fin : forall (a b F : Nat), ClrAt q a T b -> ClrAt q b D F -> IRuns xs q N5 (nd + 19) y4 a y5 ->
        Exists fun N => Exists fun y' => N <= (7 * Lx + 2) + ((6 * Lx + 3) + ((18 * ((Lx + 1) + Lv) + 12) + ((Lx + 1 + 1) + (W + 1)))) /\
          IRuns xs q N nd y F y' /\ forall i, y' i = x i := by
      intro a b F ca cb R5'
      obtain ⟨y6, R6, w6, k6⟩ := clr_run xs q a T b ca (y5 T) y5 rfl
      obtain ⟨y7, R7, w7, k7⟩ := clr_run xs q b D F cb (y6 D) y6 rfl
      refine ⟨N3 + (N4 + (N5 + ((y5 T).length + 1 + ((y6 D).length + 1)))), y7, ?_,
        iruns_seq xs q N3 _ _ _ _ _ _ _ R3 (iruns_seq xs q N4 _ _ _ _ _ _ _ R4 (iruns_seq xs q N5 _ _ _ _ _ _ _ R5'
          (iruns_seq xs q _ _ _ _ _ _ _ _ R6 R7))), ?_⟩
      · rw [e5 T, k6 D (hcd' _ _ d.TD), e5 D]
        refine Nat.add_le_add (Nat.le_trans b3 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 hLx) 2))
          (Nat.add_le_add (Nat.le_trans b4 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans (Found.Pnp804.lead_le _) hLx)) 3))
          (Nat.add_le_add (Nat.le_trans b5 (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.add_le_add lT lV)) 12))
          (Nat.add_le_add (Nat.add_le_add_right lT 1) (Nat.add_le_add_right lD 1))))
      · intro i
        exact split i D (fun e => by rw [e, w7, hD]) fun c =>
          split i T (fun e => by rw [e, k7 T d.TD, w6, hT0]) fun f =>
          split i (G + 2) (fun e => by rw [e, k7 _ (hcd' _ _ (d.gD 2 l2 u2)), k6 _ (hcd' _ _ (d.gT 2 l2 u2)), e5, t4, g2]) fun g => by
            rw [k7 i c, k6 i f, e5 i]; exact a4 i f g c
    cases hb : Nat.beq u (binV (x Xr)) with
    | true => rw [hb] at R5; exact fin hN hN2 Yes he.n1 he.n2 R5
    | false => rw [hb] at R5; exact fin mN mN2 No he.o1 he.o2 R5
  -- the path for a true first bit
  have trp : forall (y : Nat -> List Bool) (r : List Bool), (forall i, Nat.beq i D = false -> y i = x i) -> y D = r -> r.length <= W ->
      Exists fun N => Exists fun y' => N <= (18 * (W + Lx) + 12) + (W + 1) /\
        IRuns xs q N tr y (tB (Nat.beq (binV r) (binV (x Xr))) Yes No) y' /\ forall i, y' i = x i := by
    intro y r ay hyD hr
    obtain ⟨N5, y5, b5, R5, e5⟩ := eq_id xs q tr D Xr (G + 1) (G + 4) (G + 2) m1 hT mT he.eT (hcd' _ _ d.XD)
      (d.gD 1 l1 u1) (d.gD 4 l4 u4) (d.gD 2 l2 u2) (d.gX 1 l1 u1) (d.gX 4 l4 u4) (d.gX 2 l2 u2) g12 g1t g2t y
      (by rw [ay _ (hcd' _ _ (d.gD 1 l1 u1))]; exact g1) (by rw [ay _ (hcd' _ _ (d.gD 4 l4 u4))]; exact g4)
      (by rw [ay _ (hcd' _ _ (d.gD 2 l2 u2))]; exact g2)
    rw [hyD, ay Xr d.XD] at R5 b5
    have fin : forall (F : Nat), ClrAt q (tB (Nat.beq (binV r) (binV (x Xr))) hT mT) D F ->
        tB (Nat.beq (binV r) (binV (x Xr))) Yes No = F ->
        Exists fun N => Exists fun y' => N <= (18 * (W + Lx) + 12) + (W + 1) /\
          IRuns xs q N tr y (tB (Nat.beq (binV r) (binV (x Xr))) Yes No) y' /\ forall i, y' i = x i := by
      intro F cc eF
      obtain ⟨y6, R6, w6, k6⟩ := clr_run xs q _ D F cc (y5 D) y5 rfl
      rw [eF]
      refine ⟨N5 + ((y5 D).length + 1), y6, ?_, iruns_seq xs q N5 _ _ _ _ _ _ _ R5 R6, ?_⟩
      · rw [e5 D, hyD]
        exact Nat.add_le_add (Nat.le_trans b5 (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.add_le_add hr hLx)) 12))
          (Nat.add_le_add_right hr 1)
      · intro i
        exact split i D (fun e => by rw [e, w6, hD]) fun c => by rw [k6 i c, e5 i]; exact ay i c
    cases hb : Nat.beq (binV r) (binV (x Xr)) with
    | true =>
      have h := fin Yes (by rw [hb]; exact he.cT) (by rw [hb]; rfl)
      rw [hb] at h; exact h
    | false =>
      have h := fin No (by rw [hb]; exact he.cM) (by rw [hb]; rfl)
      rw [hb] at h; exact h
  have lc : (rdL xs k (binV (rA ps (Found.Pnp1385.bitsW W (u + 1)))) W []).length = W := Found.Pnp1339.len_rdL xs k _ W
  generalize hc : rdL xs k (binV (rA ps (Found.Pnp1385.bitsW W (u + 1)))) W [] = c at y1D lc
  have tot : forall N2, N2 <= (7 * Lx + 2) + ((6 * Lx + 3) + ((18 * ((Lx + 1) + Lv) + 12) + ((Lx + 1 + 1) + (W + 1)))) \/
      N2 <= (18 * (W + Lx) + 12) + (W + 1) -> N1 + (1 + N2) <= cellB Lv Lx W ps.length := by
    intro N2 h
    refine Nat.add_le_add (Nat.le_trans b1 (Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hLv W) _) 1))) (Nat.add_le_add_left ?_ 1)
    cases h with
    | inl h => exact Nat.le_trans h (Nat.le_add_right _ _)
    | inr h => exact Nat.le_trans h (Nat.le_add_left _ _)
  cases c with
  | nil =>
    have R2 : IRuns xs q 1 e1 y1 nd y1 := irun1_pop_nil xs q e1 D nd nd tr he.pp y1 y1D
    obtain ⟨N3, y3, b3, R3, e3⟩ := ndp y1 a1 (by rw [y1D]; exact Nat.zero_le _)
    exact ⟨N1 + (1 + N3), y3, tot N3 (Or.inl b3), iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q 1 N3 _ _ _ _ _ _ R2 R3), e3⟩
  | cons b r =>
    have R2 := irun1_pop_cons xs q e1 D nd nd tr he.pp y1 b r y1D
    have ar : forall i, Nat.beq i D = false -> upd y1 D r i = x i := fun i a => by rw [upd_other y1 D i r a]; exact a1 i a
    have rl : r.length <= W := by rw [<- lc]; exact Nat.le_succ _
    cases b with
    | false =>
      obtain ⟨N3, y3, b3, R3, e3⟩ := ndp (upd y1 D r) ar (by rw [upd_same]; exact rl)
      exact ⟨N1 + (1 + N3), y3, tot N3 (Or.inl b3), iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q 1 N3 _ _ _ _ _ _ R2 R3), e3⟩
    | true =>
      obtain ⟨N3, y3, b3, R3, e3⟩ := trp (upd y1 D r) r ar (upd_same y1 D r) rl
      exact ⟨N1 + (1 + N3), y3, tot N3 (Or.inr b3), iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q 1 N3 _ _ _ _ _ _ R2 R3), e3⟩

end Found.Pnp2137

#print axioms Found.Pnp2137.cell_run
