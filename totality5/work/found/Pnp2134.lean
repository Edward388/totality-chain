/-
  T330 piece 2134. found/Pnp2134 -- the J test (route (a)-2, concrete checker H10 step (v), part (E6) F5
  (b)). The cone test needs J v = jOff (jAny xs k P W nJ) v (Pnp1777, Pnp1466): v is a nonzero node of the
  table. JTestAt first compares X with an empty register (v = 0 goes to No), copies the table position
  from Pt into the pointer G + 3 and the count from Nj into the counter Cc, runs the loop JLoopAt
  (Pnp2133), and on either exit clears D, Cc and G + 3 (clear3). jtest_run: the run ends at
  tB (jOff (jAny xs k P W nJ) (binV (x X))) Yes No and leaves every register as it was, within jtB steps.

  gfree, Clr3At, clear3, JTestAt, JTDis, jtB, jtest_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2133

namespace Found.Pnp2134

set_option autoImplicit false

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1466 (jAny)
open Found.Pnp1777 (jOff)
open Found.Pnp2098 (ltB)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2125 (lt_id split)
open Found.Pnp2121 (gg)
open Found.Pnp2133 (anyR jany_split JLoopAt JDis rB jloop_run)

theorem gfree (G i : Nat) (h1 : Nat.beq i (G + 1) = false) (h2 : Nat.beq i (G + 2) = false) (h3 : Nat.beq i (G + 3) = false)
    (h4 : Nat.beq i (G + 4) = false) : forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false
  | 0, a, _ => absurd a (Nat.not_succ_le_zero 0)
  | 1, _, _ => h1
  | 2, _, _ => h2
  | 3, _, _ => h3
  | 4, _, _ => h4
  | _ + 5, _, b => absurd b (Nat.not_succ_le_self 4 |> fun h => fun e => h (Nat.le_trans (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))))) e))

structure Clr3At (q : List IIns) (o D Cc P3 e1 e2 F : Nat) : Prop where
  a : ClrAt q o D e1
  b : ClrAt q e1 Cc e2
  c : ClrAt q e2 P3 F

theorem clear3 (xs : List (List Bool)) (q : List IIns) (o D Cc P3 e1 e2 F : Nat) (he : Clr3At q o D Cc P3 e1 e2 F)
    (hDC : Nat.beq D Cc = false) (hDP : Nat.beq D P3 = false) (hCP : Nat.beq Cc P3 = false) (x : Nat -> List Bool) :
    Exists fun y => IRuns xs q ((x D).length + 1 + ((x Cc).length + 1 + ((x P3).length + 1))) o x F y /\
      y D = [] /\ y Cc = [] /\ y P3 = [] /\
      forall i, Nat.beq i D = false -> Nat.beq i Cc = false -> Nat.beq i P3 = false -> y i = x i := by
  obtain ⟨y1, R1, a1, k1⟩ := clr_run xs q o D e1 he.a (x D) x rfl
  obtain ⟨y2, R2, a2, k2⟩ := clr_run xs q e1 Cc e2 he.b (x Cc) y1 (k1 Cc (hcd' _ _ hDC))
  obtain ⟨y3, R3, a3, k3⟩ := clr_run xs q e2 P3 F he.c (x P3) y2 (by rw [k2 P3 (hcd' _ _ hCP), k1 P3 (hcd' _ _ hDP)])
  refine ⟨y3, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 R3), ?_, ?_, a3, ?_⟩
  · rw [k3 D hDP, k2 D hDC]; exact a1
  · rw [k3 Cc hCP]; exact a2
  · intro i a b c
    rw [k3 i c, k2 i b, k1 i a]

structure JTestAt (q : List IIns) (o k Sw G D X Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 Yes No : Nat) : Prop where
  z0 : LtCpAt q o Z X (G + 1) (G + 4) (G + 2) (o + 37) No
  c1 : CopyAt q (o + 37) Pt (G + 3) (G + 2) (o + 49)
  c2 : CopyAt q (o + 49) Nj Cc (G + 2) (o + 61)
  lp : JLoopAt q (o + 61) k Sw G D X Cc nx a2 hit F0
  ch : Clr3At q hit D Cc (G + 3) h1 h2 Yes
  cf : Clr3At q F0 D Cc (G + 3) f1 f2 No

structure JTDis (G Sw D X Cc Z Pt Nj : Nat) : Prop where
  j : JDis G Sw D X Cc
  gZ : forall j, 1 <= j -> j <= 4 -> Nat.beq Z (G + j) = false
  gP : forall j, 1 <= j -> j <= 4 -> Nat.beq Pt (G + j) = false
  gN : forall j, 1 <= j -> j <= 4 -> Nat.beq Nj (G + j) = false
  ZX : Nat.beq Z X = false
  PC : Nat.beq Pt Cc = false
  PD : Nat.beq Pt D = false
  PN : Nat.beq Pt Nj = false
  NC : Nat.beq Nj Cc = false
  ND : Nat.beq Nj D = false
  PX : Nat.beq Pt X = false
  NX : Nat.beq Nj X = false
  PS : Nat.beq Pt Sw = false
  NS : Nat.beq Nj Sw = false

def jtB (W Lp B nJ : Nat) : Nat :=
  9 * B + 6 + ((7 * Lp + 2) + ((7 * nJ + 2) + ((nJ * rB W Lp B + 1) + ((W + 1) + ((nJ + 1) + (Lp + 1))))))

theorem jtest_run (xs : List (List Bool)) (q : List IIns) (o k Sw G D X Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 Yes No : Nat)
    (he : JTestAt q o k Sw G D X Cc Z Pt Nj nx a2 hit F0 h1 h2 f1 f2 Yes No) (d : JTDis G Sw D X Cc Z Pt Nj)
    (P W nJ Lp B : Nat) (x : Nat -> List Bool) (hZ : x Z = []) (hD : x D = []) (hC : x Cc = [])
    (g1 : x (G + 1) = []) (g2 : x (G + 2) = []) (g3 : x (G + 3) = []) (g4 : x (G + 4) = [])
    (hS : x Sw = onesL W) (hN : x Nj = onesL nJ) (hP : binV (x Pt) = P) (hL : (x Pt).length + nJ * W <= Lp)
    (hXB : (x X).length <= B) :
    Exists fun N => Exists fun y => N <= jtB W Lp B nJ /\
      IRuns xs q N o x (tB (jOff (jAny xs k P W nJ) (binV (x X))) Yes No) y /\ forall i, y i = x i := by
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
  have g32 : Nat.beq (G + 3) (G + 2) = false := gg G 3 2 (Nat.le_of_ble_eq_true rfl)
  have dj := d.j
  obtain ⟨N0, y0, b0, R0, e0⟩ := lt_id xs q o Z X (G + 1) (G + 4) (G + 2) (o + 37) No he.z0 d.ZX (d.gZ 1 l1 u1) (d.gZ 4 l4 u4)
    (d.gZ 2 l2 u2) (dj.gX 1 l1 u1) (dj.gX 4 l4 u4) (dj.gX 2 l2 u2) g12 g1t g2t x g1 g4 g2
  rw [hZ] at b0 R0
  have bb0 : N0 <= 9 * B + 6 := Nat.le_trans b0 (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (by
    show 0 + (x X).length <= B
    rw [Nat.zero_add]; exact hXB)) 6)
  have top0 : N0 <= jtB W Lp B nJ := Nat.le_trans bb0 (Nat.le_add_right _ _)
  cases hv : binV (x X) with
  | zero =>
    rw [hv] at R0
    exact ⟨N0, y0, top0, R0, e0⟩
  | succ u =>
    rw [hv] at R0
    have r0 : IRuns xs q N0 o x (o + 37) y0 := R0
    have xPl : (x Pt).length <= Lp := Nat.le_trans (Nat.le_add_right _ _) hL
    obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q (o + 37) Pt (G + 3) (G + 2) (o + 49) he.c1 (d.gP 2 l2 u2) g32
      (d.gP 3 l3 u3) (hcd' _ _ (d.gP 3 l3 u3)) (hcd' _ _ (d.gP 2 l2 u2)) (x Pt) [] y0 (by rw [e0]) (by rw [e0]; exact g3)
      (by rw [e0]; exact g2)
    rw [app_nil2] at c1
    have k1' : forall i, Nat.beq i Pt = false -> Nat.beq i (G + 3) = false -> Nat.beq i (G + 2) = false -> y1 i = x i :=
      fun i a b c => by rw [k1 i a b c, e0]
    obtain ⟨N2, y2, b2, R2, a2', c2, t2, k2⟩ := copy_run xs q (o + 49) Nj Cc (G + 2) (o + 61) he.c2 (d.gN 2 l2 u2) (dj.gC 2 l2 u2)
      d.NC (hcd' _ _ d.NC) (hcd' _ _ (d.gN 2 l2 u2)) (onesL nJ) [] y1
      (by rw [k1' Nj (hcd' _ _ d.PN) (d.gN 3 l3 u3) (d.gN 2 l2 u2)]; exact hN)
      (by rw [k1' Cc (hcd' _ _ d.PC) (dj.gC 3 l3 u3) (dj.gC 2 l2 u2)]; exact hC) t1
    rw [app_nil2] at c2
    have k2' : forall i, Nat.beq i Nj = false -> Nat.beq i Cc = false -> Nat.beq i (G + 2) = false -> y2 i = y1 i := k2
    have y2G3 : y2 (G + 3) = x Pt := by rw [k2' _ (hcd' _ _ (d.gN 3 l3 u3)) (hcd' _ _ (dj.gC 3 l3 u3)) g32]; exact c1
    have e2 : forall i, Nat.beq i Pt = false -> Nat.beq i Nj = false -> Nat.beq i Cc = false -> Nat.beq i (G + 3) = false ->
        Nat.beq i (G + 2) = false -> y2 i = x i := fun i a b c f g => by rw [k2' i b c g, k1' i a f g]
    have xv : binV (y2 X) = u + 1 := by
      rw [e2 X (hcd' _ _ d.PX) (hcd' _ _ d.NX) dj.XC (dj.gX 3 l3 u3) (dj.gX 2 l2 u2)]; exact hv
    have xl : (y2 X).length <= B := by
      rw [e2 X (hcd' _ _ d.PX) (hcd' _ _ d.NX) dj.XC (dj.gX 3 l3 u3) (dj.gX 2 l2 u2)]; exact hXB
    have pv : binV (x Pt) = P + 0 * W := by rw [Nat.zero_mul, Nat.add_zero]; exact hP
    obtain ⟨N3, y3, R3, f3, d3, c3, p3, z1, z2, z4, b3⟩ := jloop_run xs q (o + 61) k Sw G D X Cc nx a2 hit F0 he.lp dj P W (u + 1)
      Lp B nJ 0 y2 (x Pt) c2 y2G3 pv hL
      (by rw [e2 D (hcd' _ _ d.PD) (hcd' _ _ d.ND) dj.DC (dj.gD 3 l3 u3) (dj.gD 2 l2 u2)]; exact hD)
      (by rw [e2 (G + 1) (hcd' _ _ (d.gP 1 l1 u1)) (hcd' _ _ (d.gN 1 l1 u1)) (hcd' _ _ (dj.gC 1 l1 u1))
          (hcd' _ _ (gg G 3 1 (Nat.le_of_ble_eq_true rfl))) (hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl)))]; exact g1)
      t2
      (by rw [e2 (G + 4) (hcd' _ _ (d.gP 4 l4 u4)) (hcd' _ _ (d.gN 4 l4 u4)) (hcd' _ _ (dj.gC 4 l4 u4))
          (gg G 4 3 (Nat.le_of_ble_eq_true rfl)) (gg G 4 2 (Nat.le_of_ble_eq_true rfl))]; exact g4)
      (by rw [e2 Sw (hcd' _ _ d.PS) (hcd' _ _ d.NS) (hcd' _ _ dj.CS) (dj.gS 3 l3 u3) (dj.gS 2 l2 u2)]; exact hS)
      xv xl
    have vv : jOff (jAny xs k P W nJ) (u + 1) = anyR xs k P W (u + 1) 0 nJ := by
      show jAny xs k P W nJ (u + 1) = _
      have h := jany_split xs k P W (u + 1) nJ 0
      rw [Nat.zero_add] at h
      rw [h]
      rfl
    rw [vv]
    have fin : forall (E e1 e2' T : Nat), Clr3At q E D Cc (G + 3) e1 e2' T -> IRuns xs q N3 (o + 61) y2 E y3 ->
        Exists fun N => Exists fun y => N <= jtB W Lp B nJ /\ IRuns xs q N o x T y /\ forall i, y i = x i := by
      intro E e1 e2' T hc R3'
      obtain ⟨y4, R4, w1, w2, w3, k4⟩ := clear3 xs q E D Cc (G + 3) e1 e2' T hc dj.DC (dj.gD 3 l3 u3) (dj.gC 3 l3 u3) y3
      refine ⟨N0 + (N1 + (N2 + (N3 + _))), y4, ?_, iruns_seq xs q _ _ _ _ _ _ _ _ r0 (iruns_seq xs q _ _ _ _ _ _ _ _ R1
        (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3' R4))), ?_⟩
      · refine Nat.add_le_add bb0 (Nat.add_le_add (Nat.le_trans b1 (Nat.add_le_add_right (Nat.mul_le_mul_left 7 xPl) 2))
          (Nat.add_le_add (by rw [Found.Pnp1295.len_ones] at b2; exact b2) (Nat.add_le_add b3 ?_)))
        exact Nat.add_le_add (Nat.add_le_add_right d3 1) (Nat.add_le_add (Nat.add_le_add_right c3 1) (Nat.add_le_add_right p3 1))
      · have k43 : forall i, Nat.beq i D = false -> Nat.beq i Cc = false -> Nat.beq i (G + 3) = false -> y4 i = y2 i ->
            y4 i = y2 i := fun _ _ _ _ h => h
        intro i
        exact split i D (fun e => by rw [e, w1, hD]) fun a =>
          split i Cc (fun e => by rw [e, w2, hC]) fun b =>
          split i (G + 3) (fun e => by rw [e, w3, g3]) fun c =>
          split i (G + 1) (fun e => by rw [e, k4 _ (hcd' _ _ (dj.gD 1 l1 u1)) (hcd' _ _ (dj.gC 1 l1 u1))
              (hcd' _ _ (gg G 3 1 (Nat.le_of_ble_eq_true rfl))), z1, g1]) fun g1' =>
          split i (G + 2) (fun e => by rw [e, k4 _ (hcd' _ _ (dj.gD 2 l2 u2)) (hcd' _ _ (dj.gC 2 l2 u2)) (hcd' _ _ g32), z2, g2]) fun g2' =>
          split i (G + 4) (fun e => by rw [e, k4 _ (hcd' _ _ (dj.gD 4 l4 u4)) (hcd' _ _ (dj.gC 4 l4 u4))
              (gg G 4 3 (Nat.le_of_ble_eq_true rfl)), z4, g4]) fun g4' =>
          split i Pt (fun e => by
              rw [e, k4 Pt d.PD d.PC (d.gP 3 l3 u3), f3 Pt d.gP d.PD d.PC, k2' Pt d.PN d.PC (d.gP 2 l2 u2)]; exact a1) fun p =>
          split i Nj (fun e => by
              rw [e, k4 Nj d.ND d.NC (d.gN 3 l3 u3), f3 Nj d.gN d.ND d.NC, a2']; exact hN.symm) fun n => by
            rw [k4 i a b c, f3 i (gfree G i g1' g2' c g4') a b]
            exact e2 i p n b c g2'
    cases hb : anyR xs k P W (u + 1) 0 nJ with
    | true =>
      rw [hb] at R3
      exact fin hit h1 h2 Yes he.ch R3
    | false =>
      rw [hb] at R3
      exact fin F0 f1 f2 No he.cf R3

end Found.Pnp2134

#print axioms Found.Pnp2134.gfree
#print axioms Found.Pnp2134.clear3
#print axioms Found.Pnp2134.jtest_run
