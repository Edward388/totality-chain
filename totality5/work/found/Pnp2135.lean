/-
  T330 piece 2135. found/Pnp2135 -- reading the claim cell at a node (route (a)-2, concrete checker H10
  step (v), part (E6) F5 (c)). The cone test asks whether x is in the predecessor list of a node v = u + 1
  (mem_prP, Pnp2131), which reads the claim cells Cof (u + 1) r e, so the address is taken from v itself.
  Cof0At is CofAt (Pnp2121) without the increment: it copies v from J onto G + 4, copies the width supply,
  takes the top W bits onto P (TkAt), clears G + 4 and G + 1 and reads W bits through the pointer. cof0_run:
  D ends holding rdL xs k (binV (rA ps (bitsW W (binV l)))) W acc, J and S kept, P and G + 1 .. G + 4 empty,
  every other register kept, within 64 (|l| + W + |ps| + 1) steps.

  Cof0At, cof0_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2121

namespace Found.Pnp2135

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL incL lead Keep)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (CopyAt copy_run rA)
open Found.Pnp1295 (TkAt tk_run)
open Found.Pnp1234 (tk)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp2121 (tk_le gg ptr_b sum7)

structure Cof0At (q : List IIns) (o k S G J P D e : Nat) (ps : List Bool) : Prop where
  cp1 : CopyAt q o J (G + 4) (G + 2) (o + 12)
  cp2 : CopyAt q (o + 12) S (G + 1) (G + 2) (o + 24)
  tk : TkAt q (o + 24) (G + 1) (G + 4) P (G + 2) (o + 37)
  c4 : ClrAt q (o + 37) (G + 4) (o + 38)
  c1 : ClrAt q (o + 38) (G + 1) (o + 39)
  pt : PtrAt q (o + 39) k S G P D e ps

theorem cof0_run (xs : List (List Bool)) (q : List IIns) (o k S G J P D e : Nat) (ps : List Bool) (he : Cof0At q o k S G J P D e ps)
    (hJ : forall j, 1 <= j -> j <= 4 -> Nat.beq J (G + j) = false)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false)
    (hJP : Nat.beq J P = false) (hJS : Nat.beq J S = false) (hJD : Nat.beq J D = false)
    (hSD : Nat.beq S D = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (W : Nat) (l acc : List Bool) (x : Nat -> List Bool)
    (hl : x J = l) (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = []) (hd : x D = acc) :
    Exists fun N => Exists fun y => N <= 64 * (l.length + W + ps.length + 1) /\ IRuns xs q N o x e y /\
      y D = rdL xs k (binV (rA ps (Found.Pnp1385.bitsW W (binV l)))) W acc /\ y J = l /\ y S = onesL W /\
      y P = [] /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\ y (G + 4) = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
        Nat.beq i S = false -> Nat.beq i P = false -> Nat.beq i J = false -> y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  have g42 : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
  have g41 : Nat.beq (G + 4) (G + 1) = false := gg G 4 1 (Nat.le_of_ble_eq_true rfl)
  have g21 : Nat.beq (G + 2) (G + 1) = false := gg G 2 1 (Nat.le_of_ble_eq_true rfl)
  have g43 : Nat.beq (G + 4) (G + 3) = false := gg G 4 3 (Nat.le_of_ble_eq_true rfl)
  have g32 : Nat.beq (G + 3) (G + 2) = false := gg G 3 2 (Nat.le_of_ble_eq_true rfl)
  have g31 : Nat.beq (G + 3) (G + 1) = false := gg G 3 1 (Nat.le_of_ble_eq_true rfl)
  -- 1: copy j onto G + 4
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o J (G + 4) (G + 2) (o + 12) he.cp1 (hJ 2 l2 u2) g42 (hJ 4 l4 u4)
    (hcd' _ _ (hJ 4 l4 u4)) (hcd' _ _ (hJ 2 l2 u2)) l [] x hl h4 h2
  rw [Found.Pnp1294.app_nil2] at c1
  -- 3: copy the width onto the counter G + 1
  have y2S : y1 S = onesL W := by
    rw [k1 S (hcd' _ _ hJS) (hS 4 l4 u4) (hS 2 l2 u2)]; exact h0
  have y2G1 : y1 (G + 1) = [] := by
    rw [k1 (G + 1) (hcd' _ _ (hJ 1 l1 u1)) (hcd' _ _ g41) (hcd' _ _ g21)]; exact h1
  obtain ⟨N3, y3, b3, R3, a3, c3, t3, k3⟩ := copy_run xs q (o + 12) S (G + 1) (G + 2) (o + 24) he.cp2 (hS 2 l2 u2) (hcd' _ _ g21) (hS 1 l1 u1)
    (hcd' _ _ (hS 1 l1 u1)) (hcd' _ _ (hS 2 l2 u2)) (onesL W) [] y1 y2S y2G1 t1
  rw [Found.Pnp1294.app_nil2] at c3
  -- 4: the top W bits onto P
  have y3G4 : y3 (G + 4) = l := by
    rw [k3 (G + 4) (hcd' _ _ (hS 4 l4 u4)) g41 g42]; exact c1
  have y3P : y3 P = [] := by
    rw [k3 P hPS (hP 1 l1 u1) (hP 2 l2 u2), k1 P (hcd' _ _ hJP) (hP 4 l4 u4) (hP 2 l2 u2)]; exact hp
  obtain ⟨N4, y4, b4, R4, i4, d4, t4, cl4, k4⟩ := tk_run xs q (o + 24) (G + 1) (G + 4) P (G + 2) (o + 37) he.tk g41 g21 (hcd' _ _ g42)
    (hcd' _ _ g21) g42 (hP 2 l2 u2) (hcd' _ _ (hP 4 l4 u4)) (hP 4 l4 u4) (hP 1 l1 u1) W l [] y3 c3 y3G4 y3P t3
  rw [Found.Pnp1294.app_nil2] at d4
  -- 5, 6: clear G + 4 and G + 1
  obtain ⟨y5, R5, e5, k5⟩ := clr_run xs q (o + 37) (G + 4) (o + 38) he.c4 l y4 i4
  have y5G1 : y5 (G + 1) = y4 (G + 1) := k5 (G + 1) (hcd' _ _ g41)
  obtain ⟨y6, R6, e6, k6⟩ := clr_run xs q (o + 38) (G + 1) (o + 39) he.c1 (y4 (G + 1)) y5 y5G1
  -- 7: read through the pointer
  have y6S : y6 S = onesL W := by
    rw [k6 S (hS 1 l1 u1), k5 S (hS 4 l4 u4), k4 S (hS 1 l1 u1) (hS 4 l4 u4) (hcd' _ _ hPS) (hS 2 l2 u2)]; exact a3
  have y6G2 : y6 (G + 2) = [] := by rw [k6 (G + 2) g21, k5 (G + 2) (hcd' _ _ g42)]; exact t4
  have y6G3 : y6 (G + 3) = [] := by
    rw [k6 (G + 3) g31, k5 (G + 3) (hcd' _ _ g43), k4 (G + 3) g31 (hcd' _ _ g43) (hcd' _ _ (hP 3 l3 u3)) g32,
      k3 (G + 3) (hcd' _ _ (hS 3 l3 u3)) g31 g32,
      k1 (G + 3) (hcd' _ _ (hJ 3 l3 u3)) (hcd' _ _ g43) g32]; exact h3
  have y6G4 : y6 (G + 4) = [] := by rw [k6 (G + 4) g41]; exact e5
  have y6P : y6 P = tk W l := by
    rw [k6 P (hP 1 l1 u1), k5 P (hP 4 l4 u4)]; exact d4
  have y6D : y6 D = acc := by
    rw [k6 D (hD 1 l1 u1), k5 D (hD 4 l4 u4), k4 D (hD 1 l1 u1) (hD 4 l4 u4) (hcd' _ _ hPD) (hD 2 l2 u2),
      k3 D (hcd' _ _ hSD) (hD 1 l1 u1) (hD 2 l2 u2),
      k1 D (hcd' _ _ hJD) (hD 4 l4 u4) (hD 2 l2 u2)]; exact hd
  obtain ⟨N7, y7, b7, R7, s7, z1, z2, z3, z4, zP, zD, k7⟩ := ptr_run xs q (o + 39) k S G P D e ps he.pt hD hSD hS hP hPD hPS
    W (tk W l) acc y6 y6S e6 y6G2 y6G3 y6G4 y6P y6D
  have yJ6 : y6 J = l := by
    rw [k6 J (hJ 1 l1 u1), k5 J (hJ 4 l4 u4), k4 J (hJ 1 l1 u1) (hJ 4 l4 u4) hJP (hJ 2 l2 u2),
      k3 J hJS (hJ 1 l1 u1) (hJ 2 l2 u2)]; exact a1
  refine ⟨N1 + (N3 + (N4 + (l.length + 1 + ((y4 (G + 1)).length + 1 + N7)))), y7, ?_, ?_, ?_, ?_, s7, zP,
    z1, z2, z3, z4, ?_⟩
  · have h3' : N3 <= 7 * W + 2 := by rw [Found.Pnp1295.len_ones W] at b3; exact b3
    have h4' : N4 <= 8 * W + 3 := by
      have e : 8 * W + 3 = 4 * W + 4 * W + 3 := by lib_nat
      rw [e]; exact Nat.le_trans b4 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (tk_le W l)) _) 3)
    have h6' : (y4 (G + 1)).length + 1 <= W + 1 := Nat.add_le_add_right cl4 1
    have h7' : N7 <= 37 * W + 8 * ps.length + 7 := Nat.le_trans b7 (ptr_b _ W ps.length (tk_le W l))
    have s := sum7 l.length W ps.length _ 0 _ _ (l.length + 1) _ _ b1 (Nat.zero_le _) h3' h4' (Nat.le_succ _) h6' h7'
    rw [Nat.zero_add] at s
    exact s
  · exact iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N3 _ _ _ _ _ _ _ R3
      (iruns_seq xs q N4 _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6 R7))))
  · rw [zD, Found.Pnp2120.rA_congr ps _ _ (Found.Pnp2120.bw_tk W l)]
  · rw [k7 J hJ hJD hJS hJP]; exact yJ6
  · intro i hG hiD hiS hiP hiJ
    rw [k7 i hG hiD hiS hiP, k6 i (hG 1 l1 u1), k5 i (hG 4 l4 u4), k4 i (hG 1 l1 u1) (hG 4 l4 u4) hiP (hG 2 l2 u2),
      k3 i hiS (hG 1 l1 u1) (hG 2 l2 u2), k1 i hiJ (hG 4 l4 u4) (hG 2 l2 u2)]

end Found.Pnp2135

#print axioms Found.Pnp2135.cof0_run
