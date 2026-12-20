/-
  T330 piece 2121. found/Pnp2121 -- reading the claim cell of a last-toucher test (route (a)-2, concrete
  checker H10 step (v), part (E6) F4): CofAt copies the number j from register J onto G + 4, adds one
  (IIncAt, Pnp802), copies the width supply S onto the counter G + 1, takes the top W bits onto P
  (TkAt, Pnp1295), clears G + 4 and G + 1, and reads W bits through the pointer built from P and the
  constant bits ps (PtrAt, Pnp1343). cof_run: from j in J, W ones in S, P and G + 1 .. G + 4 empty, the
  run ends at e with D holding rdL xs k (binV (rA ps (bitsW W (binV j + 1)))) W acc -- with ps the claim
  pointer bits of the register and slot this is the cell decoded by Cof (Pnp1471) -- J and S kept, P and
  G + 1 .. G + 4 empty, every other register kept, within 64 (|j| + W + |ps| + 1) steps.

  tk_le, gg, ptr_b, sum7, CofAt, cof_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2120
import found.Pnp802
import found.Pnp804

namespace Found.Pnp2121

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
open Found.Pnp802 (IIncAt iinc_run)

theorem tk_le : forall (m : Nat) (l : List Bool), (tk m l).length <= m
  | 0, _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | m + 1, _ :: l => Nat.succ_le_succ (tk_le m l)

theorem gg (G a b : Nat) (h : b < a) : Nat.beq (G + a) (G + b) = false :=
  Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left h G)

theorem ptr_b (pl W Ps : Nat) (h : pl <= W) :
    7 * pl + 2 + Ps + (21 * W + 3 + 6 * (pl + Ps)) + (pl + Ps + W + 1) + (pl + 1) <= 37 * W + 8 * Ps + 7 := by
  have e1 : 7 * pl + 2 + Ps + (21 * W + 3 + 6 * (pl + Ps)) + (pl + Ps + W + 1) + (pl + 1) = 15 * pl + (22 * W + 8 * Ps + 7) := by lib_nat
  have e2 : 37 * W + 8 * Ps + 7 = 15 * W + (22 * W + 8 * Ps + 7) := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 15 h) _

theorem sum7 (L W Ps a1 a2 a3 a4 a5 a6 a7 : Nat) (h1 : a1 <= 7 * L + 2) (h2 : a2 <= 6 * L + 3) (h3 : a3 <= 7 * W + 2)
    (h4 : a4 <= 8 * W + 3) (h5 : a5 <= L + 2) (h6 : a6 <= W + 1) (h7 : a7 <= 37 * W + 8 * Ps + 7) :
    a1 + (a2 + (a3 + (a4 + (a5 + (a6 + a7))))) <= 64 * (L + W + Ps + 1) := by
  have s := Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 (Nat.add_le_add h5 (Nat.add_le_add h6 h7)))))
  have e : 64 * (L + W + Ps + 1) = (7 * L + 2) + ((6 * L + 3) + ((7 * W + 2) + ((8 * W + 3) + ((L + 2) + ((W + 1) +
      (37 * W + 8 * Ps + 7)))))) + (50 * L + 11 * W + 56 * Ps + 44) := by lib_nat
  rw [e]
  exact Nat.le_trans s (Nat.le_add_right _ _)

structure CofAt (q : List IIns) (o k S G J P D e : Nat) (ps : List Bool) : Prop where
  cp1 : CopyAt q o J (G + 4) (G + 2) (o + 12)
  inc : IIncAt q (o + 12) (G + 4) (G + 2)
  cp2 : CopyAt q (o + 19) S (G + 1) (G + 2) (o + 31)
  tk : TkAt q (o + 31) (G + 1) (G + 4) P (G + 2) (o + 44)
  c4 : ClrAt q (o + 44) (G + 4) (o + 45)
  c1 : ClrAt q (o + 45) (G + 1) (o + 46)
  pt : PtrAt q (o + 46) k S G P D e ps

theorem cof_run (xs : List (List Bool)) (q : List IIns) (o k S G J P D e : Nat) (ps : List Bool) (he : CofAt q o k S G J P D e ps)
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
      y D = rdL xs k (binV (rA ps (Found.Pnp1385.bitsW W (binV l + 1)))) W acc /\ y J = l /\ y S = onesL W /\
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
  -- 2: add one
  obtain ⟨N2, y2, b2, R2, c2, t2, k2⟩ := iinc_run xs q (o + 12) (G + 4) (G + 2) he.inc g42 l y1 c1 t1
  -- 3: copy the width onto the counter G + 1
  have y2S : y2 S = onesL W := by
    rw [k2 S (hS 4 l4 u4) (hS 2 l2 u2), k1 S (hcd' _ _ hJS) (hS 4 l4 u4) (hS 2 l2 u2)]; exact h0
  have y2G1 : y2 (G + 1) = [] := by
    rw [k2 (G + 1) (hcd' _ _ g41) (hcd' _ _ g21), k1 (G + 1) (hcd' _ _ (hJ 1 l1 u1)) (hcd' _ _ g41) (hcd' _ _ g21)]; exact h1
  obtain ⟨N3, y3, b3, R3, a3, c3, t3, k3⟩ := copy_run xs q (o + 19) S (G + 1) (G + 2) (o + 31) he.cp2 (hS 2 l2 u2) (hcd' _ _ g21) (hS 1 l1 u1)
    (hcd' _ _ (hS 1 l1 u1)) (hcd' _ _ (hS 2 l2 u2)) (onesL W) [] y2 y2S y2G1 t2
  rw [Found.Pnp1294.app_nil2] at c3
  -- 4: the top W bits onto P
  have y3G4 : y3 (G + 4) = incL l := by
    rw [k3 (G + 4) (hcd' _ _ (hS 4 l4 u4)) g41 g42]; exact c2
  have y3P : y3 P = [] := by
    rw [k3 P hPS (hP 1 l1 u1) (hP 2 l2 u2), k2 P (hP 4 l4 u4) (hP 2 l2 u2), k1 P (hcd' _ _ hJP) (hP 4 l4 u4) (hP 2 l2 u2)]; exact hp
  obtain ⟨N4, y4, b4, R4, i4, d4, t4, cl4, k4⟩ := tk_run xs q (o + 31) (G + 1) (G + 4) P (G + 2) (o + 44) he.tk g41 g21 (hcd' _ _ g42)
    (hcd' _ _ g21) g42 (hP 2 l2 u2) (hcd' _ _ (hP 4 l4 u4)) (hP 4 l4 u4) (hP 1 l1 u1) W (incL l) [] y3 c3 y3G4 y3P t3
  rw [Found.Pnp1294.app_nil2] at d4
  -- 5, 6: clear G + 4 and G + 1
  obtain ⟨y5, R5, e5, k5⟩ := clr_run xs q (o + 44) (G + 4) (o + 45) he.c4 (incL l) y4 i4
  have y5G1 : y5 (G + 1) = y4 (G + 1) := k5 (G + 1) (hcd' _ _ g41)
  obtain ⟨y6, R6, e6, k6⟩ := clr_run xs q (o + 45) (G + 1) (o + 46) he.c1 (y4 (G + 1)) y5 y5G1
  -- 7: read through the pointer
  have y6S : y6 S = onesL W := by
    rw [k6 S (hS 1 l1 u1), k5 S (hS 4 l4 u4), k4 S (hS 1 l1 u1) (hS 4 l4 u4) (hcd' _ _ hPS) (hS 2 l2 u2)]; exact a3
  have y6G2 : y6 (G + 2) = [] := by rw [k6 (G + 2) g21, k5 (G + 2) (hcd' _ _ g42)]; exact t4
  have y6G3 : y6 (G + 3) = [] := by
    rw [k6 (G + 3) g31, k5 (G + 3) (hcd' _ _ g43), k4 (G + 3) g31 (hcd' _ _ g43) (hcd' _ _ (hP 3 l3 u3)) g32,
      k3 (G + 3) (hcd' _ _ (hS 3 l3 u3)) g31 g32, k2 (G + 3) (hcd' _ _ g43) g32,
      k1 (G + 3) (hcd' _ _ (hJ 3 l3 u3)) (hcd' _ _ g43) g32]; exact h3
  have y6G4 : y6 (G + 4) = [] := by rw [k6 (G + 4) g41]; exact e5
  have y6P : y6 P = tk W (incL l) := by
    rw [k6 P (hP 1 l1 u1), k5 P (hP 4 l4 u4)]; exact d4
  have y6D : y6 D = acc := by
    rw [k6 D (hD 1 l1 u1), k5 D (hD 4 l4 u4), k4 D (hD 1 l1 u1) (hD 4 l4 u4) (hcd' _ _ hPD) (hD 2 l2 u2),
      k3 D (hcd' _ _ hSD) (hD 1 l1 u1) (hD 2 l2 u2), k2 D (hD 4 l4 u4) (hD 2 l2 u2),
      k1 D (hcd' _ _ hJD) (hD 4 l4 u4) (hD 2 l2 u2)]; exact hd
  obtain ⟨N7, y7, b7, R7, s7, z1, z2, z3, z4, zP, zD, k7⟩ := ptr_run xs q (o + 46) k S G P D e ps he.pt hD hSD hS hP hPD hPS
    W (tk W (incL l)) acc y6 y6S e6 y6G2 y6G3 y6G4 y6P y6D
  have yJ6 : y6 J = l := by
    rw [k6 J (hJ 1 l1 u1), k5 J (hJ 4 l4 u4), k4 J (hJ 1 l1 u1) (hJ 4 l4 u4) hJP (hJ 2 l2 u2),
      k3 J hJS (hJ 1 l1 u1) (hJ 2 l2 u2), k2 J (hJ 4 l4 u4) (hJ 2 l2 u2)]; exact a1
  refine ⟨N1 + (N2 + (N3 + (N4 + ((incL l).length + 1 + ((y4 (G + 1)).length + 1 + N7))))), y7, ?_, ?_, ?_, ?_, s7, zP,
    z1, z2, z3, z4, ?_⟩
  · have h2' : N2 <= 6 * l.length + 3 := Nat.le_trans b2 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Found.Pnp804.lead_le l)) 3)
    have h3' : N3 <= 7 * W + 2 := by rw [Found.Pnp1295.len_ones W] at b3; exact b3
    have h4' : N4 <= 8 * W + 3 := by
      have e : 8 * W + 3 = 4 * W + 4 * W + 3 := by lib_nat
      rw [e]; exact Nat.le_trans b4 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (tk_le W (incL l))) _) 3)
    have h5' : (incL l).length + 1 <= l.length + 2 := Nat.add_le_add_right (Found.Pnp804.len_incL l) 1
    have h6' : (y4 (G + 1)).length + 1 <= W + 1 := Nat.add_le_add_right cl4 1
    have h7' : N7 <= 37 * W + 8 * ps.length + 7 := Nat.le_trans b7 (ptr_b _ W ps.length (tk_le W (incL l)))
    exact sum7 l.length W ps.length _ _ _ _ _ _ _ b1 h2' h3' h4' h5' h6' h7'
  · exact iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2 (iruns_seq xs q N3 _ _ _ _ _ _ _ R3
      (iruns_seq xs q N4 _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6 R7)))))
  · rw [zD, Found.Pnp2120.cof_addr ps l W]
  · rw [k7 J hJ hJD hJS hJP]; exact yJ6
  · intro i hG hiD hiS hiP hiJ
    rw [k7 i hG hiD hiS hiP, k6 i (hG 1 l1 u1), k5 i (hG 4 l4 u4), k4 i (hG 1 l1 u1) (hG 4 l4 u4) hiP (hG 2 l2 u2),
      k3 i hiS (hG 1 l1 u1) (hG 2 l2 u2), k2 i (hG 4 l4 u4) (hG 2 l2 u2), k1 i hiJ (hG 4 l4 u4) (hG 2 l2 u2)]

end Found.Pnp2121

#print axioms Found.Pnp2121.tk_le
#print axioms Found.Pnp2121.gg
#print axioms Found.Pnp2121.ptr_b
#print axioms Found.Pnp2121.sum7
#print axioms Found.Pnp2121.cof_run
