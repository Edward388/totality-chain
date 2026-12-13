/-
  T330 piece 1418. found/Pnp1418 -- reading the own skeleton cell (route (a)-2, step (viii), PNP_MAP note
  91 progress 81, part (1)): the cell of node w and register r is read through three pointers made from
  the node number J = R + 6 and constant slot bits (Pnp1343). With the high and length chunks of width W
  (the width of the claim entries and lists) and the low chunk of width s, two supplies are used:
  R + 5 (W ones) and R + 12 (s ones). CpPtrAt q o k R c d e ps copies J onto R + 7 (copy temporary
  R + 8) and reads through slot bits ps with the supply R + c onto R + d. cpptr_run: R + d gets the
  bits at binV (rA ps p) of the supply's width, J and the supplies are kept, R + 1 .. R + 4, R + 7 and
  R + 8 are empty again, and every register other than R + 1 .. R + 4, R + 7, R + 8 and R + d is kept.
  OwnAt is three such reads onto R + 13, R + 14, R + 15; own_run gives the three chunks of the cell at
  the pointers of ps0, ps1, ps2, keeping every register below R or from R + 16 on).

  CpPtrAt, OwnAt; beqR, cpptr_run, fr16, own_run.
    * CpPtrAt, OwnAt; cpptr_run, own_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1417

namespace Found.Pnp1418

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA CopyAt copy_run)
open Found.Pnp1325 (nb)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1358 (PB)

structure CpPtrAt (q : List IIns) (o k R c d e a : Nat) (ps : List Bool) : Prop where
  cp : CopyAt q o (R + 6) (R + 7) (R + 8) a
  pt : PtrAt q a k (R + c) R (R + 7) (R + d) e ps

theorem beqR (R a b : Nat) (h : Nat.beq a b = false) : Nat.beq (R + a) (R + b) = false := nb R a b h

theorem cpptr_run (xs : List (List Bool)) (q : List IIns) (o k R c d e a : Nat) (ps : List Bool)
    (he : CpPtrAt q o k R c d e a ps)
    (hc : Nat.ble 5 c = true) (hd : Nat.ble 5 d = true)
    (c6 : Nat.beq c 6 = false) (c7 : Nat.beq c 7 = false) (c8 : Nat.beq c 8 = false)
    (d6 : Nat.beq d 6 = false) (d7 : Nat.beq d 7 = false) (d8 : Nat.beq d 8 = false) (cd : Nat.beq c d = false)
    (W : Nat) (p acc : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (hs : x (R + c) = onesL W) (h6 : x (R + 6) = p) (h7 : x (R + 7) = []) (h8 : x (R + 8) = []) (hD : x (R + d) = acc) :
    Exists fun N => Exists fun y => N <= (7 * p.length + 2) + PB ps p W /\ IRuns xs q N o x e y /\
      y (R + d) = rdL xs k (binV (rA ps p)) W acc /\ y (R + c) = onesL W /\ y (R + 6) = p /\
      y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false) -> Nat.beq i (R + 7) = false ->
        Nat.beq i (R + 8) = false -> Nat.beq i (R + d) = false -> y i = x i) := by
  have hG : forall c', Nat.ble 5 c' = true -> forall j, 1 <= j -> j <= 4 -> Nat.beq (R + c') (R + j) = false :=
    fun c' hc' j _ hj => Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true hc')) R)
  have gG : forall c', Nat.ble 5 c' = true -> forall j, 1 <= j -> j <= 4 -> Nat.beq (R + j) (R + c') = false :=
    fun c' hc' j h1 hj => hcd' _ _ (hG c' hc' j h1 hj)
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o (R + 6) (R + 7) (R + 8) a he.cp
    (nb R 6 8 rfl) (nb R 7 8 rfl) (nb R 6 7 rfl) (nb R 7 6 rfl) (nb R 8 6 rfl) p [] x h6 h7 h8
  have e7 : y1 (R + 7) = p := by rw [c1]; exact Found.Pnp1294.app_nil2 p
  have k1' : forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> Nat.beq i (R + 8) = false ->
      y1 i = x i := k1
  have y1g : forall j, 1 <= j -> j <= 4 -> y1 (R + j) = x (R + j) := fun j a b =>
    k1' _ (gG 6 rfl j a b) (gG 7 rfl j a b) (gG 8 rfl j a b)
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  obtain ⟨N2, y, b2, R2, s2, z1, z2, z3, z4, p2, d2, k2⟩ := ptr_run xs q a k (R + c) R (R + 7) (R + d) e ps he.pt
    (hG d hd) (beqR R c d cd) (hG c hc) (hG 7 rfl) (beqR R 7 d (Found.Pnp1289.hcd' _ _ d7)) (beqR R 7 c (Found.Pnp1289.hcd' _ _ c7)) W p acc y1
    (by rw [k1' _ (beqR R c 6 c6) (beqR R c 7 c7) (beqR R c 8 c8)]; exact hs)
    (by rw [y1g 1 l1 u1]; exact g1) (by rw [y1g 2 l2 u2]; exact g2) (by rw [y1g 3 l3 u3]; exact g3)
    (by rw [y1g 4 l4 u4]; exact g4) e7 (by rw [k1' _ (beqR R d 6 d6) (beqR R d 7 d7) (beqR R d 8 d8)]; exact hD)
  have k2' : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false) -> Nat.beq i (R + d) = false ->
      Nat.beq i (R + c) = false -> Nat.beq i (R + 7) = false -> y i = y1 i := k2
  refine ⟨N1 + N2, y, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2, d2, s2, ?_, z1, z2, z3, z4, p2, ?_, ?_⟩
  · rw [k2' _ (hG 6 rfl) (beqR R 6 d (Found.Pnp1289.hcd' _ _ d6)) (beqR R 6 c (Found.Pnp1289.hcd' _ _ c6)) (nb R 6 7 rfl)]; exact a1
  · rw [k2' _ (hG 8 rfl) (beqR R 8 d (Found.Pnp1289.hcd' _ _ d8)) (beqR R 8 c (Found.Pnp1289.hcd' _ _ c8)) (nb R 8 7 rfl)]; exact t1
  · intro i hG' h7' h8' hd'
    cases hb : Nat.beq i (R + c) with
    | true =>
      have e : i = R + c := Nat.eq_of_beq_eq_true hb
      rw [e, s2, hs]
    | false =>
      cases hb6 : Nat.beq i (R + 6) with
      | true =>
        have e : i = R + 6 := Nat.eq_of_beq_eq_true hb6
        rw [e, k2' _ (hG 6 rfl) (beqR R 6 d (Found.Pnp1289.hcd' _ _ d6)) (beqR R 6 c (Found.Pnp1289.hcd' _ _ c6)) (nb R 6 7 rfl), a1, h6]
      | false =>
        rw [k2' i hG' hd' hb h7', k1' i hb6 h7' h8']

structure OwnAt (q : List IIns) (o k R a1 e1 a2 e2 a3 e : Nat) (ps0 ps1 ps2 : List Bool) : Prop where
  r0 : CpPtrAt q o k R 12 13 e1 a1 ps0
  r1 : CpPtrAt q e1 k R 5 14 e2 a2 ps1
  r2 : CpPtrAt q e2 k R 5 15 e a3 ps2

theorem fr16 (R i k : Nat) (hk : Nat.ble (k + 1) 16 = true) (h : i < R \/ R + 16 <= i) : Nat.beq i (R + k) = false := by
  cases h with
  | inl hl => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hl (Nat.le_add_right R k))
  | inr hr => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true hk) R) hr)

/-- Reading the own skeleton cell through three pointers. -/
theorem own_run (xs : List (List Bool)) (q : List IIns) (o k R a1 e1 a2 e2 a3 e : Nat) (ps0 ps1 ps2 : List Bool)
    (he : OwnAt q o k R a1 e1 a2 e2 a3 e ps0 ps1 ps2) (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = []) :
    Exists fun N => Exists fun y =>
      N <= (7 * p.length + 2) + PB ps0 p s + ((7 * p.length + 2) + PB ps1 p W) + ((7 * p.length + 2) + PB ps2 p W) /\
      IRuns xs q N o x e y /\
      y (R + 13) = rdL xs k (binV (rA ps0 p)) s [] /\ y (R + 14) = rdL xs k (binV (rA ps1 p)) W [] /\
      y (R + 15) = rdL xs k (binV (rA ps2 p)) W [] /\
      y (R + 5) = onesL W /\ y (R + 12) = onesL s /\ y (R + 6) = p /\
      y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
      (forall c, Nat.ble 9 c = true -> Nat.ble (c + 1) 12 = true -> y (R + c) = x (R + c)) /\
      (forall i, i < R \/ R + 16 <= i -> y i = x i) := by
  obtain ⟨N1, y1, b1, R1, d1, s1, j1, z1, z2, z3, z4, t7, t8, k1⟩ := cpptr_run xs q o k R 12 13 e1 a1 ps0 he.r0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl s p [] x g1 g2 g3 g4 h12 h6 h7 h8 h13
  have k1' : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false) -> Nat.beq i (R + 7) = false ->
      Nat.beq i (R + 8) = false -> Nat.beq i (R + 13) = false -> y1 i = x i := k1
  have hG : forall c', Nat.ble 5 c' = true -> forall j, 1 <= j -> j <= 4 -> Nat.beq (R + c') (R + j) = false :=
    fun c' hc' j _ hj => Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true hc')) R)
  have kc1 : forall c, Nat.ble 5 c = true -> Nat.beq c 7 = false -> Nat.beq c 8 = false -> Nat.beq c 13 = false ->
      y1 (R + c) = x (R + c) := fun c hc a b d => k1' _ (hG c hc) (nb R c 7 a) (nb R c 8 b) (nb R c 13 d)
  obtain ⟨N2, y2, b2, R2, d2, s2, j2, w1, w2, w3, w4, u7, u8, k2⟩ := cpptr_run xs q e1 k R 5 14 e2 a2 ps1 he.r1
    rfl rfl rfl rfl rfl rfl rfl rfl rfl W p [] y1 z1 z2 z3 z4 (by rw [kc1 5 rfl rfl rfl rfl]; exact h5) j1 t7 t8
    (by rw [kc1 14 rfl rfl rfl rfl]; exact h14)
  have k2' : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false) -> Nat.beq i (R + 7) = false ->
      Nat.beq i (R + 8) = false -> Nat.beq i (R + 14) = false -> y2 i = y1 i := k2
  have kc2 : forall c, Nat.ble 5 c = true -> Nat.beq c 7 = false -> Nat.beq c 8 = false -> Nat.beq c 14 = false ->
      y2 (R + c) = y1 (R + c) := fun c hc a b d => k2' _ (hG c hc) (nb R c 7 a) (nb R c 8 b) (nb R c 14 d)
  obtain ⟨N3, y, b3, R3, d3, s3, j3, v1, v2, v3, v4, x7, x8, k3⟩ := cpptr_run xs q e2 k R 5 15 e a3 ps2 he.r2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl W p [] y2 w1 w2 w3 w4 s2 j2 u7 u8
    (by rw [kc2 15 rfl rfl rfl rfl, kc1 15 rfl rfl rfl rfl]; exact h15)
  have k3' : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false) -> Nat.beq i (R + 7) = false ->
      Nat.beq i (R + 8) = false -> Nat.beq i (R + 15) = false -> y i = y2 i := k3
  have kc3 : forall c, Nat.ble 5 c = true -> Nat.beq c 7 = false -> Nat.beq c 8 = false -> Nat.beq c 15 = false ->
      y (R + c) = y2 (R + c) := fun c hc a b d => k3' _ (hG c hc) (nb R c 7 a) (nb R c 8 b) (nb R c 15 d)
  refine ⟨N1 + N2 + N3, y, Nat.add_le_add (Nat.add_le_add b1 b2) b3,
    iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3, ?_, ?_, d3, s3, ?_, j3,
    v1, v2, v3, v4, x7, x8, ?_, ?_⟩
  · rw [kc3 13 rfl rfl rfl rfl, kc2 13 rfl rfl rfl rfl]; exact d1
  · rw [kc3 14 rfl rfl rfl rfl]; exact d2
  · rw [kc3 12 rfl rfl rfl rfl, kc2 12 rfl rfl rfl rfl]; exact s1
  · intro c h9 h12
    have lo : forall d, Nat.ble (d + 1) 9 = true -> Nat.beq c d = false := fun d hd =>
      Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hd) (Nat.le_of_ble_eq_true h9))
    have hi' : forall d, Nat.ble 12 d = true -> Nat.beq c d = false := fun d hd =>
      Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h12) (Nat.le_of_ble_eq_true hd))
    have h5' : Nat.ble 5 c = true := Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 5 <= 9) (Nat.le_of_ble_eq_true h9))
    rw [kc3 c h5' (lo 7 rfl) (lo 8 rfl) (hi' 15 rfl), kc2 c h5' (lo 7 rfl) (lo 8 rfl) (hi' 14 rfl),
      kc1 c h5' (lo 7 rfl) (lo 8 rfl) (hi' 13 rfl)]
  · intro i hi
    have fj : forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false := fun j _ hj =>
      fr16 R i j (Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl)))) hi
    rw [k3' i fj (fr16 R i 7 rfl hi) (fr16 R i 8 rfl hi) (fr16 R i 15 rfl hi),
      k2' i fj (fr16 R i 7 rfl hi) (fr16 R i 8 rfl hi) (fr16 R i 14 rfl hi),
      k1' i fj (fr16 R i 7 rfl hi) (fr16 R i 8 rfl hi) (fr16 R i 13 rfl hi)]

end Found.Pnp1418

#print axioms Found.Pnp1418.beqR
#print axioms Found.Pnp1418.cpptr_run
#print axioms Found.Pnp1418.fr16
#print axioms Found.Pnp1418.own_run
