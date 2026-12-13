/-
  T330 piece 1434. found/Pnp1434 -- the head of the next item (route (a)-2, step (viii), PNP_MAP note
  91 progress 90): the universal value check (A) walks through the blocks of its list w; each item is
  a block number field followed by the records and readouts of that block. After the readouts of one
  block (OSt: the state Pnp1362 leaves on R .. R + 23, position value Q) and with the window part ready
  (WReady, Pnp1432), ItemHdAt empties R + 12 and copies the counter bound onesL m onto it from a fixed
  register M, empties R + 23 and V + 6 (V = R + 24), reads the block number field at the position
  onto R + 23 and copies it onto V + 6. item_hd: afterwards the work area is ready (Ready, Pnp1430)
  at Q + W for the new block number fN Q 0, and every register below R or from R + 92 on other than M
  is kept).

  OSt, ItemHdAt; item_hd.
    * OSt, ItemHdAt; item_hd.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1432

namespace Found.Pnp1434

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1430 (fN Ready)
open Found.Pnp1432 (WReady)
open Found.Pnp861 (ClrAt clr_run)

/-- The state the readouts leave on R .. R + 23. -/
structure OSt (R W : Nat) (x : Nat -> List Bool) (Q : Nat) : Prop where
  z : forall j, j <= 11 -> x (R + j) = []
  w13 : x (R + 13) = onesL W
  z14 : x (R + 14) = []
  z15 : x (R + 15) = []
  pos : binV (x (R + 16)) = Q
  z17 : x (R + 17) = []
  w18 : x (R + 18) = onesL W
  z19 : x (R + 19) = []
  z20 : x (R + 20) = []
  z21 : x (R + 21) = []
  z22 : x (R + 22) = []

structure ItemHdAt (q : List IIns) (o k R M a1 a2 a3 a4 e : Nat) : Prop where
  c12 : ClrAt q o (R + 12) a1
  cm : CopyAt q a1 M (R + 12) (R + 14) a2
  c23 : ClrAt q a2 (R + 23) a3
  c6 : ClrAt q a3 (R + 24 + 6) a4
  fl : FldsAt q a4 k (R + 13) (fun _ => R + 23) 1
  cv : CopyAt q (a4 + 25 * 1) (R + 23) (R + 24 + 6) (R + 24 + 64) e

theorem item_hd (xs : List (List Bool)) (q : List IIns) (o k R M a1 a2 a3 a4 e : Nat) (he : ItemHdAt q o k R M a1 a2 a3 a4 e)
    (hM : M < R \/ R + 92 <= M) (W m s Q : Nat) (jv : List Bool) (x : Nat -> List Bool)
    (os : OSt R W x Q) (wr : WReady R W s jv x) (xM : x M = onesL m) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\ Ready R W m s (fN xs k Q W 0) y (Q + 1 * W) /\
      (forall i, (i < R \/ R + 92 <= i) -> Nat.beq i M = false -> y i = x i) /\ y M = x M := by
  have mR : forall c, c < 92 -> Nat.beq M (R + c) = false /\ Nat.beq (R + c) M = false := fun c hc => by
    cases hM with
    | inl u => exact ⟨nb_lt _ _ (Nat.lt_of_lt_of_le u (Nat.le_add_right R c)), nb_gt _ _ (Nat.lt_of_lt_of_le u (Nat.le_add_right R c))⟩
    | inr u => exact ⟨nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) u), nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) u)⟩
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  -- 1. empty R + 12, copy onesL m onto it
  obtain ⟨y1, R1, z12, k1⟩ := clr_run xs q o (R + 12) a1 he.c12 (x (R + 12)) x rfl
  have m1 : y1 M = onesL m := (k1 M (mR 12 (L 12 rfl)).1).trans xM
  have t1 : y1 (R + 14) = [] := (k1 _ (nb R 14 12 rfl)).trans os.z14
  obtain ⟨N2, y2, _, R2, c2a, c2b, c2t, k2⟩ := copy_run xs q a1 M (R + 12) (R + 14) a2 he.cm (mR 14 (L 14 rfl)).1
    (nb R 12 14 rfl) (mR 12 (L 12 rfl)).1 (mR 12 (L 12 rfl)).2 (mR 14 (L 14 rfl)).2 (onesL m) [] y1 m1 z12 t1
  -- 2. empty R + 23 and V + 6
  obtain ⟨y3, R3, z23, k3⟩ := clr_run xs q a2 (R + 23) a3 he.c23 (y2 (R + 23)) y2 rfl
  obtain ⟨y4, R4, z6, k4⟩ := clr_run xs q a3 (R + 24 + 6) a4 he.c6 (y3 (R + 24 + 6)) y3 rfl
  -- frame of steps 1-2
  have K4 : forall i, Nat.beq i (R + 12) = false -> Nat.beq i M = false -> Nat.beq i (R + 14) = false ->
      Nat.beq i (R + 23) = false -> Nat.beq i (R + 24 + 6) = false -> y4 i = x i := fun i a b c d f => by
    rw [k4 i f, k3 i d, k2 i b a c, k1 i a]
  have vR : forall c, c < 24 -> Nat.beq (R + c) (R + 24 + 6) = false := fun c hc =>
    nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) (Nat.le_add_right _ 6))
  have KR : forall c, c < 24 -> Nat.beq c 12 = false -> Nat.beq c 14 = false -> Nat.beq c 23 = false ->
      y4 (R + c) = x (R + c) := fun c hc a b d =>
    K4 _ (nb R c 12 a) (mR c (Nat.lt_trans hc (Nat.le_of_ble_eq_true rfl))).2 (nb R c 14 b) (nb R c 23 d) (vR c hc)
  have l24 : forall c, Nat.ble (c + 1) 24 = true -> c < 24 := fun c h => Nat.le_of_ble_eq_true h
  have g0 : y4 (R + 13 + 0) = onesL W := (KR 13 (l24 13 rfl) rfl rfl rfl).trans os.w13
  have g1 : y4 (R + 13 + 1) = [] := (k4 _ (vR 14 (l24 14 rfl))).trans ((k3 _ (nb R 14 23 rfl)).trans c2t)
  have g2 : y4 (R + 13 + 2) = [] := (KR 15 (l24 15 rfl) rfl rfl rfl).trans os.z15
  have g4 : y4 (R + 13 + 4) = [] := (KR 17 (l24 17 rfl) rfl rfl rfl).trans os.z17
  have p4 : binV (y4 (R + 13 + 3)) = Q := by
    show binV (y4 (R + 16)) = Q
    rw [KR 16 (l24 16 rfl) rfl rfl rfl]; exact os.pos
  -- 3. read the block number field onto R + 23
  obtain ⟨N5, y5, _, R5, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q a4 k (R + 13) (fun _ => R + 23) W 1 he.fl
    (fun i j _ hj => by
      show Nat.beq (R + 23) (R + 13 + j) = false
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 23)) R))
    (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
    (y4 (R + 13 + 3)) y4 g0 g1 g2 rfl g4
  have d23 : y5 (R + 23) = fN xs k Q W 0 := by
    have t := fd 0 (Nat.le_refl 1)
    rw [p4, k4 _ (nb R 23 30 rfl), z23] at t
    exact t
  have K5 : forall i, (forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false) -> Nat.beq i (R + 23) = false -> y5 i = y4 i :=
    fun i a b => fk i a (fun _ _ => b)
  have gR : forall c, c < 13 \/ (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R + c) (R + 13 + j) = false := fun c hc j hj => by
    rw [Nat.add_assoc]
    cases hc with
    | inl u => exact nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le u (Nat.le_add_right 13 j)) R)
    | inr u => exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) u.1) R)
  have g5 : y5 (R + 24 + 6) = [] := by
    have e : R + 24 + 6 = R + 30 := Nat.add_assoc R 24 6
    rw [K5 _ (by rw [e]; exact gR 30 (Or.inr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (by rw [e]; exact nb R 30 23 rfl)]
    exact z6
  have g64 : y5 (R + 24 + 64) = [] := by
    have e : R + 24 + 64 = R + 88 := Nat.add_assoc R 24 64
    rw [K5 _ (by rw [e]; exact gR 88 (Or.inr ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩)) (by rw [e]; exact nb R 88 23 rfl),
      e, K4 _ (nb R 88 12 rfl) (mR 88 (Nat.le_of_ble_eq_true rfl)).2 (nb R 88 14 rfl) (nb R 88 23 rfl) (nb R 88 30 rfl), <- e]
    exact wr.g64
  -- 4. copy the block number onto V + 6
  obtain ⟨N6, y6, _, R6, c6a, c6b, c6t, k6⟩ := copy_run xs q (a4 + 25 * 1) (R + 23) (R + 24 + 6) (R + 24 + 64) e he.cv
    (nb R 23 88 rfl) (nb R 30 88 rfl) (nb R 23 30 rfl) (nb R 30 23 rfl) (nb R 88 23 rfl)
    (fN xs k Q W 0) [] y5 d23 g5 g64
  have K6 : forall i, Nat.beq i (R + 23) = false -> Nat.beq i (R + 24 + 6) = false -> Nat.beq i (R + 24 + 64) = false ->
      y6 i = y5 i := fun i a b c => k6 i a b c
  have v88 : forall c, c < 24 -> Nat.beq (R + c) (R + 24 + 64) = false := fun c hc =>
    nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) (Nat.le_add_right _ 64))
  -- registers R + c below 24 other than the touched ones
  have RR : forall c, c < 24 -> c < 13 \/ 17 < c -> Nat.beq c 12 = false -> Nat.beq c 23 = false ->
      y6 (R + c) = x (R + c) := fun c hc h1 a d => by
    have h14 : Nat.beq c 14 = false := by
      cases h1 with
      | inl u => exact nb_lt _ _ (Nat.lt_trans u (Nat.le_of_ble_eq_true rfl))
      | inr u => exact nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) u)
    rw [K6 _ (nb R c 23 d) (vR c hc) (v88 c hc),
      K5 _ (gR c (by cases h1 with | inl u => exact Or.inl u | inr u => exact Or.inr ⟨u, Nat.lt_trans hc (Nat.le_of_ble_eq_true rfl)⟩))
        (nb R c 23 d)]
    exact KR c hc a h14 d
  -- registers V + c of the window part other than V + 6 and V + 64
  have VV : forall c, c < 68 -> Nat.beq c 6 = false -> Nat.beq c 64 = false -> y6 (R + 24 + c) = x (R + 24 + c) := fun c hc a b => by
    have e : R + 24 + c = R + (24 + c) := Nat.add_assoc R 24 c
    have c92 : 24 + c < 92 := Nat.add_lt_add_left hc 24
    have up : forall d, d < 24 -> Nat.beq (R + 24 + c) (R + d) = false := fun d hd => by
      rw [e]; exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hd (Nat.le_add_right 24 c)) R)
    rw [K6 _ (up 23 (Nat.le_of_ble_eq_true rfl)) (nb (R + 24) c 6 a) (nb (R + 24) c 64 b),
      K5 _ (by rw [e]; exact gR (24 + c) (Or.inr ⟨Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl : 17 < 24) (Nat.le_add_right 24 c), c92⟩))
        (up 23 (Nat.le_of_ble_eq_true rfl))]
    exact K4 _ (up 12 (Nat.le_of_ble_eq_true rfl)) (by rw [e]; exact (mR (24 + c) c92).2) (up 14 (Nat.le_of_ble_eq_true rfl))
      (up 23 (Nat.le_of_ble_eq_true rfl)) (nb (R + 24) c 6 a)
  have l68 : forall c, Nat.ble (c + 1) 68 = true -> c < 68 := fun c h => Nat.le_of_ble_eq_true h
  have G13 : forall j, j <= 4 -> y6 (R + 13 + j) = y5 (R + 13 + j) := fun j hj => by
    have c24 : 13 + j < 24 := Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)
    rw [Nat.add_assoc]
    exact K6 _ (nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 23)) R))
      (vR _ c24) (v88 _ c24)
  have le4 : forall j, Nat.ble j 4 = true -> j <= 4 := fun j h => Nat.le_of_ble_eq_true h
  refine ⟨_, y6, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3
    (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 R6)))), ?_, ?_, ?_⟩
  · refine ⟨fun j hj => (RR j (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)) (Or.inl (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)))
        (nb_lt _ _ (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl))) (nb_lt _ _ (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)))).trans (os.z j hj),
      by rw [K6 _ (nb R 12 23 rfl) (vR 12 (l24 12 rfl)) (v88 12 (l24 12 rfl)), K5 _ (gR 12 (Or.inl (Nat.le_of_ble_eq_true rfl))) (nb R 12 23 rfl),
          k4 _ (vR 12 (l24 12 rfl)), k3 _ (nb R 12 23 rfl), c2b, app_nil2],
      (G13 0 (le4 0 rfl)).trans f0, (G13 1 (le4 1 rfl)).trans f1, (G13 2 (le4 2 rfl)).trans f2,
      by rw [show y6 (R + 16) = y5 (R + 13 + 3) from G13 3 (le4 3 rfl), f3, p4],
      (G13 4 (le4 4 rfl)).trans f4,
      (RR 18 (l24 18 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl).trans os.w18,
      (RR 19 (l24 19 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl).trans os.z19,
      (RR 20 (l24 20 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl).trans os.z20,
      (RR 21 (l24 21 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl).trans os.z21,
      (RR 22 (l24 22 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl)) rfl rfl).trans os.z22,
      c6a, (VV 5 (l68 5 rfl) rfl rfl).trans wr.v5, c6b.trans (app_nil2 _), (VV 12 (l68 12 rfl) rfl rfl).trans wr.v12,
      fun c a b d f g => (VV c (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl)) f
        (nb_lt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl)))).trans (wr.lo c a b d f g),
      fun c a b => (VV c (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl))
        (nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl : 6 < 16) (Nat.le_of_ble_eq_true a)))
        (nb_lt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl)))).trans (wr.mid c a b),
      (VV 63 (l68 63 rfl) rfl rfl).trans wr.g63, c6t, (VV 65 (l68 65 rfl) rfl rfl).trans wr.g65,
      (VV 66 (l68 66 rfl) rfl rfl).trans wr.g66, (VV 67 (l68 67 rfl) rfl rfl).trans wr.g67⟩
  · intro i hi hiM
    have o92 : forall c, c < 92 -> Nat.beq i (R + c) = false := fun c hc => by
      cases hi with
      | inl u => exact nb_lt _ _ (Nat.lt_of_lt_of_le u (Nat.le_add_right R c))
      | inr u => exact nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) u)
    rw [K6 i (o92 23 (Nat.le_of_ble_eq_true rfl)) (o92 30 (Nat.le_of_ble_eq_true rfl)) (o92 88 (Nat.le_of_ble_eq_true rfl)),
      K5 i (fun j hj => by rw [Nat.add_assoc]; exact o92 (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
        (o92 23 (Nat.le_of_ble_eq_true rfl))]
    exact K4 i (o92 12 (Nat.le_of_ble_eq_true rfl)) hiM (o92 14 (Nat.le_of_ble_eq_true rfl)) (o92 23 (Nat.le_of_ble_eq_true rfl))
      (o92 30 (Nat.le_of_ble_eq_true rfl))

  · rw [K6 M (mR 23 (L 23 rfl)).1 (mR 30 (L 30 rfl)).1 (mR 88 (L 88 rfl)).1,
      K5 M (fun j hj => by rw [Nat.add_assoc]; exact (mR (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))).1)
        (mR 23 (L 23 rfl)).1,
      k4 M (mR 30 (L 30 rfl)).1, k3 M (mR 23 (L 23 rfl)).1, c2a, xM]

end Found.Pnp1434

#print axioms Found.Pnp1434.item_hd
