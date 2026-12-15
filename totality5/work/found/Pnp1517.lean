/-
  T330 piece 1517. found/Pnp1517 -- the start pc check device (route (a)-2, PNP_MAP note 91 progress
  150): the start pc of block j + 1 is the pc of its first predecessor j (prP, Pnp1287). The witness
  keeps a predecessor table: at the pointer of the node bits of j + 1 (slot bits psPd) the W bits of
  j. PredChkAt reads that cell into L0 + 6 (PtrAt, Pnp1343), checks that it plus one is the node bits
  jv held in B (IncAt, Pnp1371, on copies), copies the loaded start pc u onto L0 + 9 and runs the pc
  check device of Pnp1507 (base K) comparing it with the pc cell of the predecessor bits, then clears
  L0 + 6. predchk_run: the run leaves to Nn, or reaches Y with binV jv = binV d + 1, |d| = W for the
  predecessor bits d, u holding onesL of the pc cell of d, and every register as at the start.

  PredChkAt; predchk_run.
    * PredChkAt; predchk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1516
import found.Pnp1371

namespace Found.Pnp1517

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA CopyAt copy_run app_nil2)
open Found.Pnp1339 (len_rdL)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1353 (eqB eqB_sound)
open Found.Pnp1371 (incB incB_sound IncAt inc_run)
open Found.Pnp1507 (PcChkAt pcchk_run lt_c kb ln ln' kj ij j4 fr)

/-- The start pc check device. -/
structure PredChkAt (q : List IIns) (o o1 k K L0 A B u a1 a2 Y1 Y2 Y3 Y Nn : Nat) (ps psPd : List Bool) : Prop where
  c0 : CopyAt q o B (L0 + 5) (L0 + 10) (o + 12)
  pt : PtrAt q (o + 12) k A L0 (L0 + 5) (L0 + 6) o1 psPd
  c1 : CopyAt q o1 (L0 + 6) (L0 + 7) (L0 + 10) (o1 + 12)
  c2 : CopyAt q (o1 + 12) B (L0 + 8) (L0 + 10) (o1 + 24)
  ic : IncAt q (o1 + 24) (L0 + 7) (L0 + 8) Y1 Nn
  c3 : CopyAt q Y1 u (L0 + 9) (L0 + 10) (Y1 + 12)
  pc : PcChkAt q (Y1 + 12) k K A (L0 + 6) (L0 + 9) a1 a2 Y2 Y3 Nn ps
  cl : Found.Pnp861.ClrAt q Y3 (L0 + 6) Y

/-- The run of the start pc check device. -/
theorem predchk_run (xs : List (List Bool)) (q : List IIns) (o o1 k K L0 A B u a1 a2 Y1 Y2 Y3 Y Nn : Nat)
    (ps psPd : List Bool) (he : PredChkAt q o o1 k K L0 A B u a1 a2 Y1 Y2 Y3 Y Nn ps psPd)
    (hA : A < L0) (hB : B < L0) (hu : u < L0) (hLK : L0 + 11 <= K)
    (W : Nat) (jv U : List Bool) (x : Nat -> List Bool) (xA : x A = onesL W) (xB : x B = jv) (xu : x u = U)
    (x0 : forall c, 1 <= c -> c <= 10 -> x (L0 + c) = []) (xK : forall c, 1 <= c -> c <= 11 -> x (K + c) = []) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Y y /\ binV jv = binV (rdL xs k (binV (rA psPd jv)) W []) + 1 /\
        (rdL xs k (binV (rA psPd jv)) W []).length = W /\
        U = onesL (binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd jv)) W []))) W [])) /\
        forall i, y i = x i) \/
      IRuns xs q N o x Nn y := by
  have z : forall c, Nat.ble 1 c = true -> Nat.ble c 10 = true -> x (L0 + c) = [] := fun c h1 h2 =>
    x0 c (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
  have lK : forall j, Nat.ble j 10 = true -> L0 + j < K := fun j h =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true h)) L0) hLK
  -- S1: node bits onto L0 + 5
  obtain ⟨N1, y1, _, R1, a1', b1, t1, k1⟩ := copy_run xs q o B (L0 + 5) (L0 + 10) (o + 12) he.c0 (ln B L0 10 hB)
    (kb L0 5 10 rfl) (ln B L0 5 hB) (ln' B L0 5 hB) (ln' B L0 10 hB) jv [] x xB (z 5 rfl rfl) (z 10 rfl rfl)
  rw [app_nil2] at b1
  have F1 : forall i, Nat.beq i (L0 + 5) = false -> Nat.beq i (L0 + 10) = false -> y1 i = x i := fun i h5 h10 =>
    fr x y1 i B (a1'.trans xB.symm) (fun iB => k1 i iB h5 h10)
  -- S2: read the predecessor cell onto L0 + 6
  obtain ⟨N2, y2, _, R2, s2, g1, g2, g3, g4, p2, d2, k2⟩ := ptr_run xs q (o + 12) k A L0 (L0 + 5) (L0 + 6) o1 psPd he.pt
    (kj L0 6 (lt_c 4 6 rfl)) (ln A L0 6 hA) (ij A L0 hA) (kj L0 5 (lt_c 4 5 rfl)) (kb L0 5 6 rfl) (ln' A L0 5 hA)
    W jv [] y1 ((F1 A (ln A L0 5 hA) (ln A L0 10 hA)).trans xA)
    ((F1 _ (kb L0 1 5 rfl) (kb L0 1 10 rfl)).trans (z 1 rfl rfl)) ((F1 _ (kb L0 2 5 rfl) (kb L0 2 10 rfl)).trans (z 2 rfl rfl))
    ((F1 _ (kb L0 3 5 rfl) (kb L0 3 10 rfl)).trans (z 3 rfl rfl)) ((F1 _ (kb L0 4 5 rfl) (kb L0 4 10 rfl)).trans (z 4 rfl rfl))
    b1 ((F1 _ (kb L0 6 5 rfl) (kb L0 6 10 rfl)).trans (z 6 rfl rfl))
  have F2 : forall i, Nat.beq i (L0 + 1) = false -> Nat.beq i (L0 + 2) = false -> Nat.beq i (L0 + 3) = false ->
      Nat.beq i (L0 + 4) = false -> Nat.beq i (L0 + 5) = false -> Nat.beq i (L0 + 6) = false -> y2 i = y1 i :=
    fun i h1 h2 h3 h4 h5 h6 => fr y1 y2 i A (by rw [s2, F1 A (ln A L0 5 hA) (ln A L0 10 hA), xA])
      (fun iA => k2 i (j4 i L0 h1 h2 h3 h4) h6 iA h5)
  have F21 : forall i, Nat.beq i (L0 + 1) = false -> Nat.beq i (L0 + 2) = false -> Nat.beq i (L0 + 3) = false ->
      Nat.beq i (L0 + 4) = false -> Nat.beq i (L0 + 5) = false -> Nat.beq i (L0 + 6) = false ->
      Nat.beq i (L0 + 10) = false -> y2 i = x i := fun i h1 h2 h3 h4 h5 h6 h10 =>
    (F2 i h1 h2 h3 h4 h5 h6).trans (F1 i h5 h10)
  have y27 : y2 (L0 + 7) = [] := (F21 _ (kb L0 7 1 rfl) (kb L0 7 2 rfl) (kb L0 7 3 rfl) (kb L0 7 4 rfl) (kb L0 7 5 rfl)
    (kb L0 7 6 rfl) (kb L0 7 10 rfl)).trans (z 7 rfl rfl)
  have y210 : y2 (L0 + 10) = [] := (F2 _ (kb L0 10 1 rfl) (kb L0 10 2 rfl) (kb L0 10 3 rfl) (kb L0 10 4 rfl)
    (kb L0 10 5 rfl) (kb L0 10 6 rfl)).trans t1
  -- S3: copy the predecessor bits onto L0 + 7
  obtain ⟨N3, y3, _, R3, a3, b3, t3, k3⟩ := copy_run xs q o1 (L0 + 6) (L0 + 7) (L0 + 10) (o1 + 12) he.c1 (kb L0 6 10 rfl)
    (kb L0 7 10 rfl) (kb L0 6 7 rfl) (kb L0 7 6 rfl) (kb L0 10 6 rfl) (rdL xs k (binV (rA psPd jv)) W []) [] y2 d2 y27 y210
  rw [app_nil2] at b3
  have F3 : forall i, Nat.beq i (L0 + 7) = false -> Nat.beq i (L0 + 10) = false -> y3 i = y2 i := fun i h7 h10 =>
    fr y2 y3 i (L0 + 6) (a3.trans d2.symm) (fun i6 => k3 i i6 h7 h10)
  have y3B : y3 B = jv := (F3 B (ln B L0 7 hB) (ln B L0 10 hB)).trans ((F2 B (ln B L0 1 hB) (ln B L0 2 hB) (ln B L0 3 hB)
    (ln B L0 4 hB) (ln B L0 5 hB) (ln B L0 6 hB)).trans a1')
  have y38 : y3 (L0 + 8) = [] := (F3 _ (kb L0 8 7 rfl) (kb L0 8 10 rfl)).trans ((F21 _ (kb L0 8 1 rfl) (kb L0 8 2 rfl)
    (kb L0 8 3 rfl) (kb L0 8 4 rfl) (kb L0 8 5 rfl) (kb L0 8 6 rfl) (kb L0 8 10 rfl)).trans (z 8 rfl rfl))
  -- S4: copy the node bits onto L0 + 8
  obtain ⟨N4, y4, _, R4, a4, b4, t4, k4⟩ := copy_run xs q (o1 + 12) B (L0 + 8) (L0 + 10) (o1 + 24) he.c2 (ln B L0 10 hB)
    (kb L0 8 10 rfl) (ln B L0 8 hB) (ln' B L0 8 hB) (ln' B L0 10 hB) jv [] y3 y3B y38 t3
  rw [app_nil2] at b4
  have F4 : forall i, Nat.beq i (L0 + 8) = false -> Nat.beq i (L0 + 10) = false -> y4 i = y3 i := fun i h8 h10 =>
    fr y3 y4 i B (a4.trans y3B.symm) (fun iB => k4 i iB h8 h10)
  -- S5: the predecessor bits plus one are the node bits
  obtain ⟨N5, y5, _, R5, acc5, k5⟩ := inc_run xs q (o1 + 24) (L0 + 7) (L0 + 8) Y1 Nn he.ic (kb L0 7 8 rfl)
    (rdL xs k (binV (rA psPd jv)) W []) jv y4 ((F4 _ (kb L0 7 8 rfl) (kb L0 7 10 rfl)).trans b3) b4
  have R14 := iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4
  cases h5 : incB (rdL xs k (binV (rA psPd jv)) W []) jv with
  | false =>
    rw [h5] at R5
    exact ⟨_, y5, Or.inr (iruns_seq xs q _ N5 _ _ _ _ _ _ R14 R5)⟩
  | true =>
  rw [h5] at R5 acc5
  obtain ⟨e7, e8⟩ := acc5 rfl
  have c53 : forall i, Nat.beq i (L0 + 7) = false -> Nat.beq i (L0 + 8) = false -> Nat.beq i (L0 + 10) = false ->
      y5 i = y3 i := fun i h7 h8 h10 => (k5 i h7 h8).trans (F4 i h8 h10)
  have y5u : y5 u = U := (c53 u (ln u L0 7 hu) (ln u L0 8 hu) (ln u L0 10 hu)).trans ((F3 u (ln u L0 7 hu) (ln u L0 10 hu)).trans
    ((F21 u (ln u L0 1 hu) (ln u L0 2 hu) (ln u L0 3 hu) (ln u L0 4 hu) (ln u L0 5 hu) (ln u L0 6 hu) (ln u L0 10 hu)).trans xu))
  have y59 : y5 (L0 + 9) = [] := (c53 _ (kb L0 9 7 rfl) (kb L0 9 8 rfl) (kb L0 9 10 rfl)).trans ((F3 _ (kb L0 9 7 rfl)
    (kb L0 9 10 rfl)).trans ((F21 _ (kb L0 9 1 rfl) (kb L0 9 2 rfl) (kb L0 9 3 rfl) (kb L0 9 4 rfl) (kb L0 9 5 rfl)
    (kb L0 9 6 rfl) (kb L0 9 10 rfl)).trans (z 9 rfl rfl)))
  have y510 : y5 (L0 + 10) = [] := (k5 _ (kb L0 10 7 rfl) (kb L0 10 8 rfl)).trans t4
  -- S6: copy the loaded start pc onto L0 + 9
  obtain ⟨N6, y6, _, R6, a6, b6, t6, k6⟩ := copy_run xs q Y1 u (L0 + 9) (L0 + 10) (Y1 + 12) he.c3 (ln u L0 10 hu)
    (kb L0 9 10 rfl) (ln u L0 9 hu) (ln' u L0 9 hu) (ln' u L0 10 hu) U [] y5 y5u y59 y510
  rw [app_nil2] at b6
  have F6 : forall i, Nat.beq i (L0 + 9) = false -> Nat.beq i (L0 + 10) = false -> y6 i = y5 i := fun i h9 h10 =>
    fr y5 y6 i u (a6.trans y5u.symm) (fun iu => k6 i iu h9 h10)
  have c62 : forall i, Nat.beq i (L0 + 7) = false -> Nat.beq i (L0 + 8) = false -> Nat.beq i (L0 + 9) = false ->
      Nat.beq i (L0 + 10) = false -> y6 i = y2 i := fun i h7 h8 h9 h10 =>
    (F6 i h9 h10).trans ((c53 i h7 h8 h10).trans (F3 i h7 h10))
  have hAK : A < K := Nat.lt_trans hA (lK 0 rfl)
  -- S7: compare the copy with the pc cell of the predecessor bits
  obtain ⟨N7, y7, R7, acc7⟩ := pcchk_run xs q (Y1 + 12) k K A (L0 + 6) (L0 + 9) a1 a2 Y2 Y3 Nn ps he.pc hAK (lK 6 rfl)
    (lK 9 rfl) (ln A L0 6 hA) (ln A L0 9 hA) (kb L0 6 9 rfl) W (rdL xs k (binV (rA psPd jv)) W []) U y6
    ((c62 A (ln A L0 7 hA) (ln A L0 8 hA) (ln A L0 9 hA) (ln A L0 10 hA)).trans s2)
    ((F6 _ (kb L0 6 9 rfl) (kb L0 6 10 rfl)).trans ((c53 _ (kb L0 6 7 rfl) (kb L0 6 8 rfl) (kb L0 6 10 rfl)).trans a3))
    b6
    (fun c a b' => (c62 _ (ln' _ K c (lK 7 rfl)) (ln' _ K c (lK 8 rfl)) (ln' _ K c (lK 9 rfl)) (ln' _ K c (lK 10 rfl))).trans
      ((F21 _ (ln' _ K c (lK 1 rfl)) (ln' _ K c (lK 2 rfl)) (ln' _ K c (lK 3 rfl)) (ln' _ K c (lK 4 rfl))
        (ln' _ K c (lK 5 rfl)) (ln' _ K c (lK 6 rfl)) (ln' _ K c (lK 10 rfl))).trans (xK c a b')))
  have R16 := iruns_seq xs q _ N6 _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _ R14 R5) R6
  cases h7 : eqB (onesL (binV (rdL xs k (binV (rA ps (rdL xs k (binV (rA psPd jv)) W []))) W []))) U with
  | false =>
    rw [h7] at R7
    exact ⟨_, y7, Or.inr (iruns_seq xs q _ N7 _ _ _ _ _ _ R16 R7)⟩
  | true =>
  rw [h7] at R7
  obtain ⟨v9, F7⟩ := acc7 h7
  -- S8: clear the predecessor bits
  obtain ⟨y8, R8, y86, k8⟩ := Found.Pnp861.clr_run xs q Y3 (L0 + 6) Y he.cl _ y7 rfl
  have down : forall i, Nat.beq i (L0 + 6) = false -> Nat.beq i (L0 + 7) = false -> Nat.beq i (L0 + 8) = false ->
      Nat.beq i (L0 + 9) = false -> Nat.beq i (L0 + 10) = false -> y8 i = y2 i := fun i h6 h7 h8 h9 h10 =>
    (k8 i h6).trans ((F7 i h9).trans (c62 i h7 h8 h9 h10))
  refine ⟨_, y8, Or.inl ⟨iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _ R16 R7) R8,
    (incB_sound _ _ h5).1, len_rdL xs k _ W, (eqB_sound _ _ h7).symm, fun i => ?_⟩⟩
  apply fr x y8 i (L0 + 1)
  · rw [down _ (kb L0 1 6 rfl) (kb L0 1 7 rfl) (kb L0 1 8 rfl) (kb L0 1 9 rfl) (kb L0 1 10 rfl), g1]; exact (z 1 rfl rfl).symm
  intro i1
  apply fr x y8 i (L0 + 2)
  · rw [down _ (kb L0 2 6 rfl) (kb L0 2 7 rfl) (kb L0 2 8 rfl) (kb L0 2 9 rfl) (kb L0 2 10 rfl), g2]; exact (z 2 rfl rfl).symm
  intro i2
  apply fr x y8 i (L0 + 3)
  · rw [down _ (kb L0 3 6 rfl) (kb L0 3 7 rfl) (kb L0 3 8 rfl) (kb L0 3 9 rfl) (kb L0 3 10 rfl), g3]; exact (z 3 rfl rfl).symm
  intro i3
  apply fr x y8 i (L0 + 4)
  · rw [down _ (kb L0 4 6 rfl) (kb L0 4 7 rfl) (kb L0 4 8 rfl) (kb L0 4 9 rfl) (kb L0 4 10 rfl), g4]; exact (z 4 rfl rfl).symm
  intro i4
  apply fr x y8 i (L0 + 5)
  · rw [down _ (kb L0 5 6 rfl) (kb L0 5 7 rfl) (kb L0 5 8 rfl) (kb L0 5 9 rfl) (kb L0 5 10 rfl), p2]; exact (z 5 rfl rfl).symm
  intro i5
  apply fr x y8 i (L0 + 6)
  · rw [y86]; exact (z 6 rfl rfl).symm
  intro i6
  apply fr x y8 i (L0 + 7)
  · rw [k8 _ (kb L0 7 6 rfl), F7 _ (kb L0 7 9 rfl), F6 _ (kb L0 7 9 rfl) (kb L0 7 10 rfl), e7]; exact (z 7 rfl rfl).symm
  intro i7
  apply fr x y8 i (L0 + 8)
  · rw [k8 _ (kb L0 8 6 rfl), F7 _ (kb L0 8 9 rfl), F6 _ (kb L0 8 9 rfl) (kb L0 8 10 rfl), e8]; exact (z 8 rfl rfl).symm
  intro i8
  apply fr x y8 i (L0 + 9)
  · rw [k8 _ (kb L0 9 6 rfl), v9]; exact (z 9 rfl rfl).symm
  intro i9
  apply fr x y8 i (L0 + 10)
  · rw [k8 _ (kb L0 10 6 rfl), F7 _ (kb L0 10 9 rfl), t6]; exact (z 10 rfl rfl).symm
  intro i10
  rw [down i i6 i7 i8 i9 i10]
  exact F21 i i1 i2 i3 i4 i5 i6 i10

end Found.Pnp1517

#print axioms Found.Pnp1517.predchk_run
