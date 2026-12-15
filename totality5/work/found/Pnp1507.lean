/-
  T330 piece 1507. found/Pnp1507 -- the pc check device (route (a)-2, PNP_MAP note 91 progress
  138): a pc compare (Pnp1501) that uses only temporary registers K + 1 .. K + 11, empty at the
  start, and leaves them empty again when it accepts. PcChkAt: copy the width supply A (onesL W)
  onto K + 5 and the node bits B onto K + 6 (temporary K + 11), run PcEqAt against the register Lr,
  and on acceptance clear K + 5. pcchk_run: the run ends at Y when Lr holds onesL of the value of the
  pc cell of B and at Nn otherwise; when it accepts, Lr is empty and every other register is as at
  the start. Registers A, B and Lr lie below K.

  PcChkAt; lt_c, kb0, kb, ln, ln', kj, ij, j4, fr, pcchk_run.
    * PcChkAt; pcchk_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1502

namespace Found.Pnp1507

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp70 (bsel)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA CopyAt copy_run app_nil2)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1353 (eqB)
open Found.Pnp1501 (PcEqAt pceq_run)

/-- The pc check device. -/
structure PcChkAt (q : List IIns) (o k K A B Lr a1 a2 Y1 Y Nn : Nat) (ps : List Bool) : Prop where
  ca : CopyAt q o A (K + 5) (K + 11) (o + 12)
  cb : CopyAt q (o + 12) B (K + 6) (K + 11) (o + 24)
  pe : PcEqAt q (o + 24) k (K + 5) K (K + 6) (K + 7) (K + 8) (K + 9) (K + 10) Lr a1 a2 Y1 Nn ps
  cl : Found.Pnp861.ClrAt q Y1 (K + 5) Y

theorem lt_c (a b : Nat) (h : Nat.ble (a + 1) b = true) : a < b := Nat.le_of_ble_eq_true h

theorem kb0 (c d : Nat) (h : Nat.beq c d = false) : forall K, Nat.beq (c + K) (d + K) = false
  | 0 => h
  | K + 1 => kb0 c d h K

theorem kb (K c d : Nat) (h : Nat.beq c d = false) : Nat.beq (K + c) (K + d) = false := by
  rw [Nat.add_comm K c, Nat.add_comm K d]; exact kb0 c d h K

theorem ln (i K c : Nat) (h : i < K) : Nat.beq i (K + c) = false :=
  nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_add_right K c))

theorem ln' (i K c : Nat) (h : i < K) : Nat.beq (K + c) i = false := hcd' _ _ (ln i K c h)

theorem kj (K c : Nat) (hc : 4 < c) : forall j, 1 <= j -> j <= 4 -> Nat.beq (K + c) (K + j) = false :=
  fun j _ hj => by
    rw [Nat.add_comm K c, Nat.add_comm K j]
    exact kb0 c j (nb_gt _ _ (Nat.lt_of_le_of_lt hj hc)) K

theorem ij (i K : Nat) (h : i < K) : forall j, 1 <= j -> j <= 4 -> Nat.beq i (K + j) = false :=
  fun j _ _ => ln i K j h

theorem j4 (i K : Nat) (h1 : Nat.beq i (K + 1) = false) (h2 : Nat.beq i (K + 2) = false)
    (h3 : Nat.beq i (K + 3) = false) (h4 : Nat.beq i (K + 4) = false) :
    forall j, 1 <= j -> j <= 4 -> Nat.beq i (K + j) = false
  | 0, h, _ => absurd h (Nat.not_succ_le_zero 0)
  | 1, _, _ => h1
  | 2, _, _ => h2
  | 3, _, _ => h3
  | 4, _, _ => h4
  | j + 5, _, h => absurd (Nat.le_trans (Nat.le_add_left 5 j) h) (Nat.not_succ_le_self 4)

theorem fr (x y : Nat -> List Bool) (i r : Nat) (hr : y r = x r) (h : Nat.beq i r = false -> y i = x i) :
    y i = x i := by
  cases e : Nat.beq i r with
  | false => exact h e
  | true => rw [Found.Pnp1279.eq_of_beq i r e]; exact hr

/-- The run of the pc check device. -/
theorem pcchk_run (xs : List (List Bool)) (q : List IIns) (o k K A B Lr a1 a2 Y1 Y Nn : Nat) (ps : List Bool)
    (he : PcChkAt q o k K A B Lr a1 a2 Y1 Y Nn ps)
    (hA : A < K) (hB : B < K) (hL : Lr < K) (hAB : Nat.beq A B = false) (hAL : Nat.beq A Lr = false)
    (hBL : Nat.beq B Lr = false)
    (W : Nat) (jv U : List Bool) (x : Nat -> List Bool) (xA : x A = onesL W) (xB : x B = jv) (xL : x Lr = U)
    (x0 : forall c, 1 <= c -> c <= 11 -> x (K + c) = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) U) Y Nn) y /\
      (eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) U = true ->
        y Lr = [] /\ forall i, Nat.beq i Lr = false -> y i = x i) := by
  have z : forall c, Nat.ble 1 c = true -> Nat.ble c 11 = true -> x (K + c) = [] := fun c h1 h2 =>
    x0 c (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2)
  -- copy the width supply
  obtain ⟨N1, y1, _, R1, a1', b1, t1, k1⟩ := copy_run xs q o A (K + 5) (K + 11) (o + 12) he.ca (ln A K 11 hA)
    (kb K 5 11 rfl) (ln A K 5 hA) (ln' A K 5 hA) (ln' A K 11 hA) (onesL W) [] x xA (z 5 rfl rfl) (z 11 rfl rfl)
  rw [app_nil2] at b1
  have y1B : y1 B = jv := (k1 B (hcd' _ _ hAB) (ln B K 5 hB) (ln B K 11 hB)).trans xB
  have t1f : forall c, Nat.beq c 5 = false -> Nat.beq c 11 = false -> Nat.ble 1 c = true -> Nat.ble c 11 = true ->
      y1 (K + c) = [] := fun c h5 h11 a b =>
    (k1 (K + c) (ln' A K c hA) (kb K c 5 h5) (kb K c 11 h11)).trans (z c a b)
  -- copy the node bits
  obtain ⟨N2, y2, _, R2, a2', b2, t2, k2⟩ := copy_run xs q (o + 12) B (K + 6) (K + 11) (o + 24) he.cb (ln B K 11 hB)
    (kb K 6 11 rfl) (ln B K 6 hB) (ln' B K 6 hB) (ln' B K 11 hB) jv [] y1 y1B (t1f 6 rfl rfl rfl rfl) t1
  rw [app_nil2] at b2
  have t2f : forall c, Nat.beq c 5 = false -> Nat.beq c 6 = false -> Nat.beq c 11 = false -> Nat.ble 1 c = true ->
      Nat.ble c 11 = true -> y2 (K + c) = [] := fun c h5 h6 h11 a b =>
    (k2 (K + c) (ln' B K c hB) (kb K c 6 h6) (kb K c 11 h11)).trans (t1f c h5 h11 a b)
  have y2S : y2 (K + 5) = onesL W := (k2 (K + 5) (ln' B K 5 hB) (kb K 5 6 rfl) (kb K 5 11 rfl)).trans b1
  have y2L : y2 Lr = U := (k2 Lr (hcd' _ _ hBL) (ln Lr K 6 hL) (ln Lr K 11 hL)).trans
    ((k1 Lr (hcd' _ _ hAL) (ln Lr K 5 hL) (ln Lr K 11 hL)).trans xL)
  have hT : forall i, i = K + 8 \/ i = K + 9 \/ i = K + 10 \/ i = Lr ->
      (forall j, 1 <= j -> j <= 4 -> Nat.beq i (K + j) = false) /\ Nat.beq i (K + 5) = false /\
        Nat.beq i (K + 6) = false := fun i h => by
    rcases h with h | h | h | h
    · rw [h]; exact ⟨kj K 8 (lt_c 4 8 rfl), kb K 8 5 rfl, kb K 8 6 rfl⟩
    · rw [h]; exact ⟨kj K 9 (lt_c 4 9 rfl), kb K 9 5 rfl, kb K 9 6 rfl⟩
    · rw [h]; exact ⟨kj K 10 (lt_c 4 10 rfl), kb K 10 5 rfl, kb K 10 6 rfl⟩
    · rw [h]; exact ⟨ij Lr K hL, ln Lr K 5 hL, ln Lr K 6 hL⟩
  -- compare
  obtain ⟨N3, y3, _, R3, acc, _, g1, g2, g3, g4, p3, d3, t3, v3, k3⟩ :=
    pceq_run xs q (o + 24) k (K + 5) K (K + 6) (K + 7) (K + 8) (K + 9) (K + 10) Lr a1 a2 Y1 Nn ps he.pe
      (kj K 7 (lt_c 4 7 rfl)) (kb K 5 7 rfl) (kj K 5 (lt_c 4 5 rfl)) (kj K 6 (lt_c 4 6 rfl)) (kb K 6 7 rfl)
      (kb K 6 5 rfl)
      ⟨kb K 7 8 rfl, kb K 7 9 rfl, kb K 7 10 rfl, kb K 8 9 rfl, kb K 8 10 rfl, kb K 9 10 rfl⟩
      hT (ln Lr K 7 hL) (ln Lr K 8 hL) (ln Lr K 9 hL) (ln Lr K 10 hL)
      W jv U y2 y2S (t2f 1 rfl rfl rfl rfl rfl) (t2f 2 rfl rfl rfl rfl rfl) (t2f 3 rfl rfl rfl rfl rfl)
      (t2f 4 rfl rfl rfl rfl rfl) b2 (t2f 7 rfl rfl rfl rfl rfl) (t2f 8 rfl rfl rfl rfl rfl)
      (t2f 9 rfl rfl rfl rfl rfl) (t2f 10 rfl rfl rfl rfl rfl) y2L
  cases he' : eqB (onesL (binV (rdL xs k (binV (rA ps jv)) W []))) U with
  | false =>
    rw [he'] at R3
    exact ⟨N1 + N2 + N3, y3, iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3,
      fun h => nomatch h⟩
  | true =>
    rw [he'] at R3 acc
    obtain ⟨m0, u0⟩ := acc rfl
    obtain ⟨y4, R4, y4S, k4⟩ := Found.Pnp861.clr_run xs q Y1 (K + 5) Y he.cl _ y3 rfl
    refine ⟨N1 + N2 + N3 + ((y3 (K + 5)).length + 1), y4,
      iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4,
      fun _ => ⟨?_, ?_⟩⟩
    · rw [k4 Lr (ln Lr K 5 hL)]; exact u0
    · intro i hi
      apply fr x y4 i A
      · rw [k4 A (ln A K 5 hA), k3 A (ij A K hA) (ln A K 7 hA) (ln A K 5 hA) (ln A K 6 hA) (ln A K 8 hA)
          (ln A K 9 hA) (ln A K 10 hA) hAL, k2 A hAB (ln A K 6 hA) (ln A K 11 hA), a1']
        exact xA.symm
      intro iA
      apply fr x y4 i B
      · rw [k4 B (ln B K 5 hB), k3 B (ij B K hB) (ln B K 7 hB) (ln B K 5 hB) (ln B K 6 hB) (ln B K 8 hB)
          (ln B K 9 hB) (ln B K 10 hB) hBL, a2']
        exact xB.symm
      intro iB
      apply fr x y4 i (K + 1)
      · rw [k4 _ (kb K 1 5 rfl), g1]; exact (z 1 rfl rfl).symm
      intro i1
      apply fr x y4 i (K + 2)
      · rw [k4 _ (kb K 2 5 rfl), g2]; exact (z 2 rfl rfl).symm
      intro i2
      apply fr x y4 i (K + 3)
      · rw [k4 _ (kb K 3 5 rfl), g3]; exact (z 3 rfl rfl).symm
      intro i3
      apply fr x y4 i (K + 4)
      · rw [k4 _ (kb K 4 5 rfl), g4]; exact (z 4 rfl rfl).symm
      intro i4
      apply fr x y4 i (K + 5)
      · rw [y4S]; exact (z 5 rfl rfl).symm
      intro i5
      apply fr x y4 i (K + 6)
      · rw [k4 _ (kb K 6 5 rfl), p3]; exact (z 6 rfl rfl).symm
      intro i6
      apply fr x y4 i (K + 7)
      · rw [k4 _ (kb K 7 5 rfl), d3]; exact (z 7 rfl rfl).symm
      intro i7
      apply fr x y4 i (K + 8)
      · rw [k4 _ (kb K 8 5 rfl), t3]; exact (z 8 rfl rfl).symm
      intro i8
      apply fr x y4 i (K + 9)
      · rw [k4 _ (kb K 9 5 rfl), m0]; exact (z 9 rfl rfl).symm
      intro i9
      apply fr x y4 i (K + 10)
      · rw [k4 _ (kb K 10 5 rfl), v3]; exact (z 10 rfl rfl).symm
      intro i10
      apply fr x y4 i (K + 11)
      · rw [k4 _ (kb K 11 5 rfl), k3 _ (kj K 11 (lt_c 4 11 rfl)) (kb K 11 7 rfl) (kb K 11 5 rfl) (kb K 11 6 rfl)
          (kb K 11 8 rfl) (kb K 11 9 rfl) (kb K 11 10 rfl) (ln' Lr K 11 hL), t2]
        exact (z 11 rfl rfl).symm
      intro i11
      rw [k4 i i5, k3 i (j4 i K i1 i2 i3 i4) i7 i5 i6 i8 i9 i10 hi, k2 i iB i6 i11, k1 i iA i5 i11]

end Found.Pnp1507

#print axioms Found.Pnp1507.lt_c
#print axioms Found.Pnp1507.kb0
#print axioms Found.Pnp1507.kb
#print axioms Found.Pnp1507.ln
#print axioms Found.Pnp1507.ln'
#print axioms Found.Pnp1507.kj
#print axioms Found.Pnp1507.ij
#print axioms Found.Pnp1507.j4
#print axioms Found.Pnp1507.fr
#print axioms Found.Pnp1507.pcchk_run
