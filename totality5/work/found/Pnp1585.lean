/-
  T330 piece 1585. found/Pnp1585 -- the front of the pre-check CoAt (route (a)-2, PNP_MAP note 91
  progress 222): CoPreAt saves the field pointer G + 3 onto Sv (CopyAt, Pnp1294), reads the two fields
  at the pointer onto P and P + 1 (FldsAt, Pnp1336, field block G .. G + 4), clears G + 3, copies Sv back
  and clears Sv. In the record loop G = R + 13. copre_run: the run ends with P = field 0, P + 1 = field 1,
  the field block as before (pointer l unchanged), Sv and t empty, and every other register outside
  {G .. G + 4, Sv, t, P, P + 1} kept.

  CoPreAt, frG, copre_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1584
import found.Pnp1336

namespace Found.Pnp1585

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1339 (fldA)

/-- Save the pointer, read two fields, restore the pointer. -/
structure CoPreAt (q : List IIns) (o k G Sv t P b1 b2 b3 e : Nat) : Prop where
  cs : CopyAt q o (G + 3) Sv t b1
  fl : FldsAt q b1 k G (fun j => P + j) 2
  c3 : ClrAt q (b1 + 25 * 2) (G + 3) b2
  cb : CopyAt q b2 Sv (G + 3) t b3
  cS : ClrAt q b3 Sv e

theorem sy {a b : Nat} (h : Nat.beq a b = false) : Nat.beq b a = false := Found.Pnp404.beq_symm _ _ h

/-- A register outside G .. G + 4 differs from each block register. -/
theorem frG (G i j : Nat) (hj : j <= 4) (h : i < G \/ G + 5 <= i) : Nat.beq i (G + j) = false := by
  cases h with
  | inl hl => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hl (Nat.le_add_right G j))
  | inr hr => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) G) hr)

theorem le4_0 : 0 <= 4 := Nat.zero_le 4
theorem le4_1 : 1 <= 4 := Nat.succ_le_succ (Nat.zero_le 3)
theorem le4_2 : 2 <= 4 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
theorem le4_3 : 3 <= 4 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
theorem le4_4 : 4 <= 4 := Nat.le_refl 4

theorem lt2_abs {n : Nat} {C : Prop} (h : n + 2 < 2) : C :=
  absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero n)

theorem copre_run (xs : List (List Bool)) (q : List IIns) (o k G Sv t P b1 b2 b3 e : Nat)
    (he : CoPreAt q o k G Sv t P b1 b2 b3 e)
    (oS : Sv < G \/ G + 5 <= Sv) (oT : t < G \/ G + 5 <= t)
    (oP0 : P < G \/ G + 5 <= P) (oP1 : P + 1 < G \/ G + 5 <= P + 1)
    (nST : Nat.beq Sv t = false) (nSP0 : Nat.beq Sv P = false) (nSP1 : Nat.beq Sv (P + 1) = false)
    (nTP0 : Nat.beq t P = false) (nTP1 : Nat.beq t (P + 1) = false) (nPP : Nat.beq P (P + 1) = false)
    (w : Nat) (l : List Bool) (x : Nat -> List Bool)
    (h0 : x (G + 0) = onesL w) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = l)
    (h4 : x (G + 4) = []) (hS : x Sv = []) (hT : x t = []) (hP0 : x P = []) (hP1 : x (P + 1) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\
      y P = fldA xs k (binV l) w 0 /\ y (P + 1) = fldA xs k (binV l) w 1 /\
      y (G + 0) = onesL w /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = l /\ y (G + 4) = [] /\
      y Sv = [] /\ y t = [] /\
      (forall i, (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i Sv = false ->
        Nat.beq i t = false -> Nat.beq i P = false -> Nat.beq i (P + 1) = false -> y i = x i) := by
  have S3 : Nat.beq Sv (G + 3) = false := frG G Sv 3 le4_3 oS
  have T3 : Nat.beq t (G + 3) = false := frG G t 3 le4_3 oT
  -- (1) save the pointer
  obtain ⟨N1, y1, _, R1, a1, s1, t1, k1⟩ := copy_run xs q o (G + 3) Sv t b1 he.cs (sy T3) nST (sy S3) S3 T3
    l [] x h3 hS hT
  have bS : forall j, j <= 4 -> Nat.beq (G + j) Sv = false := fun j hj => sy (frG G Sv j hj oS)
  have bT : forall j, j <= 4 -> Nat.beq (G + j) t = false := fun j hj => sy (frG G t j hj oT)
  have m0 : y1 (G + 0) = onesL w := by rw [k1 _ (Found.Pnp1325.nb G 0 3 rfl) (bS 0 le4_0) (bT 0 le4_0)]; exact h0
  have m1 : y1 (G + 1) = [] := by rw [k1 _ (Found.Pnp1325.nb G 1 3 rfl) (bS 1 le4_1) (bT 1 le4_1)]; exact h1
  have m2 : y1 (G + 2) = [] := by rw [k1 _ (Found.Pnp1325.nb G 2 3 rfl) (bS 2 le4_2) (bT 2 le4_2)]; exact h2
  have m4 : y1 (G + 4) = [] := by rw [k1 _ (Found.Pnp1325.nb G 4 3 rfl) (bS 4 le4_4) (bT 4 le4_4)]; exact h4
  -- (2) read two fields
  have hf : forall i j, i < 2 -> j <= 4 -> Nat.beq (P + i) (G + j) = false := fun i j hi hj =>
    match i, hi with
    | 0, _ => frG G P j hj oP0
    | 1, _ => frG G (P + 1) j hj oP1
    | _ + 2, h => lt2_abs h
  have hDD : forall i j, i < j -> j < 2 -> Nat.beq (P + i) (P + j) = false := fun i j hij hj =>
    match i, j, hij, hj with
    | 0, 0, h, _ => absurd h (Nat.lt_irrefl 0)
    | 0, 1, _, _ => nPP
    | 0, _ + 2, _, h => lt2_abs h
    | _ + 1, 0, h, _ => absurd h (Nat.not_lt_zero _)
    | n + 1, m + 1, h, h2 => absurd (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt_succ h)
        (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h2))) (Nat.not_lt_zero n)
  obtain ⟨N2, y2, _, R2, c0, c1, c2, _, c4, cd, k2⟩ :=
    flds_run xs q b1 k G (fun j => P + j) w 2 he.fl hf hDD l y1 m0 m1 m2 a1 m4
  have p0 : y1 P = [] := by rw [k1 P (frG G P 3 le4_3 oP0) (sy nSP0) (sy nTP0)]; exact hP0
  have p1 : y1 (P + 1) = [] := by rw [k1 (P + 1) (frG G (P + 1) 3 le4_3 oP1) (sy nSP1) (sy nTP1)]; exact hP1
  have nP : forall i, Nat.beq i P = false -> Nat.beq i (P + 1) = false -> forall j, j < 2 -> Nat.beq i (P + j) = false :=
    fun i i0 i1 j hj => match j, hj with
    | 0, _ => i0
    | 1, _ => i1
    | _ + 2, h => lt2_abs h
  have sv2 : y2 Sv = l ++ [] := by
    rw [k2 Sv (fun j hj => frG G Sv j hj oS) (nP Sv nSP0 nSP1)]; exact s1
  have t2 : y2 t = [] := by
    rw [k2 t (fun j hj => frG G t j hj oT) (nP t nTP0 nTP1)]; exact t1
  -- (3) clear the moved pointer
  obtain ⟨y3, R3, z3, k3⟩ := clr_run xs q (b1 + 25 * 2) (G + 3) b2 he.c3 (y2 (G + 3)) y2 rfl
  -- (4) copy the saved pointer back
  obtain ⟨N4, y4, _, R4, s4, g4, t4, k4⟩ := copy_run xs q b2 Sv (G + 3) t b3 he.cb nST (sy T3) S3 (sy S3) (sy nST)
    (l ++ []) [] y3 (by rw [k3 Sv S3]; exact sv2) z3 (by rw [k3 t T3]; exact t2)
  -- (5) clear the copy
  obtain ⟨y5, R5, z5, k5⟩ := clr_run xs q b3 Sv e he.cS (l ++ []) y4 s4
  have back : forall i, Nat.beq i Sv = false -> Nat.beq i (G + 3) = false -> Nat.beq i t = false ->
      y5 i = y3 i := fun i iS i3 iT => by rw [k5 i iS, k4 i iS i3 iT]
  have back2 : forall i, Nat.beq i Sv = false -> Nat.beq i (G + 3) = false -> Nat.beq i t = false ->
      y5 i = y2 i := fun i iS i3 iT => by rw [back i iS i3 iT, k3 i i3]
  refine ⟨N1 + (N2 + ((y2 (G + 3)).length + 1 + (N4 + ((l ++ []).length + 1)))), y5,
    iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2
      (iruns_seq xs q _ _ _ _ _ _ _ _ R3 (iruns_seq xs q _ _ _ _ _ _ _ _ R4 R5))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, z5, ?_, ?_⟩
  · rw [back2 P (sy nSP0) (frG G P 3 le4_3 oP0) (sy nTP0)]
    have c := cd 0 (Nat.zero_lt_succ 1)
    have c' : y2 P = rdL xs k (binV l + 0 * w) w (y1 P) := c
    rw [c', p0]; rfl
  · rw [back2 (P + 1) (sy nSP1) (frG G (P + 1) 3 le4_3 oP1) (sy nTP1), cd 1 (Nat.lt_succ_self 1), p1]; rfl
  · rw [back2 _ (bS 0 le4_0) (Found.Pnp1325.nb G 0 3 rfl) (bT 0 le4_0)]; exact c0
  · rw [back2 _ (bS 1 le4_1) (Found.Pnp1325.nb G 1 3 rfl) (bT 1 le4_1)]; exact c1
  · rw [back2 _ (bS 2 le4_2) (Found.Pnp1325.nb G 2 3 rfl) (bT 2 le4_2)]; exact c2
  · rw [k5 _ (sy S3), g4, app_nil2, app_nil2]
  · rw [back2 _ (bS 4 le4_4) (Found.Pnp1325.nb G 4 3 rfl) (bT 4 le4_4)]; exact c4
  · rw [k5 t (sy nST)]; exact t4
  · intro i hb iS iT iP0 iP1
    rw [back2 i iS (hb 3 le4_3) iT, k2 i hb (nP i iP0 iP1), k1 i (hb 3 le4_3) iS iT]

end Found.Pnp1585

#print axioms Found.Pnp1585.sy
#print axioms Found.Pnp1585.frG
#print axioms Found.Pnp1585.copre_run
#print axioms Found.Pnp1585.le4_0
#print axioms Found.Pnp1585.le4_1
#print axioms Found.Pnp1585.le4_2
#print axioms Found.Pnp1585.le4_3
#print axioms Found.Pnp1585.le4_4
#print axioms Found.Pnp1585.lt2_abs
