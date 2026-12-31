/-
  T330 piece 1591. found/Pnp1591 -- the whole pre-check of one register (route (a)-2, PNP_MAP note 91
  progress 229). The pre-check keeps its own registers in one block B .. B + 25: fields B (offset) and
  B + 1 (count), temporaries D1 .. T = B + 2 .. B + 7, Sv = B + 8, t = B + 9, and the window R' = B + 10.
  The pieces run in a row: CoPreAt (Pnp1585, two fields through the field block G .. G + 4), CoLoadAt
  (Pnp1587, supply a12, width a5 and node a6 into the window), CntChk2At (Pnp1586, count compare),
  OffChkAt (Pnp1583, offset compare; clear flag and accepted compare both go to E4, an empty cell and a
  failed compare reject at Nn) and CoEndAt (Pnp1590, empty the block).
  co_run: the run ends at bsel coB (E4 + 26) Nn with coB the Boolean pre-check (Pnp1588); when coB holds,
  the block is empty again, the field block G .. G + 4 is as before and every other register outside
  the block is kept.

  co_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1590

namespace Found.Pnp1591

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1339 (fldA)
open Found.Pnp1402 (eqzB)
open Found.Pnp1302 (addL)
open Found.Pnp1352 (zB)
open Found.Pnp1535 (eqV)
open Found.Pnp1585 (CoPreAt)
open Found.Pnp1586 (CntChk2At)
open Found.Pnp1587 (CoLoadAt)
open Found.Pnp1583 (OffChkAt)
open Found.Pnp1588 (coB offB)
open Found.Pnp1590 (CoEndAt)

theorem sy {a b : Nat} (h : Nat.beq a b = false) : Nat.beq b a = false := Found.Pnp404.beq_symm _ _ h

theorem Lt (a b : Nat) (h : Nat.ble (a + 1) b = true) : a < b := Nat.le_of_ble_eq_true h

/-- An outside register differs from a block register. -/
theorem obi (B a i : Nat) (h1 : B <= i) (h2 : i < B + 26) (h : a < B \/ B + 26 <= a) : Nat.beq a i = false := by
  cases h with
  | inl hl => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hl h1)
  | inr hr => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le h2 hr)

/-- A block register differs from the field block. -/
theorem gi (B G i j : Nat) (h1 : B <= i) (h2 : i < B + 26) (hj : j <= 4) (hGB : G + 5 <= B \/ B + 26 <= G) :
    Nat.beq i (G + j) = false := by
  cases hGB with
  | inl hl =>
    exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) G) hl) h1)
  | inr hr => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans hr (Nat.le_add_right G j)))

/-- A block register lies outside the field block. -/
theorem inG (B G i : Nat) (h1 : B <= i) (h2 : i < B + 26) (hGB : G + 5 <= B \/ B + 26 <= G) :
    i < G \/ G + 5 <= i := by
  cases hGB with
  | inl hl => exact Or.inr (Nat.le_trans hl h1)
  | inr hr => exact Or.inl (Nat.lt_of_lt_of_le h2 hr)

/-- The field block lies outside the block. -/
theorem gout (B G j : Nat) (hj : j <= 4) (hGB : G + 5 <= B \/ B + 26 <= G) : G + j < B \/ B + 26 <= G + j := by
  cases hGB with
  | inl hl => exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) G) hl)
  | inr hr => exact Or.inr (Nat.le_trans hr (Nat.le_add_right G j))

theorem lb (B m : Nat) : B <= B + m := Nat.le_add_right B m
theorem ub (B m : Nat) (h : Nat.ble (m + 1) 26 = true) : B + m < B + 26 := Nat.add_lt_add_left (Lt m 26 h) B
theorem lw (B c : Nat) : B <= B + 10 + c := Nat.le_trans (Nat.le_add_right B 10) (Nat.le_add_right _ c)
theorem uw (B c : Nat) (h : Nat.ble (c + 1) 16 = true) : B + 10 + c < B + 26 := Nat.add_lt_add_left (Lt c 16 h) (B + 10)

/-- Outside the block means outside the window. -/
theorem outW (B i : Nat) (h : i < B \/ B + 26 <= i) : i < B + 10 \/ B + 10 + 16 <= i := by
  cases h with
  | inl hl => exact Or.inl (Nat.lt_of_lt_of_le hl (Nat.le_add_right B 10))
  | inr hr => exact Or.inr hr

theorem inW (B m : Nat) (h : Nat.ble (m + 1) 10 = true) : B + m < B + 10 \/ B + 10 + 16 <= B + m :=
  Or.inl (Nat.add_lt_add_left (Lt m 10 h) B)

/-- A low block register differs from a window register. -/
theorem lwn (B m c : Nat) (h : Nat.ble (m + 1) 10 = true) : Nat.beq (B + m) (B + 10 + c) = false :=
  Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Lt m 10 h) B) (Nat.le_add_right _ c))

theorem le4_abs {n : Nat} {C : Prop} (h : n + 5 <= 4) : C :=
  absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))
    (Nat.not_succ_le_zero n)

theorem coB_eq (xs : List (List Bool)) (k s W : Nat) (P0r P1r o f p cell : List Bool) :
    coB xs k s W P0r P1r o f p cell = (eqV f (rdL xs k (binV (rA P0r p)) s []) && offB xs k s W P1r o p cell) := rfl

theorem offB_t (xs : List (List Bool)) (k s W : Nat) (P1r o p L : List Bool) :
    offB xs k s W P1r o p (true :: L) =
      eqzB (addL false o (zB s ++ rdL xs k (binV (rA P1r L)) W [])) (zB s ++ rdL xs k (binV (rA P1r p)) W []) := rfl

theorem co_run (xs : List (List Bool)) (q : List IIns) (o k G B a12 a5 a6 Nn : Nat)
    (b1 b2 b3 e1 c1 c2 e2 : Nat)
    (a1 f1 a2 f2 a3 f3 Y Y2 E3 : Nat) (ps0 ps1 ps2 : List Bool)
    (d1 d2 d3 o4 e5 E4 : Nat) (h1 g1 h2 g2 h3 u1 u2 u3 mm : Nat) (qa0 qa1 qa2 : List Bool)
    (r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 : Nat) (h1' g1' h2' g2' h3' u1' u2' u3' mm' : Nat) (psC qb0 qb2 : List Bool)
    (he1 : CoPreAt q o k G (B + 8) (B + 9) B b1 b2 b3 e1)
    (he2 : CoLoadAt q e1 a12 a5 a6 (B + 10) (B + 9) c1 c2 e2)
    (he3 : CntChk2At q e2 k (B + 10) a1 f1 a2 f2 a3 f3 (B + 1) Y Y2 E3 Nn ps0 ps1 ps2)
    (he4 : OffChkAt q E3 k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B (B + 6) (B + 7) d1 d2 d3 o4 e5 E4 Nn E4 Nn
      h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 h1' g1' h2' g2' h3' u1' u2' u3' mm'
      psC qb0 qa1 qb2)
    (he5 : CoEndAt q E4 B)
    (hGB : G + 5 <= B \/ B + 26 <= G)
    (o12 : a12 < B \/ B + 26 <= a12) (o5 : a5 < B \/ B + 26 <= a5) (o6 : a6 < B \/ B + 26 <= a6)
    (m512 : Nat.beq a5 a12 = false) (m612 : Nat.beq a6 a12 = false) (m65 : Nat.beq a6 a5 = false)
    (gA12 : forall j, j <= 4 -> Nat.beq a12 (G + j) = false) (gA5 : forall j, j <= 4 -> Nat.beq a5 (G + j) = false)
    (gA6 : forall j, j <= 4 -> Nat.beq a6 (G + j) = false)
    (s W w : Nat) (l p : List Bool) (x : Nat -> List Bool)
    (h0 : x (G + 0) = onesL w) (hh1 : x (G + 1) = []) (hh2 : x (G + 2) = []) (hh3 : x (G + 3) = l)
    (hh4 : x (G + 4) = [])
    (x12 : x a12 = onesL s) (x5 : x a5 = onesL W) (x6 : x a6 = p)
    (hB : forall i, B <= i -> i < B + 26 -> x i = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (coB xs k s W ps0 qa1 (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) p
        (rdL xs k (binV (rA psC p)) W [])) (E4 + 26) Nn) y /\
      (coB xs k s W ps0 qa1 (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) p
          (rdL xs k (binV (rA psC p)) W []) = true ->
        (forall m, m < 26 -> y (B + m) = []) /\ (forall j, j <= 4 -> y (G + j) = x (G + j)) /\
        forall i, (i < B \/ B + 26 <= i) -> (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> y i = x i) := by
  have nb := Found.Pnp1325.nb
  -- (1) the two fields
  obtain ⟨N1, y1, R1, p0, p1, v0, v1, v2, v3, v4, _, vT, k1⟩ := Found.Pnp1585.copre_run xs q o k G (B + 8) (B + 9) B
    b1 b2 b3 e1 he1 (inG B G _ (lb B 8) (ub B 8 rfl) hGB) (inG B G _ (lb B 9) (ub B 9 rfl) hGB)
    (inG B G _ (lb B 0) (ub B 0 rfl) hGB) (inG B G _ (lb B 1) (ub B 1 rfl) hGB)
    (nb B 8 9 rfl) (nb B 8 0 rfl) (nb B 8 1 rfl) (nb B 9 0 rfl) (nb B 9 1 rfl) (nb B 0 1 rfl)
    w l x h0 hh1 hh2 hh3 hh4 (hB _ (lb B 8) (ub B 8 rfl)) (hB _ (lb B 9) (ub B 9 rfl))
    (hB _ (lb B 0) (ub B 0 rfl)) (hB _ (lb B 1) (ub B 1 rfl))
  -- block registers other than B, B + 1, B + 8, B + 9 stay empty
  have e1B : forall i, B <= i -> i < B + 26 -> Nat.beq i (B + 8) = false -> Nat.beq i (B + 9) = false ->
      Nat.beq i B = false -> Nat.beq i (B + 1) = false -> y1 i = [] := fun i i1 i2 i8 i9 i0 i1' => by
    rw [k1 i (fun j hj => gi B G i j i1 i2 hj hGB) i8 i9 i0 i1']; exact hB i i1 i2
  have sA : forall a, (a < B \/ B + 26 <= a) -> (forall j, j <= 4 -> Nat.beq a (G + j) = false) -> y1 a = x a :=
    fun a ha hg => k1 a hg (obi B a _ (lb B 8) (ub B 8 rfl) ha) (obi B a _ (lb B 9) (ub B 9 rfl) ha)
      (obi B a _ (lb B 0) (ub B 0 rfl) ha) (obi B a _ (lb B 1) (ub B 1 rfl) ha)
  -- (2) load the window
  have w9 : B + 9 < B + 10 \/ B + 10 + 16 <= B + 9 := inW B 9 rfl
  obtain ⟨N2, y2, R2, t12, t5, t6, _, s12, s5, s6, k2⟩ := Found.Pnp1587.coload_run xs q e1 a12 a5 a6 (B + 10) (B + 9)
    c1 c2 e2 he2 (outW B a12 o12) (outW B a5 o5) (outW B a6 o6) w9
    (obi B a12 _ (lb B 9) (ub B 9 rfl) o12) (obi B a5 _ (lb B 9) (ub B 9 rfl) o5) (obi B a6 _ (lb B 9) (ub B 9 rfl) o6)
    m512 m612 m65 (onesL s) (onesL W) p y1 ((sA a12 o12 gA12).trans x12) ((sA a5 o5 gA5).trans x5)
    ((sA a6 o6 gA6).trans x6) vT
    (e1B _ (lw B 12) (uw B 12 rfl) (sy (lwn B 8 12 rfl)) (sy (lwn B 9 12 rfl)) (sy (lwn B 0 12 rfl)) (sy (lwn B 1 12 rfl)))
    (e1B _ (lw B 5) (uw B 5 rfl) (sy (lwn B 8 5 rfl)) (sy (lwn B 9 5 rfl)) (sy (lwn B 0 5 rfl)) (sy (lwn B 1 5 rfl)))
    (e1B _ (lw B 6) (uw B 6 rfl) (sy (lwn B 8 6 rfl)) (sy (lwn B 9 6 rfl)) (sy (lwn B 0 6 rfl)) (sy (lwn B 1 6 rfl)))
  -- window registers other than 5, 6, 12 are empty
  have wz : forall c, Nat.ble (c + 1) 16 = true -> Nat.beq c 12 = false -> Nat.beq c 5 = false ->
      Nat.beq c 6 = false -> y2 (B + 10 + c) = [] := fun c hc c12 c5 c6 => by
    rw [k2 _ (nb (B + 10) c 12 c12) (nb (B + 10) c 5 c5) (nb (B + 10) c 6 c6) (sy (lwn B 9 c rfl))
      (sy (obi B a12 _ (lw B c) (uw B c hc) o12)) (sy (obi B a5 _ (lw B c) (uw B c hc) o5))
      (sy (obi B a6 _ (lw B c) (uw B c hc) o6))]
    exact e1B _ (lw B c) (uw B c hc) (sy (lwn B 8 c rfl)) (sy (lwn B 9 c rfl)) (sy (lwn B 0 c rfl)) (sy (lwn B 1 c rfl))
  -- low block registers keep their step-1 values
  have lo2 : forall m, Nat.ble (m + 1) 10 = true -> Nat.beq m 9 = false -> y2 (B + m) = y1 (B + m) := fun m hm h9 =>
    k2 _ (lwn B m 12 hm) (lwn B m 5 hm) (lwn B m 6 hm) (nb B m 9 h9)
      (sy (obi B a12 _ (lb B m) (Nat.lt_trans (Nat.add_lt_add_left (Lt m 10 hm) B) (ub B 10 rfl)) o12))
      (sy (obi B a5 _ (lb B m) (Nat.lt_trans (Nat.add_lt_add_left (Lt m 10 hm) B) (ub B 10 rfl)) o5))
      (sy (obi B a6 _ (lb B m) (Nat.lt_trans (Nat.add_lt_add_left (Lt m 10 hm) B) (ub B 10 rfl)) o6))
  -- registers outside the block after step 2
  have c2x : forall i, (i < B \/ B + 26 <= i) -> (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> y2 i = x i := by
    intro i hi hg
    cases q12 : Nat.beq i a12 with
    | true => have e := Nat.eq_of_beq_eq_true q12; subst e; exact s12.trans x12.symm
    | false =>
    cases q5 : Nat.beq i a5 with
    | true => have e := Nat.eq_of_beq_eq_true q5; subst e; exact s5.trans x5.symm
    | false =>
    cases q6 : Nat.beq i a6 with
    | true => have e := Nat.eq_of_beq_eq_true q6; subst e; exact s6.trans x6.symm
    | false =>
      rw [k2 i (obi B i _ (lw B 12) (uw B 12 rfl) hi) (obi B i _ (lw B 5) (uw B 5 rfl) hi)
        (obi B i _ (lw B 6) (uw B 6 rfl) hi) (obi B i _ (lb B 9) (ub B 9 rfl) hi) q12 q5 q6]
      exact k1 i hg (obi B i _ (lb B 8) (ub B 8 rfl) hi) (obi B i _ (lb B 9) (ub B 9 rfl) hi)
        (obi B i _ (lb B 0) (ub B 0 rfl) hi) (obi B i _ (lb B 1) (ub B 1 rfl) hi)
  have c2G : forall j, j <= 4 -> y2 (G + j) = x (G + j) := fun j hj => by
    have go := gout B G j hj hGB
    rw [k2 _ (obi B _ _ (lw B 12) (uw B 12 rfl) go) (obi B _ _ (lw B 5) (uw B 5 rfl) go)
      (obi B _ _ (lw B 6) (uw B 6 rfl) go) (obi B _ _ (lb B 9) (ub B 9 rfl) go)
      (sy (gA12 j hj)) (sy (gA5 j hj)) (sy (gA6 j hj))]
    match j, hj with
    | 0, _ => exact v0.trans h0.symm
    | 1, _ => exact v1.trans hh1.symm
    | 2, _ => exact v2.trans hh2.symm
    | 3, _ => exact v3.trans hh3.symm
    | 4, _ => exact v4.trans hh4.symm
    | _ + 5, h => exact le4_abs h
  -- (3) count compare
  have hf : y2 (B + 1) = fldA xs k (binV l) w 1 := (lo2 1 rfl rfl).trans p1
  obtain ⟨N3, y3, R3, acc⟩ := Found.Pnp1586.cntchk2_run xs q e2 k (B + 10) a1 f1 a2 f2 a3 f3 (B + 1) Y Y2 E3 Nn
    ps0 ps1 ps2 he3 (inW B 1 rfl) s W p (fldA xs k (binV l) w 1) y2
    (wz 1 rfl rfl rfl rfl) (wz 2 rfl rfl rfl rfl) (wz 3 rfl rfl rfl rfl) (wz 4 rfl rfl rfl rfl) t5 t12 t6
    (wz 7 rfl rfl rfl rfl) (wz 8 rfl rfl rfl rfl) (wz 13 rfl rfl rfl rfl) (wz 14 rfl rfl rfl rfl)
    (wz 15 rfl rfl rfl rfl) hf
  rw [coB_eq]
  generalize eqV (fldA xs k (binV l) w 1) (rdL xs k (binV (rA ps0 p)) s []) = b at R3 acc
  cases b with
  | false => exact ⟨N1 + (N2 + N3), y3, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 R3),
      fun h => nomatch (h : false = true)⟩
  | true =>
  obtain ⟨_, z13, z14, z15, z5, z12, z6, z1, z2, z3, z4, z7, z8, _, k3⟩ := acc rfl
  have R3' : IRuns xs q N3 e2 y2 E3 y3 := R3
  have c32 : forall i, (i < B \/ B + 26 <= i) -> y3 i = y2 i := fun i hi =>
    k3 i (outW B i hi) (obi B i _ (lb B 1) (ub B 1 rfl) hi)
  have lo3 : forall m, Nat.ble (m + 1) 10 = true -> Nat.beq m 1 = false -> Nat.beq m 9 = false ->
      y3 (B + m) = y1 (B + m) := fun m hm h1 h9 => by
    rw [k3 _ (inW B m hm) (nb B m 1 h1)]; exact lo2 m hm h9
  have ez : forall m, Nat.ble (m + 1) 10 = true -> Nat.beq m 0 = false -> Nat.beq m 1 = false ->
      Nat.beq m 8 = false -> Nat.beq m 9 = false -> y3 (B + m) = [] := fun m hm h0' h1 h8 h9 => by
    rw [lo3 m hm h1 h9]
    exact e1B _ (lb B m) (Nat.lt_trans (Nat.add_lt_add_left (Lt m 10 hm) B) (ub B 10 rfl)) (nb B m 8 h8) (nb B m 9 h9)
      (nb B m 0 h0') (nb B m 1 h1)
  have yP : y3 B = fldA xs k (binV l) w 0 := (lo3 0 rfl rfl rfl).trans p0
  have nbB := fun (m m' : Nat) (h : Nat.beq m m' = false) => nb B m m' h
  -- the tail common to the accepting branches
  have tail : forall (N4 : Nat) (y4 : Nat -> List Bool), IRuns xs q N4 E3 y3 E4 y4 ->
      (forall i, (i < B \/ B + 26 <= i) -> y4 i = y3 i) ->
      Exists fun N => Exists fun y => IRuns xs q N o x (E4 + 26) y /\
        ((forall m, m < 26 -> y (B + m) = []) /\ (forall j, j <= 4 -> y (G + j) = x (G + j)) /\
          forall i, (i < B \/ B + 26 <= i) -> (forall j, j <= 4 -> Nat.beq i (G + j) = false) -> y i = x i) := by
    intro N4 y4 R4 k4
    obtain ⟨N5, y5, R5, z5', k5⟩ := Found.Pnp1590.coend_run xs q E4 B he5 y4
    refine ⟨N1 + (N2 + (N3 + (N4 + N5))), y5, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2
      (iruns_seq xs q _ _ _ _ _ _ _ _ R3' (iruns_seq xs q _ _ _ _ _ _ _ _ R4 R5))), z5', ?_, ?_⟩
    · intro j hj
      have go := gout B G j hj hGB
      rw [k5 _ go, k4 _ go, c32 _ go]; exact c2G j hj
    · intro i hi hg
      rw [k5 i hi, k4 i hi, c32 i hi]; exact c2x i hi hg
  -- (4) offset compare on the claim cell
  cases hc : rdL xs k (binV (rA psC p)) W [] with
  | nil =>
    obtain ⟨N4, y4, R4, _⟩ := Found.Pnp1589.offchk_nil xs q E3 k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B (B + 6)
      (B + 7) d1 d2 d3 o4 e5 E4 Nn E4 Nn h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3
      h1' g1' h2' g2' h3' u1' u2' u3' mm' psC qb0 qa1 qb2 he4 rfl (inW B 2 rfl) (inW B 4 rfl) (inW B 5 rfl)
      (inW B 7 rfl) (nbB 2 4 rfl) (nbB 2 5 rfl) (nbB 2 7 rfl) (nbB 4 5 rfl) (nbB 4 7 rfl) (nbB 5 7 rfl)
      s W p y3 z1 z2 z3 z4 z5 z12 z6 z7 z8 z13 z14 z15
      (ez 2 rfl rfl rfl rfl rfl) (ez 4 rfl rfl rfl rfl rfl) (ez 5 rfl rfl rfl rfl rfl) (ez 7 rfl rfl rfl rfl rfl) hc
    exact ⟨N1 + (N2 + (N3 + N4)), y4, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2
      (iruns_seq xs q _ _ _ _ _ _ _ _ R3' R4)), fun h => nomatch (h : false = true)⟩
  | cons c L =>
    cases c with
    | false =>
      obtain ⟨N4, y4, R4, k4⟩ := Found.Pnp1583.offchk_off xs q E3 k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B
        (B + 6) (B + 7) d1 d2 d3 o4 e5 E4 Nn E4 Nn h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3
        h1' g1' h2' g2' h3' u1' u2' u3' mm' psC qb0 qa1 qb2 he4 (inW B 2 rfl) (inW B 4 rfl) (inW B 5 rfl)
        (inW B 7 rfl) (nbB 2 4 rfl) (nbB 2 5 rfl) (nbB 2 7 rfl) (nbB 4 5 rfl) (nbB 4 7 rfl) (nbB 5 7 rfl)
        s W p L y3 z1 z2 z3 z4 z5 z12 z6 z7 z8 z13 z14 z15
        (ez 2 rfl rfl rfl rfl rfl) (ez 4 rfl rfl rfl rfl rfl) (ez 5 rfl rfl rfl rfl rfl) (ez 7 rfl rfl rfl rfl rfl) hc
      obtain ⟨N, y, R, fin⟩ := tail N4 y4 R4 (fun i hi => k4 i (outW B i hi) (obi B i _ (lb B 2) (ub B 2 rfl) hi)
        (obi B i _ (lb B 4) (ub B 4 rfl) hi) (obi B i _ (lb B 5) (ub B 5 rfl) hi) (obi B i _ (lb B 7) (ub B 7 rfl) hi))
      exact ⟨N, y, R, fun _ => fin⟩
    | true =>
      obtain ⟨N4, y4, R4, _, _, k4⟩ := Found.Pnp1583.offchk_on xs q E3 k (B + 10) (B + 2) (B + 3) (B + 4) (B + 5) B
        (B + 6) (B + 7) d1 d2 d3 o4 e5 E4 Nn E4 Nn h1 g1 h2 g2 h3 u1 u2 u3 mm qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3
        h1' g1' h2' g2' h3' u1' u2' u3' mm' psC qb0 qa1 qb2 he4 (inW B 2 rfl) (inW B 3 rfl) (inW B 4 rfl)
        (inW B 5 rfl) (inW B 0 rfl) (inW B 6 rfl) (inW B 7 rfl)
        (nbB 2 3 rfl) (nbB 2 4 rfl) (nbB 2 5 rfl) (nbB 2 0 rfl) (nbB 2 6 rfl) (nbB 2 7 rfl)
        (nbB 3 4 rfl) (nbB 3 5 rfl) (nbB 3 0 rfl) (nbB 3 6 rfl) (nbB 3 7 rfl)
        (nbB 4 5 rfl) (nbB 4 0 rfl) (nbB 4 6 rfl) (nbB 4 7 rfl) (nbB 5 0 rfl) (nbB 5 6 rfl) (nbB 5 7 rfl)
        (nbB 0 6 rfl) (nbB 0 7 rfl) (nbB 6 7 rfl)
        s W (fldA xs k (binV l) w 0) p L y3 z1 z2 z3 z4 z5 z12 z6 z7 z8 z13 z14 z15
        (ez 2 rfl rfl rfl rfl rfl) (ez 3 rfl rfl rfl rfl rfl) (ez 4 rfl rfl rfl rfl rfl) (ez 5 rfl rfl rfl rfl rfl)
        yP (ez 6 rfl rfl rfl rfl rfl) (ez 7 rfl rfl rfl rfl rfl) hc
      rw [offB_t]
      generalize eqzB (addL false (fldA xs k (binV l) w 0) (zB s ++ rdL xs k (binV (rA qa1 L)) W []))
        (zB s ++ rdL xs k (binV (rA qa1 p)) W []) = z at R4
      cases z with
      | false => exact ⟨N1 + (N2 + (N3 + N4)), y4, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2
          (iruns_seq xs q _ _ _ _ _ _ _ _ R3' R4)), fun h => nomatch (h : false = true)⟩
      | true =>
        obtain ⟨N, y, R, fin⟩ := tail N4 y4 R4 (fun i hi => k4 i (outW B i hi)
          (obi B i _ (lb B 2) (ub B 2 rfl) hi) (obi B i _ (lb B 3) (ub B 3 rfl) hi)
          (obi B i _ (lb B 4) (ub B 4 rfl) hi) (obi B i _ (lb B 5) (ub B 5 rfl) hi)
          (obi B i _ (lb B 0) (ub B 0 rfl) hi) (obi B i _ (lb B 6) (ub B 6 rfl) hi) (obi B i _ (lb B 7) (ub B 7 rfl) hi))
        exact ⟨N, y, R, fun _ => fin⟩

end Found.Pnp1591

#print axioms Found.Pnp1591.co_run
#print axioms Found.Pnp1591.sy
#print axioms Found.Pnp1591.Lt
#print axioms Found.Pnp1591.obi
#print axioms Found.Pnp1591.gi
#print axioms Found.Pnp1591.inG
#print axioms Found.Pnp1591.gout
#print axioms Found.Pnp1591.lb
#print axioms Found.Pnp1591.ub
#print axioms Found.Pnp1591.lw
#print axioms Found.Pnp1591.uw
#print axioms Found.Pnp1591.outW
#print axioms Found.Pnp1591.inW
#print axioms Found.Pnp1591.lwn
#print axioms Found.Pnp1591.le4_abs
#print axioms Found.Pnp1591.coB_eq
#print axioms Found.Pnp1591.offB_t
