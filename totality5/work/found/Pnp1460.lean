/-
  T330 piece 1460. found/Pnp1460 -- the cover check of the immediate predecessor (route (a)-2,
  PNP_MAP note 91 progress 100, (C1)): the predecessor list of block j + 1 starts with j, so the
  block number jv of an item needs, unless it is 0, its predecessor jv - 1 in the J list or among the
  listed items so far. PredAt copies jv into R6 + 6, drains it while its bits are false (zero_run of
  Pnp1354): all false, done; otherwise empties it, copies jv again and calls the successor scan
  (micall_run of Pnp1459) on the J list (area R4) and then on the items (area R5). pred_cov: the run
  rejects, or reaches E and then jv is 0 or one more than an entry of the J list or of the first cnt
  items; the areas are back in their resting states and every other register is kept.

  succL, PredAt, pred_cov.
    * succL, PredAt; pred_cov.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1459
import found.Pnp1457

namespace Found.Pnp1460

open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1325 (nb)
open Found.Pnp1354 (zero_run)
open Found.Pnp1356 (allF_val)
open Found.Pnp1440 (cp1)
open Found.Pnp1454 (ent)
open Found.Pnp1455 (CSt)
open Found.Pnp1456 (cst_tr)
open Found.Pnp1457 (R6St)
open Found.Pnp1459 (MICallAt micall_run)

/-- The value is one more than one of the first n entries. -/
def succL (xs : List (List Bool)) (k P W rest n : Nat) (v : List Bool) : Prop :=
  Exists fun i => i < n /\ binV v = binV (ent xs k P W rest i) + 1

structure PredAt (q : List IIns) (o k R R4 R5 R6 PJs nJs Qs Cnt E Nn : Nat)
    (a1 a2 a3 a4 mi cd u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 : Nat) :
    Prop where
  c0 : CopyAt q o (R + 23) (R6 + 6) (R6 + 7) a1
  zt : inthI q a1 = some (.base (.pop (R6 + 6) E a1 a2))
  cl : ClrAt q a2 (R6 + 6) a3
  c1 : CopyAt q a3 (R + 23) (R6 + 6) (R6 + 7) a4
  mj : MICallAt q a4 k R4 (R6 + 6) PJs nJs cd mi u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  mm : MICallAt q mi k R5 (R6 + 6) Qs Cnt cd Nn w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14
  c2 : ClrAt q cd (R6 + 6) E

theorem pred_cov (xs : List (List Bool)) (q : List IIns) (o k R R4 R5 R6 PJs nJs Qs Cnt E Nn : Nat)
    (a1 a2 a3 a4 mi cd u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 : Nat)
    (he : PredAt q o k R R4 R5 R6 PJs nJs Qs Cnt E Nn a1 a2 a3 a4 mi cd u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14)
    (h4 : R + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6)
    (hPJ : PJs < R) (hnJ : nJs < R) (hQ : Qs < R) (hC : Cnt < R)
    (W rI Wc nJ cnt : Nat) (jv pj qs : List Bool) (x : Nat -> List Bool)
    (s4 : CSt R4 W 0 x) (s5 : CSt R5 W rI x) (s6 : R6St R6 Wc x)
    (x23 : x (R + 23) = jv) (xPJ : x PJs = pj) (xnJ : x nJs = onesL nJ) (xQ : x Qs = qs) (xC : x Cnt = onesL cnt) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x E y /\
        (binV jv = 0 \/ succL xs k (binV pj) W 0 nJ jv \/ succL xs k (binV qs) W rI cnt jv) /\
        CSt R4 W 0 y /\ CSt R5 W rI y /\ R6St R6 Wc y /\ forall i, (i < R4 \/ R6 + 92 <= i) -> y i = x i) \/
      IRuns xs q N o x Nn y := by
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  have l46 : R4 <= R6 := Nat.le_trans (Nat.le_add_right R4 92) (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6))
  have l56 : R5 <= R6 := Nat.le_trans (Nat.le_add_right R5 92) h6
  have b6 : forall z, z < R6 -> forall c, Nat.beq z (R6 + c) = false := fun z hz c =>
    nb_lt _ _ (Nat.lt_of_lt_of_le hz (Nat.le_add_right R6 c))
  have r23 : R + 23 < R6 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (L 23 rfl) R) h4) l46
  have sR : forall z, z < R -> z < R4 := fun z hz => Nat.lt_of_lt_of_le hz (Nat.le_trans (Nat.le_add_right R 92) h4)
  have a4l : forall c, c < 92 -> R4 + c < R6 := fun c hc =>
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R4) h5) l56
  have a5l : forall c, c < 92 -> R5 + c < R6 := fun c hc => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R5) h6
  have hi6 : forall i, R6 + 92 <= i -> Nat.beq i (R6 + 6) = false := fun i h =>
    nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (L 6 rfl) R6) h)
  -- the copy and the zero test
  obtain ⟨N1, y1, R1, b1, k1⟩ := cp1 xs q o (R + 23) (R6 + 6) (R6 + 7) a1 he.c0 (b6 _ r23 7) (nb R6 6 7 rfl) (b6 _ r23 6)
    jv x x23 s6.z6 s6.z7
  obtain ⟨N2, y2, _, R2, ok, k2⟩ := zero_run xs q a1 (R6 + 6) E a2 he.zt jv y1 b1
  have K2 : forall i, Nat.beq i (R6 + 6) = false -> y2 i = x i := fun i h => (k2 i h).trans (k1 i h)
  have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
  have stT : forall (z : Nat -> List Bool), (forall i, Nat.beq i (R6 + 6) = false -> z i = x i) -> z (R6 + 6) = [] ->
      CSt R4 W 0 z /\ CSt R5 W rI z /\ R6St R6 Wc z := fun z kz z6 =>
    ⟨cst_tr R4 W 0 x z s4 (fun c hc => kz _ (b6 _ (a4l c hc) 6)), cst_tr R5 W rI x z s5 (fun c hc => kz _ (b6 _ (a5l c hc) 6)),
      ⟨(kz _ (nb R6 1 6 rfl)).trans s6.g1, (kz _ (nb R6 2 6 rfl)).trans s6.g2, (kz _ (nb R6 3 6 rfl)).trans s6.g3,
        (kz _ (nb R6 4 6 rfl)).trans s6.g4, (kz _ (nb R6 5 6 rfl)).trans s6.z5, z6, (kz _ (nb R6 7 6 rfl)).trans s6.z7,
        (kz _ (nb R6 8 6 rfl)).trans s6.s8⟩⟩
  have frT : forall (z : Nat -> List Bool), (forall i, Nat.beq i (R6 + 6) = false -> z i = x i) ->
      forall i, (i < R4 \/ R6 + 92 <= i) -> z i = x i := fun z kz i hi => by
    cases hi with
    | inl h => exact kz i (b6 i (Nat.lt_of_lt_of_le h l46) 6)
    | inr h => exact kz i (hi6 i h)
  cases hz : Found.Pnp1354.allF jv with
  | true =>
    rw [hz] at R2
    have R12' := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    obtain ⟨c4, c5, c6⟩ := stT y2 K2 (ok hz)
    exact ⟨_, y2, Or.inl ⟨R12', Or.inl (allF_val jv hz), c4, c5, c6, frT y2 K2⟩⟩
  | false =>
    rw [hz] at R2
    have R12' := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    obtain ⟨y3, R3, c3, k3⟩ := clr_run xs q a2 (R6 + 6) a3 he.cl (y2 (R6 + 6)) y2 rfl
    obtain ⟨N4, y4, R4r, b4, k4⟩ := cp1 xs q a3 (R + 23) (R6 + 6) (R6 + 7) a4 he.c1 (b6 _ r23 7) (nb R6 6 7 rfl) (b6 _ r23 6)
      jv y3 ((k3 _ (b6 _ r23 6)).trans ((K2 _ (b6 _ r23 6)).trans x23)) c3
      ((k3 _ (nb R6 7 6 rfl)).trans ((K2 _ (nb R6 7 6 rfl)).trans s6.z7))
    have K4 : forall i, Nat.beq i (R6 + 6) = false -> y4 i = x i := fun i h => by rw [k4 i h, k3 i h]; exact K2 i h
    have R14 := iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ R12' R3) R4r
    have c43 : CSt R4 W 0 y4 := cst_tr R4 W 0 x y4 s4 (fun c hc => K4 _ (b6 _ (a4l c hc) 6))
    have c53 : CSt R5 W rI y4 := cst_tr R5 W rI x y4 s5 (fun c hc => K4 _ (b6 _ (a5l c hc) 6))
    have r6R4 : R4 + 92 <= R6 + 6 := Nat.le_trans (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6))
      (Nat.le_add_right R6 6)
    have r6R5 : R5 + 92 <= R6 + 6 := Nat.le_trans h6 (Nat.le_add_right R6 6)
    have sv : forall z, z < R -> y4 z = x z := fun z hz => K4 z (b6 z (Nat.lt_of_lt_of_le (sR z hz) l46) 6)
    have l45 : R4 <= R5 := Nat.le_trans (Nat.le_add_right R4 92) h5
    -- the closing clear from any state z agreeing with y4 off the two scan areas, with R6 + 6 = jv
    have fin : forall N0 (z : Nat -> List Bool), IRuns xs q N0 o x cd z ->
        (forall i, (i < R4 \/ R6 <= i) -> z i = y4 i) -> CSt R4 W 0 z -> CSt R5 W rI z ->
        Exists fun y => IRuns xs q (N0 + ((z (R6 + 6)).length + 1)) o x E y /\ CSt R4 W 0 y /\ CSt R5 W rI y /\
          R6St R6 Wc y /\ forall i, (i < R4 \/ R6 + 92 <= i) -> y i = x i := by
      intro N0 z Rz kz c4 c5
      obtain ⟨y5, R5c, c6, k5⟩ := clr_run xs q cd (R6 + 6) E he.c2 (z (R6 + 6)) z rfl
      have Z : forall c, Nat.beq c 6 = false -> y5 (R6 + c) = x (R6 + c) := fun c h => by
        rw [k5 _ (nb R6 c 6 h), kz _ (Or.inr (Nat.le_add_right R6 c))]; exact K4 _ (nb R6 c 6 h)
      refine ⟨y5, iruns_seq xs q N0 _ _ _ _ _ _ _ Rz R5c, cst_tr R4 W 0 z y5 c4 (fun c hc => k5 _ (b6 _ (a4l c hc) 6)),
        cst_tr R5 W rI z y5 c5 (fun c hc => k5 _ (b6 _ (a5l c hc) 6)),
        ⟨(Z 1 rfl).trans s6.g1, (Z 2 rfl).trans s6.g2, (Z 3 rfl).trans s6.g3, (Z 4 rfl).trans s6.g4,
          (Z 5 rfl).trans s6.z5, c6, (Z 7 rfl).trans s6.z7, (Z 8 rfl).trans s6.s8⟩, fun i hi => ?_⟩
      cases hi with
      | inl h =>
        have h6 : i < R6 := Nat.lt_of_lt_of_le h l46
        rw [k5 i (b6 i h6 6), kz i (Or.inl h)]; exact K4 i (b6 i h6 6)
      | inr h =>
        rw [k5 i (hi6 i h), kz i (Or.inr (Nat.le_trans (Nat.le_add_right R6 92) h))]; exact K4 i (hi6 i h)
    obtain ⟨N5, y5, r5⟩ := micall_run xs q a4 k R4 (R6 + 6) PJs nJs cd mi u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
      he.mj (Or.inr r6R4) (Or.inl (sR _ hPJ)) (Or.inl (sR _ hnJ)) W 0 nJ pj jv y4 c43 ((sv _ hPJ).trans xPJ)
      ((sv _ hnJ).trans xnJ) b4
    cases r5 with
    | inl A =>
      obtain ⟨R5r, mem, cs4, fr5⟩ := A
      obtain ⟨y, Ry, s4', s5', s6', fr⟩ := fin _ y5 (iruns_seq xs q _ N5 _ _ _ _ _ _ R14 R5r)
        (fun i hi => by
          cases hi with
          | inl h => exact fr5 i (Or.inl h)
          | inr h => exact fr5 i (Or.inr (Nat.le_trans (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6)) h)))
        cs4 (cst_tr R5 W rI y4 y5 c53 (fun c hc => fr5 _ (Or.inr (Nat.le_trans h5 (Nat.le_add_right R5 c)))))
      exact ⟨_, y, Or.inl ⟨Ry, Or.inr (Or.inl mem), s4', s5', s6', fr⟩⟩
    | inr B =>
      obtain ⟨R5r, _, cs4, fr5⟩ := B
      have fr5' : forall i, (i < R4 \/ R4 + 92 <= i) -> y5 i = y4 i := fr5
      obtain ⟨N6, y6, r6⟩ := micall_run xs q mi k R5 (R6 + 6) Qs Cnt cd Nn w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14
        he.mm (Or.inr r6R5) (Or.inl (Nat.lt_of_lt_of_le (sR _ hQ) l45))
        (Or.inl (Nat.lt_of_lt_of_le (sR _ hC) l45)) W rI cnt qs jv y5
        (cst_tr R5 W rI y4 y5 c53 (fun c hc => fr5' _ (Or.inr (Nat.le_trans h5 (Nat.le_add_right R5 c)))))
        ((fr5' _ (Or.inl (sR _ hQ))).trans ((sv _ hQ).trans xQ)) ((fr5' _ (Or.inl (sR _ hC))).trans ((sv _ hC).trans xC))
        ((fr5' _ (Or.inr r6R4)).trans b4)
      have R56 := iruns_seq xs q _ N5 _ _ _ _ _ _ R14 R5r
      cases r6 with
      | inr B6 => exact ⟨_, y6, Or.inr (iruns_seq xs q _ N6 _ _ _ _ _ _ R56 B6.1)⟩
      | inl A6 =>
        obtain ⟨R6r, mem, cs5, fr6⟩ := A6
        have fr6' : forall i, (i < R5 \/ R5 + 92 <= i) -> y6 i = y5 i := fr6
        obtain ⟨y, Ry, s4', s5', s6', fr⟩ := fin _ y6 (iruns_seq xs q _ N6 _ _ _ _ _ _ R56 R6r)
          (fun i hi => by
            cases hi with
            | inl h =>
              rw [fr6' i (Or.inl (Nat.lt_of_lt_of_le h l45))]
              exact fr5' i (Or.inl h)
            | inr h =>
              rw [fr6' i (Or.inr (Nat.le_trans h6 h))]
              exact fr5' i (Or.inr (Nat.le_trans (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6)) h)))
          (cst_tr R4 W 0 y5 y6 cs4 (fun c hc => fr6' _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R4) h5)))) cs5
        exact ⟨_, y, Or.inl ⟨Ry, Or.inr (Or.inr mem), s4', s5', s6', fr⟩⟩

end Found.Pnp1460

#print axioms Found.Pnp1460.pred_cov
