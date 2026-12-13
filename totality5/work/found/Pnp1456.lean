/-
  T330 piece 1456. found/Pnp1456 -- the cover check of one claim (route (a)-2, PNP_MAP note 91
  progress 99, (C1)): the claim table entry of the item's block (R + 23) at the slot bits ps is read
  through a pointer (PtrAt, Pnp1343) in an area from R6 (reader group R6 + 1 .. R6 + 4, pointer
  R6 + 5, entry R6 + 6, scratch R6 + 7, width supply R6 + 8). Its flag bit is popped: off, the claim
  names no earlier toucher; on, the rest u is looked up in the J list (mcall_run of Pnp1455 in the
  area R4) and, if absent, in the listed items so far (area R5). ClmCovAt; clm_cov: the run rejects,
  or it reaches E and then the claim entry is a flag-off entry or names a block that is in the J
  list or among the first cnt items; the three areas are back in their resting states and every other
  register is kept.

  memL, cov1, cst_tr, ClmCovAt, clm_cov.
    * memL, cov1, ClmCovAt; clm_cov.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1455
import found.Pnp1343

namespace Found.Pnp1456

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (CopyAt rA)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1325 (nb)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1440 (cp1)
open Found.Pnp1454 (ent)
open Found.Pnp1455 (CSt MCallAt mcall_run)

/-- Membership of a value among the first n entries. -/
def memL (xs : List (List Bool)) (k P W rest n : Nat) (u : List Bool) : Prop :=
  Exists fun i => i < n /\ binV (ent xs k P W rest i) = binV u

/-- What a passed claim says. -/
def cov1 (c : List Bool) (A B : List Bool -> Prop) : Prop :=
  match c with
  | [] => True
  | b :: u => match b with
    | true => A u \/ B u
    | false => True

theorem cst_tr (R W rest : Nat) (x y : Nat -> List Bool) (h : CSt R W rest x)
    (k : forall c, c < 92 -> y (R + c) = x (R + c)) : CSt R W rest y := by
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  exact ⟨⟨(k 13 (L 13 rfl)).trans h.a.g0, (k 14 (L 14 rfl)).trans h.a.g1, (k 15 (L 15 rfl)).trans h.a.g2,
    (k 17 (L 17 rfl)).trans h.a.g4, (k 19 (L 19 rfl)).trans h.a.z19, (k 20 (L 20 rfl)).trans h.a.z20,
    (k 21 (L 21 rfl)).trans h.a.z21, (k 24 (L 24 rfl)).trans h.a.z24, (k 25 (L 25 rfl)).trans h.a.w25,
    (k 26 (L 26 rfl)).trans h.a.z26, (k 27 (L 27 rfl)).trans h.a.z27⟩,
    (k 16 (L 16 rfl)).trans h.z16, (k 23 (L 23 rfl)).trans h.z23, (k 28 (L 28 rfl)).trans h.z28⟩

structure ClmCovAt (q : List IIns) (o k R R4 R5 R6 PJs nJs Qs Cnt E Nn : Nat) (ps : List Bool)
    (a1 a2 a3 a4 mi cd u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : Nat) : Prop where
  c0 : CopyAt q o (R + 23) (R6 + 5) (R6 + 7) a1
  pt : PtrAt q a1 k (R6 + 8) R6 (R6 + 5) (R6 + 6) a2 ps
  pf : inthI q a2 = some (.base (.pop (R6 + 6) Nn a3 a4))
  off : ClrAt q a3 (R6 + 6) E
  mj : MCallAt q a4 k R4 (R6 + 6) PJs nJs cd mi u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
  mm : MCallAt q mi k R5 (R6 + 6) Qs Cnt cd Nn w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12
  cl : ClrAt q cd (R6 + 6) E

theorem clm_cov (xs : List (List Bool)) (q : List IIns) (o k R R4 R5 R6 PJs nJs Qs Cnt E Nn : Nat) (ps : List Bool)
    (a1 a2 a3 a4 mi cd u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 : Nat)
    (he : ClmCovAt q o k R R4 R5 R6 PJs nJs Qs Cnt E Nn ps a1 a2 a3 a4 mi cd u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12
      w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12)
    (h4 : R + 92 <= R4) (h5 : R4 + 92 <= R5) (h6 : R5 + 92 <= R6)
    (hPJ : PJs < R) (hnJ : nJs < R) (hQ : Qs < R) (hC : Cnt < R)
    (W rI Wc nJ cnt : Nat) (jv pj qs : List Bool) (x : Nat -> List Bool)
    (s4 : CSt R4 W 0 x) (s5 : CSt R5 W rI x)
    (g1 : x (R6 + 1) = []) (g2 : x (R6 + 2) = []) (g3 : x (R6 + 3) = []) (g4 : x (R6 + 4) = [])
    (z5 : x (R6 + 5) = []) (z6 : x (R6 + 6) = []) (z7 : x (R6 + 7) = []) (s8 : x (R6 + 8) = onesL Wc)
    (x23 : x (R + 23) = jv) (xPJ : x PJs = pj) (xnJ : x nJs = onesL nJ) (xQ : x Qs = qs) (xC : x Cnt = onesL cnt) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x E y /\
        cov1 (rdL xs k (binV (rA ps jv)) Wc []) (memL xs k (binV pj) W 0 nJ) (memL xs k (binV qs) W rI cnt) /\
        CSt R4 W 0 y /\ CSt R5 W rI y /\ y (R6 + 1) = [] /\ y (R6 + 2) = [] /\ y (R6 + 3) = [] /\
        y (R6 + 4) = [] /\ y (R6 + 5) = [] /\ y (R6 + 6) = [] /\ y (R6 + 7) = [] /\ y (R6 + 8) = onesL Wc /\
        forall i, (i < R4 \/ R6 + 92 <= i) -> y i = x i) \/
      IRuns xs q N o x Nn y := by
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  have l46 : R4 <= R6 := Nat.le_trans (Nat.le_add_right R4 92) (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6))
  have l56 : R5 <= R6 := Nat.le_trans (Nat.le_add_right R5 92) h6
  have lR4 : R + 92 <= R4 := h4
  have b6 : forall z, z < R6 -> forall c, Nat.beq z (R6 + c) = false := fun z hz c =>
    nb_lt _ _ (Nat.lt_of_lt_of_le hz (Nat.le_add_right R6 c))
  have b6' : forall z, z < R6 -> forall c, Nat.beq (R6 + c) z = false := fun z hz c => hcd' _ _ (b6 z hz c)
  have r23 : R + 23 < R6 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (L 23 rfl) R) lR4) l46
  have sR : forall z, z < R -> z < R4 := fun z hz => Nat.lt_of_lt_of_le hz (Nat.le_trans (Nat.le_add_right R 92) lR4)
  have a4l : forall c, c < 92 -> R4 + c < R6 := fun c hc =>
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R4) h5) l56
  have a5l : forall c, c < 92 -> R5 + c < R6 := fun c hc => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R5) h6
  have o6 : forall j, 1 <= j -> j <= 4 -> forall c, 4 < c -> Nat.beq (R6 + c) (R6 + j) = false := fun j _ hj c hc =>
    nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj hc) R6)
  -- 1: the block number into the pointer register
  obtain ⟨N1, y1, R1, b1, k1⟩ := cp1 xs q o (R + 23) (R6 + 5) (R6 + 7) a1 he.c0 (b6 _ r23 7) (nb R6 5 7 rfl) (b6 _ r23 5)
    jv x x23 z5 z7
  -- 2: the claim entry through the pointer
  obtain ⟨N2, y2, _, R2, yS, q1, q2, q3, q4, yP, yD, k2⟩ := ptr_run xs q a1 k (R6 + 8) R6 (R6 + 5) (R6 + 6) a2 ps he.pt
    (fun j a b => o6 j a b 6 (Nat.le_of_ble_eq_true rfl)) (nb R6 8 6 rfl) (fun j a b => o6 j a b 8 (Nat.le_of_ble_eq_true rfl))
    (fun j a b => o6 j a b 5 (Nat.le_of_ble_eq_true rfl)) (nb R6 5 6 rfl) (nb R6 5 8 rfl) Wc jv [] y1
    ((k1 _ (nb R6 8 5 rfl)).trans s8) ((k1 _ (nb R6 1 5 rfl)).trans g1) ((k1 _ (nb R6 2 5 rfl)).trans g2)
    ((k1 _ (nb R6 3 5 rfl)).trans g3) ((k1 _ (nb R6 4 5 rfl)).trans g4) b1 ((k1 _ (nb R6 6 5 rfl)).trans z6)
  have K2 : forall i, i < R6 -> y2 i = x i := fun i hi => by
    rw [k2 i (fun j _ _ => b6 i hi j) (b6 i hi 6) (b6 i hi 8) (b6 i hi 5), k1 i (b6 i hi 5)]
  have K2h : forall i, R6 + 92 <= i -> y2 i = x i := fun i hi => by
    have g : forall c, c < 92 -> Nat.beq i (R6 + c) = false := fun c hc =>
      nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R6) hi)
    rw [k2 i (fun j _ hj => g j (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl))) (g 6 (L 6 rfl)) (g 8 (L 8 rfl))
      (g 5 (L 5 rfl)), k1 i (g 5 (L 5 rfl))]
  have z72 : y2 (R6 + 7) = [] := by
    rw [k2 _ (fun j a b => o6 j a b 7 (Nat.le_of_ble_eq_true rfl)) (nb R6 7 6 rfl) (nb R6 7 8 rfl) (nb R6 7 5 rfl),
      k1 _ (nb R6 7 5 rfl)]; exact z7
  have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
  generalize hc : rdL xs k (binV (rA ps jv)) Wc [] = c at yD
  cases c with
  | nil => exact ⟨_, y2, Or.inr (iruns_seq xs q _ 1 _ _ _ _ _ _ R12 (irun1_pop_nil xs q a2 (R6 + 6) Nn a3 a4 he.pf y2 yD))⟩
  | cons b u =>
    have R3 := irun1_pop_cons xs q a2 (R6 + 6) Nn a3 a4 he.pf y2 b u yD
    let y3 := upd y2 (R6 + 6) u
    have K3 : forall i, Nat.beq i (R6 + 6) = false -> y3 i = y2 i := fun i h => upd_other y2 _ i u h
    have R13 := iruns_seq xs q _ 1 _ _ _ _ _ _ R12 R3
    -- the closing clear and the final facts, from any state z agreeing with y3 off the two scan areas
    have fin : forall N0 (z : Nat -> List Bool), IRuns xs q N0 o x cd z ->
        (forall i, (i < R4 \/ R6 <= i) -> Nat.beq i (R6 + 6) = false -> z i = y3 i) -> CSt R4 W 0 z -> CSt R5 W rI z ->
        Exists fun y => IRuns xs q (N0 + ((z (R6 + 6)).length + 1)) o x E y /\ CSt R4 W 0 y /\ CSt R5 W rI y /\
          y (R6 + 1) = [] /\ y (R6 + 2) = [] /\ y (R6 + 3) = [] /\ y (R6 + 4) = [] /\ y (R6 + 5) = [] /\ y (R6 + 6) = [] /\
          y (R6 + 7) = [] /\ y (R6 + 8) = onesL Wc /\ forall i, (i < R4 \/ R6 + 92 <= i) -> y i = x i := by
      intro N0 z Rz kz c4 c5
      obtain ⟨y5, R5c, c6, k5⟩ := clr_run xs q cd (R6 + 6) E he.cl (z (R6 + 6)) z rfl
      have Z : forall c, Nat.beq c 6 = false -> y5 (R6 + c) = y2 (R6 + c) := fun c h => by
        rw [k5 _ (nb R6 c 6 h), kz _ (Or.inr (Nat.le_add_right R6 c)) (nb R6 c 6 h), K3 _ (nb R6 c 6 h)]
      refine ⟨y5, iruns_seq xs q N0 _ _ _ _ _ _ _ Rz R5c, cst_tr R4 W 0 z y5 c4 (fun c hc => k5 _ (b6 _ (a4l c hc) 6)),
        cst_tr R5 W rI z y5 c5 (fun c hc => k5 _ (b6 _ (a5l c hc) 6)), (Z 1 rfl).trans q1, (Z 2 rfl).trans q2,
        (Z 3 rfl).trans q3, (Z 4 rfl).trans q4, (Z 5 rfl).trans yP, c6, (Z 7 rfl).trans z72, (Z 8 rfl).trans yS,
        fun i hi => ?_⟩
      cases hi with
      | inl h =>
        have h6 : i < R6 := Nat.lt_of_lt_of_le h l46
        rw [k5 i (b6 i h6 6), kz i (Or.inl h) (b6 i h6 6), K3 i (b6 i h6 6)]; exact K2 i h6
      | inr h =>
        have g6 : Nat.beq i (R6 + 6) = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (L 6 rfl) R6) h)
        rw [k5 i g6, kz i (Or.inr (Nat.le_trans (Nat.le_add_right R6 92) h)) g6, K3 i g6]; exact K2h i h
    cases b with
    | false =>
      obtain ⟨y4, R4c, c6, k4⟩ := clr_run xs q a3 (R6 + 6) E he.off (y3 (R6 + 6)) y3 rfl
      have K4 : forall i, Nat.beq i (R6 + 6) = false -> y4 i = y2 i := fun i h => (k4 i h).trans (K3 i h)
      refine ⟨_, y4, Or.inl ⟨iruns_seq xs q _ _ _ _ _ _ _ _ R13 R4c, trivial,
        cst_tr R4 W 0 x y4 s4 (fun c hc => (K4 _ (b6 _ (a4l c hc) 6)).trans (K2 _ (a4l c hc))),
        cst_tr R5 W rI x y4 s5 (fun c hc => (K4 _ (b6 _ (a5l c hc) 6)).trans (K2 _ (a5l c hc))),
        (K4 _ (nb R6 1 6 rfl)).trans q1, (K4 _ (nb R6 2 6 rfl)).trans q2, (K4 _ (nb R6 3 6 rfl)).trans q3,
        (K4 _ (nb R6 4 6 rfl)).trans q4, (K4 _ (nb R6 5 6 rfl)).trans yP, c6, (K4 _ (nb R6 7 6 rfl)).trans z72,
        (K4 _ (nb R6 8 6 rfl)).trans yS, fun i hi => ?_⟩⟩
      cases hi with
      | inl h =>
        have h6 : i < R6 := Nat.lt_of_lt_of_le h l46
        rw [K4 i (b6 i h6 6)]; exact K2 i h6
      | inr h =>
        have g6 : Nat.beq i (R6 + 6) = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (L 6 rfl) R6) h)
        rw [K4 i g6]; exact K2h i h
    | true =>
      have c43 : CSt R4 W 0 y3 := cst_tr R4 W 0 x y3 s4 (fun c hc => (K3 _ (b6 _ (a4l c hc) 6)).trans (K2 _ (a4l c hc)))
      have c53 : CSt R5 W rI y3 := cst_tr R5 W rI x y3 s5 (fun c hc => (K3 _ (b6 _ (a5l c hc) 6)).trans (K2 _ (a5l c hc)))
      have r6R4 : R4 + 92 <= R6 + 6 := Nat.le_trans (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6))
        (Nat.le_add_right R6 6)
      have r6R5 : R5 + 92 <= R6 + 6 := Nat.le_trans h6 (Nat.le_add_right R6 6)
      have v3 : y3 (R6 + 6) = u := upd_same y2 _ u
      have sv : forall z, z < R -> y3 z = x z := fun z hz =>
        (K3 z (b6 z (Nat.lt_of_lt_of_le (sR z hz) l46) 6)).trans (K2 z (Nat.lt_of_lt_of_le (sR z hz) l46))
      obtain ⟨N5, y5, r5⟩ := mcall_run xs q a4 k R4 (R6 + 6) PJs nJs cd mi u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 he.mj
        (Or.inr r6R4) (Or.inl (sR _ hPJ)) (Or.inl (sR _ hnJ)) W 0 nJ pj u y3 c43 ((sv _ hPJ).trans xPJ)
        ((sv _ hnJ).trans xnJ) v3
      cases r5 with
      | inl A =>
        obtain ⟨R5r, mem, cs4, fr5⟩ := A
        obtain ⟨y, Ry, s4', s5', e1, e2, e3, e4, e5, e6, e7, e8, fr⟩ := fin _ y5 (iruns_seq xs q _ N5 _ _ _ _ _ _ R13 R5r)
          (fun i hi _ => by
            cases hi with
            | inl h => exact fr5 i (Or.inl h)
            | inr h => exact fr5 i (Or.inr (Nat.le_trans (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6)) h)))
          cs4 (cst_tr R5 W rI y3 y5 c53 (fun c hc => fr5 _ (Or.inr (Nat.le_trans h5 (Nat.le_add_right R5 c)))))
        exact ⟨_, y, Or.inl ⟨Ry, Or.inl mem, s4', s5', e1, e2, e3, e4, e5, e6, e7, e8, fr⟩⟩
      | inr B =>
        obtain ⟨R5r, _, cs4, fr5⟩ := B
        have fr5' : forall i, (i < R4 \/ R4 + 92 <= i) -> y5 i = y3 i := fr5
        obtain ⟨N6, y6, r6⟩ := mcall_run xs q mi k R5 (R6 + 6) Qs Cnt cd Nn w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 he.mm
          (Or.inr r6R5) (Or.inl (Nat.lt_of_lt_of_le (sR _ hQ) (Nat.le_trans (Nat.le_add_right R4 92) h5)))
          (Or.inl (Nat.lt_of_lt_of_le (sR _ hC) (Nat.le_trans (Nat.le_add_right R4 92) h5))) W rI cnt qs u y5
          (cst_tr R5 W rI y3 y5 c53 (fun c hc => fr5' _ (Or.inr (Nat.le_trans h5 (Nat.le_add_right R5 c)))))
          ((fr5' _ (Or.inl (sR _ hQ))).trans ((sv _ hQ).trans xQ)) ((fr5' _ (Or.inl (sR _ hC))).trans ((sv _ hC).trans xC))
          ((fr5' _ (Or.inr r6R4)).trans v3)
        have R56 := iruns_seq xs q _ N5 _ _ _ _ _ _ R13 R5r
        cases r6 with
        | inr B6 => exact ⟨_, y6, Or.inr (iruns_seq xs q _ N6 _ _ _ _ _ _ R56 B6.1)⟩
        | inl A6 =>
          obtain ⟨R6r, mem, cs5, fr6⟩ := A6
          have fr6' : forall i, (i < R5 \/ R5 + 92 <= i) -> y6 i = y5 i := fr6
          obtain ⟨y, Ry, s4', s5', e1, e2, e3, e4, e5, e6, e7, e8, fr⟩ := fin _ y6 (iruns_seq xs q _ N6 _ _ _ _ _ _ R56 R6r)
            (fun i hi _ => by
              cases hi with
              | inl h =>
                rw [fr6' i (Or.inl (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R4 92) h5)))]
                exact fr5' i (Or.inl h)
              | inr h =>
                rw [fr6' i (Or.inr (Nat.le_trans h6 h))]
                exact fr5' i (Or.inr (Nat.le_trans (Nat.le_trans h5 (Nat.le_trans (Nat.le_add_right R5 92) h6)) h)))
            (cst_tr R4 W 0 y5 y6 cs4 (fun c hc => fr6' _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R4) h5)))) cs5
          exact ⟨_, y, Or.inl ⟨Ry, Or.inr mem, s4', s5', e1, e2, e3, e4, e5, e6, e7, e8, fr⟩⟩

end Found.Pnp1456

#print axioms Found.Pnp1456.cst_tr
#print axioms Found.Pnp1456.clm_cov
