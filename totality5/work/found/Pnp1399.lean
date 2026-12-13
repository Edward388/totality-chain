/-
  T330 piece 1399. found/Pnp1399 -- the second skip check on the tape (route (a)-2, step (viii), PNP_MAP
  note 91 progress 77): SelNAt is SelAt (Pnp1372) with its two branches swapped, so it checks
  selB (!d) (seln_run). With the claim flag list, the bit list, the high bits of lo, the high bits of
  the source start, the low bits of lo and the skip field at R + 0 .. R + 5, Sk1At works as Sk0At
  (Pnp1398) with SelNAt in place of SelAt and ZsAt (Pnp1397: the skip field is |low| zero bits
  followed by the bit) in place of SufAt. skP1 is the Boolean it computes and skP1_ok gives skOk1
  (Pnp1380) at s = |low|. sk1_run: it ends at bsel (skP1 ...) Y Nn, keeping every register below R + 6
  or from R + 14 on).

  SelNAt, skP1, Sk1At, cost1s; seln_run, skP1_ok, sk1_run.
    * SelNAt, skP1, Sk1At; seln_run, skP1_ok, sk1_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1398

namespace Found.Pnp1399

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp1289 (hcd')
open Found.Pnp70 (bsel)
open Found.Pnp1294 (CopyAt)
open Found.Pnp1352 (zB)
open Found.Pnp1353 (eqB eqB_refl EqBAt eqb_run)
open Found.Pnp1371 (IncAt inc_run)
open Found.Pnp1372 (selB)
open Found.Pnp1380 (skOk1)
open Found.Pnp1393 (nR nR' cp_run)
open Found.Pnp1397 (zsB zsB_sound ZsAt zs_run)
open Found.Pnp1398 (owz)

structure SelNAt (q : List IIns) (o c a b Y Nn : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop c Nn (o + 5) (o + 1)))
  eq : EqBAt q (o + 1) a b Y Nn
  inc : IncAt q (o + 5) a b Y Nn

/-- Plus one (bit false) or equal (bit true). -/
theorem seln_run (xs : List (List Bool)) (q : List IIns) (o c a b Y Nn : Nat) (he : SelNAt q o c a b Y Nn)
    (hab : Nat.beq a b = false) (hca : Nat.beq c a = false) (hcb : Nat.beq c b = false)
    (d : Bool) (lc la lb : List Bool) (x : Nat -> List Bool) (hc : x c = d :: lc) (ha : x a = la) (hb : x b = lb) :
    Exists fun N => Exists fun y => N <= 2 * la.length + 3 /\ IRuns xs q N o x (bsel (selB (!d) la lb) Y Nn) y /\
      (selB (!d) la lb = true -> y a = [] /\ y b = []) /\ y c = lc /\
      forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i c = false -> y i = x i := by
  let x1 := upd x c lc
  have x1a : x1 a = la := by show upd x c lc a = la; rw [upd_other x c a lc (hcd' a c hca)]; exact ha
  have x1b : x1 b = lb := by show upd x c lc b = lb; rw [upd_other x c b lc (hcd' b c hcb)]; exact hb
  have x1c : x1 c = lc := upd_same x c lc
  have k1 : forall i, Nat.beq i c = false -> x1 i = x i := fun i hi => upd_other x c i lc hi
  have e3 : forall N, N <= 2 * la.length + 2 -> 1 + N <= 2 * la.length + 3 := fun N h => by
    have t := Nat.add_le_add_left h 1
    have e : 1 + (2 * la.length + 2) = 2 * la.length + 3 := by lib_nat
    rw [e] at t; exact t
  cases d with
  | true =>
    have s0 : IRuns xs q 1 o x (o + 1) x1 := irun1_pop_cons xs q o c Nn (o + 5) (o + 1) he.i0 x true lc hc
    obtain ⟨N, y, bN, R, ok, yk⟩ := eqb_run xs q (o + 1) a b Y Nn he.eq hab la lb x1 x1a x1b
    exact ⟨1 + N, y, e3 N bN, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, ok, by rw [yk c hca hcb]; exact x1c,
      fun i h1 h2 h3 => by rw [yk i h1 h2]; exact k1 i h3⟩
  | false =>
    have s0 : IRuns xs q 1 o x (o + 5) x1 := irun1_pop_cons xs q o c Nn (o + 5) (o + 1) he.i0 x false lc hc
    obtain ⟨N, y, bN, R, ok, yk⟩ := inc_run xs q (o + 5) a b Y Nn he.inc hab la lb x1 x1a x1b
    exact ⟨1 + N, y, e3 N bN, iruns_seq xs q 1 N _ _ _ _ _ _ s0 R, ok, by rw [yk c hca hcb]; exact x1c,
      fun i h1 h2 h3 => by rw [yk i h1 h2]; exact k1 i h3⟩

def skP1 : List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> List Bool -> Bool
  | [], _, _, _, _, _ => false
  | false :: _, _, _, _, _, _ => true
  | true :: _, [], _, _, _, _ => false
  | true :: _, d :: rd, h0, hi, low, kb => selB (!d) h0 hi && zsB low kb (d :: rd)

theorem skP1_ok : forall (fl : Bool) (rf : List Bool) (d : Bool) (rd h0 hi low kb : List Bool),
    skP1 (fl :: rf) (d :: rd) h0 hi low kb = true -> skOk1 fl h0 hi kb d low.length = true
  | false, _, _, _, _, _, _, _, _ => rfl
  | true, rf, d, rd, h0, hi, low, kb, h => by
    have a := Found.Pnp1380.andT _ _ h
    show (selB (!d) h0 hi && eqB kb (zB low.length ++ [d])) = true
    rw [a.1, zsB_sound d rd low kb a.2, eqB_refl]; rfl

structure Sk1At (q : List IIns) (o R a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 0) (R + 12) (R + 6) a1
  p1 : inthI q a1 = some (.base (.pop (R + 12) Nn Y a2))
  c2 : CopyAt q a2 (R + 1) (R + 7) (R + 6) a3
  c3 : CopyAt q a3 (R + 1) (R + 13) (R + 6) a4
  c4 : CopyAt q a4 (R + 2) (R + 8) (R + 6) a5
  c5 : CopyAt q a5 (R + 3) (R + 9) (R + 6) a6
  se : SelNAt q a6 (R + 13) (R + 8) (R + 9) a7 Nn
  c6 : CopyAt q a7 (R + 4) (R + 10) (R + 6) a8
  c7 : CopyAt q a8 (R + 5) (R + 11) (R + 6) a9
  su : ZsAt q a9 (R + 10) (R + 11) (R + 7) Y Nn

def cost1s (fl dl h0 hi low kb : List Bool) : Nat :=
  (7 * fl.length + 2) + (1 + ((7 * dl.length + 2) + ((7 * dl.length + 2) + ((7 * h0.length + 2) +
    ((7 * hi.length + 2) + ((2 * h0.length + 3) + ((7 * low.length + 2) + ((7 * kb.length + 2) + (2 * low.length + 4)))))))))

theorem sk1_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn : Nat)
    (he : Sk1At q o R a1 a2 a3 a4 a5 a6 a7 a8 a9 Y Nn) (fl dl h0 hi low kb : List Bool) (x : Nat -> List Bool)
    (e0 : x (R + 0) = fl) (e1 : x (R + 1) = dl) (e2 : x (R + 2) = h0) (e3 : x (R + 3) = hi) (e4 : x (R + 4) = low)
    (e5 : x (R + 5) = kb) (hz : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> x (R + k) = []) :
    Exists fun N => Exists fun y => N <= cost1s fl dl h0 hi low kb /\
      IRuns xs q N o x (bsel (skP1 fl dl h0 hi low kb) Y Nn) y /\
      forall i, (i < R + 6 \/ R + 14 <= i) -> y i = x i := by
  have ow : forall k i, (i < R + 6 \/ R + 14 <= i) -> Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> Nat.beq i (R + k) = false :=
    fun k i h a b => owz R i k a b h
  obtain ⟨N1, y1, b1, R1, f12, u1, k1⟩ := cp_run xs q o (R + 0) (R + 12) (R + 6) a1 he.c1
    (nR R 0 6 rfl) (nR' R 12 6 rfl) (nR R 0 12 rfl) (nR' R 12 0 rfl) (nR' R 6 0 rfl) fl x e0 (hz 12 rfl rfl) (hz 6 rfl rfl)
  have F1 : forall i, (i < R + 6 \/ R + 14 <= i) -> y1 i = x i := fun i hi => k1 i (ow 12 i hi rfl rfl) (ow 6 i hi rfl rfl)
  have T1 : 1 + 1 <= 1 + ((7 * dl.length + 2) + ((7 * dl.length + 2) + ((7 * h0.length + 2) +
      ((7 * hi.length + 2) + ((2 * h0.length + 3) + ((7 * low.length + 2) + ((7 * kb.length + 2) + (2 * low.length + 4)))))))) :=
    Nat.add_le_add_left (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 2 = true))
      (Nat.le_trans (Nat.le_add_left 2 _) (Nat.le_add_right _ _))) 1
  cases fl with
  | nil =>
    have s := irun1_pop_nil xs q a1 (R + 12) Nn Y a2 he.p1 y1 f12
    exact ⟨N1 + 1, y1, Nat.add_le_add b1 (Nat.le_trans (Nat.le_add_right 1 1) T1), iruns_seq xs q _ _ _ _ _ _ _ _ R1 s, F1⟩
  | cons f rf =>
    have s := irun1_pop_cons xs q a1 (R + 12) Nn Y a2 he.p1 y1 f rf f12
    have F2 : forall i, (i < R + 6 \/ R + 14 <= i) -> upd y1 (R + 12) rf i = x i := fun i hi => by
      rw [upd_other y1 (R + 12) i rf (ow 12 i hi rfl rfl)]; exact F1 i hi
    cases f with
    | false =>
      exact ⟨N1 + 1, _, Nat.add_le_add b1 (Nat.le_trans (Nat.le_add_right 1 1) T1), iruns_seq xs q _ _ _ _ _ _ _ _ R1 s, F2⟩
    | true =>
      have z2 : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> Nat.beq (R + k) (R + 12) = false ->
          upd y1 (R + 12) rf (R + k) = [] := fun k a b c => by
        rw [upd_other y1 (R + 12) (R + k) rf c]
        cases Nat.lt_or_ge k 6 with
        | inl hl => exact absurd (Nat.le_of_ble_eq_true a) (Nat.not_le_of_gt hl)
        | inr _ =>
          cases hk6 : Nat.beq (R + k) (R + 6) with
          | true => rw [Found.Pnp1279.eq_of_beq _ _ hk6]; exact u1
          | false => rw [k1 _ c hk6]; exact hz k a b
      have v1 : upd y1 (R + 12) rf (R + 1) = dl := by rw [F2 _ (Or.inl (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) R))]; exact e1
      have v6 : upd y1 (R + 12) rf (R + 6) = [] := by rw [upd_other y1 (R + 12) (R + 6) rf (nR R 6 12 rfl)]; exact u1
      obtain ⟨N3, y3, b3, R3, f7, u3, k3⟩ := cp_run xs q a2 (R + 1) (R + 7) (R + 6) a3 he.c2
        (nR R 1 6 rfl) (nR' R 7 6 rfl) (nR R 1 7 rfl) (nR' R 7 1 rfl) (nR' R 6 1 rfl) dl _ v1 (z2 7 rfl rfl (nR R 7 12 rfl)) v6
      have v1' : y3 (R + 1) = dl := by rw [k3 _ (nR R 1 7 rfl) (nR R 1 6 rfl)]; exact v1
      have v13 : y3 (R + 13) = [] := by rw [k3 _ (nR' R 13 7 rfl) (nR' R 13 6 rfl)]; exact z2 13 rfl rfl (nR' R 13 12 rfl)
      obtain ⟨N4, y4, b4, R4, f13, u4, k4⟩ := cp_run xs q a3 (R + 1) (R + 13) (R + 6) a4 he.c3
        (nR R 1 6 rfl) (nR' R 13 6 rfl) (nR R 1 13 rfl) (nR' R 13 1 rfl) (nR' R 6 1 rfl) dl y3 v1' v13 u3
      have v2 : y4 (R + 2) = h0 := by
        rw [k4 _ (nR R 2 13 rfl) (nR R 2 6 rfl), k3 _ (nR R 2 7 rfl) (nR R 2 6 rfl),
          F2 _ (Or.inl (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) R))]; exact e2
      have v8 : y4 (R + 8) = [] := by
        rw [k4 _ (nR R 8 13 rfl) (nR' R 8 6 rfl), k3 _ (nR' R 8 7 rfl) (nR' R 8 6 rfl)]; exact z2 8 rfl rfl (nR R 8 12 rfl)
      obtain ⟨N5, y5, b5, R5, f8, u5, k5⟩ := cp_run xs q a4 (R + 2) (R + 8) (R + 6) a5 he.c4
        (nR R 2 6 rfl) (nR' R 8 6 rfl) (nR R 2 8 rfl) (nR' R 8 2 rfl) (nR' R 6 2 rfl) h0 y4 v2 v8 u4
      have v3 : y5 (R + 3) = hi := by
        rw [k5 _ (nR R 3 8 rfl) (nR R 3 6 rfl), k4 _ (nR R 3 13 rfl) (nR R 3 6 rfl), k3 _ (nR R 3 7 rfl) (nR R 3 6 rfl),
          F2 _ (Or.inl (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) R))]; exact e3
      have v9 : y5 (R + 9) = [] := by
        rw [k5 _ (nR' R 9 8 rfl) (nR' R 9 6 rfl), k4 _ (nR R 9 13 rfl) (nR' R 9 6 rfl), k3 _ (nR' R 9 7 rfl) (nR' R 9 6 rfl)]
        exact z2 9 rfl rfl (nR R 9 12 rfl)
      obtain ⟨N6, y6, b6, R6, f9, u6, k6⟩ := cp_run xs q a5 (R + 3) (R + 9) (R + 6) a6 he.c5
        (nR R 3 6 rfl) (nR' R 9 6 rfl) (nR R 3 9 rfl) (nR' R 9 3 rfl) (nR' R 6 3 rfl) hi y5 v3 v9 u5
      have F6 : forall i, (i < R + 6 \/ R + 14 <= i) -> y6 i = x i := fun i hi' => by
        rw [k6 i (ow 9 i hi' rfl rfl) (ow 6 i hi' rfl rfl), k5 i (ow 8 i hi' rfl rfl) (ow 6 i hi' rfl rfl),
          k4 i (ow 13 i hi' rfl rfl) (ow 6 i hi' rfl rfl), k3 i (ow 7 i hi' rfl rfl) (ow 6 i hi' rfl rfl)]; exact F2 i hi'
      have w13 : y6 (R + 13) = dl := by rw [k6 _ (nR' R 13 9 rfl) (nR' R 13 6 rfl), k5 _ (nR' R 13 8 rfl) (nR' R 13 6 rfl)]; exact f13
      have w8 : y6 (R + 8) = h0 := by rw [k6 _ (nR R 8 9 rfl) (nR' R 8 6 rfl)]; exact f8
      cases dl with
      | nil =>
        rw [show skP1 (true :: rf) [] h0 hi low kb = false from rfl]
        have s7 := irun1_pop_nil xs q a6 (R + 13) Nn (a6 + 5) (a6 + 1) he.se.i0 y6 w13
        refine ⟨N1 + (1 + (N3 + (N4 + (N5 + (N6 + 1))))), y6, ?_,
          iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ s (iruns_seq xs q _ _ _ _ _ _ _ _ R3
            (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6 s7))))), F6⟩
        exact Nat.add_le_add b1 (Nat.add_le_add_left (Nat.add_le_add b3 (Nat.add_le_add b4 (Nat.add_le_add b5
          (Nat.add_le_add b6 (Nat.le_trans (Nat.le_of_ble_eq_true (rfl : Nat.ble 1 3 = true))
            (Nat.le_trans (Nat.le_add_left 3 _) (Nat.le_add_right _ _))))))) 1)
      | cons d rd =>
        obtain ⟨N7, y7, b7, R7, _, _, k7⟩ := seln_run xs q a6 (R + 13) (R + 8) (R + 9) a7 Nn he.se
          (nR R 8 9 rfl) (nR' R 13 8 rfl) (nR' R 13 9 rfl) d rd h0 hi y6 w13 w8 f9
        have F7 : forall i, (i < R + 6 \/ R + 14 <= i) -> y7 i = x i := fun i hi' => by
          rw [k7 i (ow 8 i hi' rfl rfl) (ow 9 i hi' rfl rfl) (ow 13 i hi' rfl rfl)]; exact F6 i hi'
        cases hs : selB (!d) h0 hi with
        | false =>
          rw [hs] at R7
          rw [show skP1 (true :: rf) (d :: rd) h0 hi low kb = false by show (selB (!d) h0 hi && _) = false; rw [hs]; rfl]
          refine ⟨N1 + (1 + (N3 + (N4 + (N5 + (N6 + N7))))), y7, ?_,
            iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ s (iruns_seq xs q _ _ _ _ _ _ _ _ R3
              (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6 R7))))), F7⟩
          exact Nat.add_le_add b1 (Nat.add_le_add_left (Nat.add_le_add b3 (Nat.add_le_add b4 (Nat.add_le_add b5
            (Nat.add_le_add b6 (Nat.le_trans b7 (Nat.le_add_right _ _)))))) 1)
        | true =>
          rw [hs] at R7
          rw [show skP1 (true :: rf) (d :: rd) h0 hi low kb = zsB low kb (d :: rd) by show (selB (!d) h0 hi && _) = _; rw [hs]; rfl]
          have v4 : y7 (R + 4) = low := by
            rw [k7 _ (nR R 4 8 rfl) (nR R 4 9 rfl) (nR R 4 13 rfl), F6 _ (Or.inl (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) R))]
            exact e4
          have v10 : y7 (R + 10) = [] := by
            rw [k7 _ (nR' R 10 8 rfl) (nR' R 10 9 rfl) (nR R 10 13 rfl), k6 _ (nR' R 10 9 rfl) (nR' R 10 6 rfl),
              k5 _ (nR' R 10 8 rfl) (nR' R 10 6 rfl), k4 _ (nR R 10 13 rfl) (nR' R 10 6 rfl), k3 _ (nR' R 10 7 rfl) (nR' R 10 6 rfl)]
            exact z2 10 rfl rfl (nR R 10 12 rfl)
          have v6' : y7 (R + 6) = [] := by rw [k7 _ (nR R 6 8 rfl) (nR R 6 9 rfl) (nR R 6 13 rfl)]; exact u6
          obtain ⟨N8, y8, b8, R8, f10, u8, k8⟩ := cp_run xs q a7 (R + 4) (R + 10) (R + 6) a8 he.c6
            (nR R 4 6 rfl) (nR' R 10 6 rfl) (nR R 4 10 rfl) (nR' R 10 4 rfl) (nR' R 6 4 rfl) low y7 v4 v10 v6'
          have v5 : y8 (R + 5) = kb := by
            rw [k8 _ (nR R 5 10 rfl) (nR R 5 6 rfl), k7 _ (nR R 5 8 rfl) (nR R 5 9 rfl) (nR R 5 13 rfl),
              F6 _ (Or.inl (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) R))]
            exact e5
          have v11 : y8 (R + 11) = [] := by
            rw [k8 _ (nR' R 11 10 rfl) (nR' R 11 6 rfl), k7 _ (nR' R 11 8 rfl) (nR' R 11 9 rfl) (nR R 11 13 rfl),
              k6 _ (nR' R 11 9 rfl) (nR' R 11 6 rfl), k5 _ (nR' R 11 8 rfl) (nR' R 11 6 rfl), k4 _ (nR R 11 13 rfl) (nR' R 11 6 rfl),
              k3 _ (nR' R 11 7 rfl) (nR' R 11 6 rfl)]
            exact z2 11 rfl rfl (nR R 11 12 rfl)
          obtain ⟨N9, y9, b9, R9, f11, _, k9⟩ := cp_run xs q a8 (R + 5) (R + 11) (R + 6) a9 he.c7
            (nR R 5 6 rfl) (nR' R 11 6 rfl) (nR R 5 11 rfl) (nR' R 11 5 rfl) (nR' R 6 5 rfl) kb y8 v5 v11 u8
          have w10 : y9 (R + 10) = low := by rw [k9 _ (nR R 10 11 rfl) (nR' R 10 6 rfl)]; exact f10
          have w7 : y9 (R + 7) = d :: rd := by
            rw [k9 _ (nR R 7 11 rfl) (nR' R 7 6 rfl), k8 _ (nR R 7 10 rfl) (nR' R 7 6 rfl),
              k7 _ (nR R 7 8 rfl) (nR R 7 9 rfl) (nR R 7 13 rfl), k6 _ (nR R 7 9 rfl) (nR' R 7 6 rfl),
              k5 _ (nR R 7 8 rfl) (nR' R 7 6 rfl), k4 _ (nR R 7 13 rfl) (nR' R 7 6 rfl)]
            exact f7
          obtain ⟨N10, y10, b10, R10, k10⟩ := zs_run xs q a9 (R + 10) (R + 11) (R + 7) Y Nn he.su
            (nR' R 11 10 rfl) (nR R 7 10 rfl) (nR R 7 11 rfl) (d :: rd) low kb y9 w10 f11 w7
          refine ⟨N1 + (1 + (N3 + (N4 + (N5 + (N6 + (N7 + (N8 + (N9 + N10)))))))), y10, ?_,
            iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ s (iruns_seq xs q _ _ _ _ _ _ _ _ R3
              (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6
                (iruns_seq xs q _ _ _ _ _ _ _ _ R7 (iruns_seq xs q _ _ _ _ _ _ _ _ R8 (iruns_seq xs q _ _ _ _ _ _ _ _ R9 R10)))))))),
            fun i hi' => by
              rw [k10 i (ow 10 i hi' rfl rfl) (ow 11 i hi' rfl rfl) (ow 7 i hi' rfl rfl),
                k9 i (ow 11 i hi' rfl rfl) (ow 6 i hi' rfl rfl), k8 i (ow 10 i hi' rfl rfl) (ow 6 i hi' rfl rfl)]
              exact F7 i hi'⟩
          exact Nat.add_le_add b1 (Nat.add_le_add_left (Nat.add_le_add b3 (Nat.add_le_add b4 (Nat.add_le_add b5
            (Nat.add_le_add b6 (Nat.add_le_add b7 (Nat.add_le_add b8 (Nat.add_le_add b9 b10))))))) 1)

end Found.Pnp1399

#print axioms Found.Pnp1399.seln_run
#print axioms Found.Pnp1399.skP1_ok
#print axioms Found.Pnp1399.sk1_run
