/-
  T330 piece 1447. found/Pnp1447 -- one step of the J scan of an item (route (a)-2, PNP_MAP note 91
  progress 95, (J2)): the checker walks through the sorted J list alongside the increasing block
  numbers of the items, with a look-ahead entry in R2 + 23 (the area of Pnp1446), a valid flag Jv
  (one bit) and the count Jn of entries not yet read. JSt: the look-ahead is entry idx of the list at
  P, Jn holds rem, the field group stands after entry idx, the scratch registers are empty.
  JStepAt: pop Jv (empty: done); push it back; copy the look-ahead and the item's block number R + 23
  into R2 + 19, R2 + 20 and compare (CmpGAt of Pnp1442): look-ahead below: go on; equal: Nn; above:
  done. Going on: pop Jn (empty: drop the flag, done), else empty R2 + 23, read the next entry onto
  it, jump back. jstep: from JSt with idx, rem, one of four: the look-ahead is above the block number
  (done, nothing changed); it equals it (Nn); it is below and none is left (done, flag dropped); it
  is below and the state is JSt with idx + 1, rem - 1 at the head.

  JSt, JStepAt, jstep.
    * JSt, JStepAt; jstep.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1446

namespace Found.Pnp1447

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp irun1_push)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (CopyAt)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1314 (tgt)
open Found.Pnp1315 (cmpN_lt cmpN_gt cmpN_eq cmpL_val tri)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1440 (cp1)
open Found.Pnp1442 (CmpGAt cmp_runG)
open Found.Pnp1446 (jE)

structure JSt (xs : List (List Bool)) (k R2 W Jv Jn : Nat) (x : Nat -> List Bool) (P idx rem : Nat) : Prop where
  v : x Jv = true :: []
  c : x (R2 + 23) = jE xs k P W idx
  n : x Jn = onesL rem
  g0 : x (R2 + 13) = onesL W
  g1 : x (R2 + 14) = []
  g2 : x (R2 + 15) = []
  g3 : binV (x (R2 + 16)) = P + (idx + 1) * W
  g4 : x (R2 + 17) = []
  z19 : x (R2 + 19) = []
  z20 : x (R2 + 20) = []
  z21 : x (R2 + 21) = []

structure JStepAt (q : List IIns) (s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 : Nat) : Prop where
  p0 : inthI q s0 = some (.base (.pop Jv Le s1 s1))
  p1 : inthI q s1 = some (.base (.push Jv true))
  c0 : CopyAt q (s1 + 1) (R2 + 23) (R2 + 19) (R2 + 21) c1
  c1 : CopyAt q c1 (R + 23) (R2 + 20) (R2 + 21) (oc + 4)
  cm : CmpGAt q oc (R2 + 19) (R2 + 20) s3 Nn Le
  p3 : inthI q s3 = some (.base (.pop Jn s4 s5 s5))
  p4 : inthI q s4 = some (.base (.pop Jv Le Le Le))
  cl : ClrAt q s5 (R2 + 23) s6
  fl : FldsAt q s6 k (R2 + 13) (fun _ => R2 + 23) 1
  bk : inthI q (s6 + 25 * 1) = some (.base (.jmp s0))

theorem e_idx (P W idx : Nat) : P + (idx + 1) * W + 0 * W = P + (idx + 1) * W := by
  rw [Nat.zero_mul, Nat.add_zero]

theorem e_nx (P W idx : Nat) : P + (idx + 1) * W + 1 * W = P + (idx + 1 + 1) * W := by lib_nat

theorem jstep (xs : List (List Bool)) (q : List IIns) (s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6 : Nat)
    (he : JStepAt q s0 k R R2 Jv Jn Le Nn s1 c1 oc s3 s4 s5 s6)
    (hJv : Jv < R2 \/ R2 + 92 <= Jv) (hJn : Jn < R2 \/ R2 + 92 <= Jn) (hvn : Nat.beq Jv Jn = false)
    (hRR : forall c, c < 92 -> Nat.beq (R + 23) (R2 + c) = false)
    (hRn : Nat.beq (R + 23) Jn = false)
    (W P idx rem : Nat) (jv : List Bool) (x : Nat -> List Bool) (st : JSt xs k R2 W Jv Jn x P idx rem)
    (x23 : x (R + 23) = jv) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N s0 x Le y /\ binV jv < binV (jE xs k P W idx) /\ forall i, y i = x i) \/
      (IRuns xs q N s0 x Nn y /\ binV (jE xs k P W idx) = binV jv) \/
      (IRuns xs q N s0 x Le y /\ binV (jE xs k P W idx) < binV jv /\ rem = 0 /\ y Jv = [] /\
        forall i, Nat.beq i Jv = false -> y i = x i) \/
      (Exists fun r => rem = r + 1 /\ IRuns xs q N s0 x s0 y /\ binV (jE xs k P W idx) < binV jv /\
        JSt xs k R2 W Jv Jn y P (idx + 1) r /\ y (R + 23) = jv /\
        forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> y i = x i) := by
  have oR : forall z, (z < R2 \/ R2 + 92 <= z) -> forall c, c < 92 -> Nat.beq (R2 + c) z = false := fun z hz c hc => by
    cases hz with
    | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R2 c))
    | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R2) v)
  have oR2 : forall z, (z < R2 \/ R2 + 92 <= z) -> forall c, c < 92 -> Nat.beq z (R2 + c) = false := fun z hz c hc =>
    hcd' _ _ (oR z hz c hc)
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  -- pop and push the flag back
  have R0 := irun1_pop_cons xs q s0 Jv Le s1 s1 he.p0 x true [] st.v
  have R1 := irun1_push xs q s1 Jv true he.p1 (upd x Jv [])
  let x1 := upd (upd x Jv []) Jv (true :: upd x Jv [] Jv)
  have X1 : forall i, x1 i = x i := fun i => by
    cases h : Nat.beq i Jv with
    | true =>
      rw [Found.Pnp115.beq_eq i Jv h]
      show upd (upd x Jv []) Jv (true :: upd x Jv [] Jv) Jv = x Jv
      rw [upd_same, upd_same, st.v]
    | false =>
      show upd (upd x Jv []) Jv (true :: upd x Jv [] Jv) i = x i
      rw [upd_other _ _ _ _ h, upd_other _ _ _ _ h]
  -- copies and comparison
  obtain ⟨N2, y2, R2a, b2, k2⟩ := cp1 xs q (s1 + 1) (R2 + 23) (R2 + 19) (R2 + 21) c1 he.c0 (nb R2 23 21 rfl) (nb R2 19 21 rfl)
    (nb R2 23 19 rfl) (jE xs k P W idx) x1 ((X1 _).trans st.c) ((X1 _).trans st.z19) ((X1 _).trans st.z21)
  obtain ⟨N3, y3, R3, b3, k3⟩ := cp1 xs q c1 (R + 23) (R2 + 20) (R2 + 21) (oc + 4) he.c1 (hRR 21 (L 21 rfl)) (nb R2 20 21 rfl)
    (hRR 20 (L 20 rfl)) jv y2 ((k2 _ (hRR 19 (L 19 rfl))).trans ((X1 _).trans x23))
    ((k2 _ (nb R2 20 19 rfl)).trans ((X1 _).trans st.z20)) ((k2 _ (nb R2 21 19 rfl)).trans ((X1 _).trans st.z21))
  obtain ⟨N4, y4, _, R4, z19, z20, k4⟩ := cmp_runG xs q oc s3 Nn Le (R2 + 19) (R2 + 20) (nb R2 19 20 rfl) (nb R2 20 19 rfl)
    he.cm (jE xs k P W idx) jv y3 ((k3 _ (nb R2 19 20 rfl)).trans b2) b3
  rw [cmpL_val] at R4
  have Y4 : forall i, y4 i = x i := fun i => by
    cases h19 : Nat.beq i (R2 + 19) with
    | true => rw [Found.Pnp115.beq_eq _ _ h19, z19]; exact st.z19.symm
    | false =>
      cases h20 : Nat.beq i (R2 + 20) with
      | true => rw [Found.Pnp115.beq_eq _ _ h20, z20]; exact st.z20.symm
      | false => rw [k4 i h19 h20, k3 i h20, k2 i h19]; exact X1 i
  have R04 := iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q _ N2 _ _ _ _ _ _
    (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R2a) R3) R4
  cases tri (binV (jE xs k P W idx)) (binV jv) with
  | inr h =>
    cases h with
    | inl eq =>
      rw [eq, cmpN_eq] at R04
      exact ⟨_, y4, Or.inr (Or.inl ⟨R04, eq⟩)⟩
    | inr gt =>
      rw [cmpN_gt _ _ _ gt] at R04
      exact ⟨_, y4, Or.inl ⟨R04, gt, Y4⟩⟩
  | inl lt =>
    rw [cmpN_lt _ _ _ lt] at R04
    cases rem with
    | zero =>
      have R5 := irun1_pop_nil xs q s3 Jn s4 s5 s5 he.p3 y4 ((Y4 Jn).trans st.n)
      have R6 := irun1_pop_cons xs q s4 Jv Le Le Le he.p4 y4 true [] ((Y4 Jv).trans st.v)
      refine ⟨_, upd y4 Jv [], Or.inr (Or.inr (Or.inl ⟨iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ 1 _ _ _ _ _ _ R04 R5) R6,
        lt, rfl, upd_same y4 Jv [], fun i hi => (upd_other y4 Jv i [] hi).trans (Y4 i)⟩))⟩
    | succ r =>
      have R5 := irun1_pop_cons xs q s3 Jn s4 s5 s5 he.p3 y4 true (onesL r) ((Y4 Jn).trans st.n)
      let y5 := upd y4 Jn (onesL r)
      have K5 : forall i, Nat.beq i Jn = false -> y5 i = x i := fun i hi => (upd_other y4 Jn i _ hi).trans (Y4 i)
      obtain ⟨y6, R6, c23, k6⟩ := clr_run xs q s5 (R2 + 23) s6 he.cl (y5 (R2 + 23)) y5 rfl
      have K6 : forall c, c < 92 -> Nat.beq c 23 = false -> y6 (R2 + c) = x (R2 + c) := fun c hc h =>
        (k6 _ (nb R2 c 23 h)).trans (K5 _ (oR Jn hJn c hc))
      have p0 : binV (y6 (R2 + 13 + 3)) = P + (idx + 1) * W := by
        show binV (y6 (R2 + 16)) = _
        rw [K6 16 (L 16 rfl) rfl]; exact st.g3
      obtain ⟨N7, y7, _, R7, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q s6 k (R2 + 13) (fun _ => R2 + 23) W 1 he.fl
        (fun i j _ hj => by
          show Nat.beq (R2 + 23) (R2 + 13 + j) = false
          rw [Nat.add_assoc]
          exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 23)) R2))
        (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
        (y6 (R2 + 13 + 3)) y6 ((K6 13 (L 13 rfl) rfl).trans st.g0) ((K6 14 (L 14 rfl) rfl).trans st.g1)
        ((K6 15 (L 15 rfl) rfl).trans st.g2) rfl ((K6 17 (L 17 rfl) rfl).trans st.g4)
      have R8 := irun1_jmp xs q (s6 + 25 * 1) s0 he.bk y7
      have gR : forall c, (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R2 + c) (R2 + 13 + j) = false := fun c hc j hj => by
        rw [Nat.add_assoc]
        exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) hc.1) R2)
      have K7 : forall c, (17 < c /\ c < 92) -> Nat.beq c 23 = false -> y7 (R2 + c) = x (R2 + c) := fun c hc h =>
        (fk _ (gR c hc) (fun _ _ => nb R2 c 23 h)).trans (K6 c hc.2 h)
      have K7o : forall i, (i < R2 \/ R2 + 92 <= i) -> Nat.beq i Jn = false -> y7 i = x i := fun i hi hn => by
        rw [fk i (fun j hj => by rw [Nat.add_assoc]; exact oR2 i hi (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
          (fun _ _ => oR2 i hi 23 (L 23 rfl)), k6 i (oR2 i hi 23 (L 23 rfl))]
        exact K5 i hn
      have l1 : forall c, Nat.ble 18 c = true -> Nat.ble (c + 1) 92 = true -> 17 < c /\ c < 92 := fun c a b =>
        ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
      have yJn : y7 Jn = onesL r := by
        rw [fk Jn (fun j hj => by rw [Nat.add_assoc]; exact oR2 Jn hJn (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
          (fun _ _ => oR2 Jn hJn 23 (L 23 rfl)), k6 Jn (oR2 Jn hJn 23 (L 23 rfl))]
        exact upd_same y4 Jn (onesL r)
      refine ⟨_, y7, Or.inr (Or.inr (Or.inr ⟨r, rfl, iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _
        (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ 1 _ _ _ _ _ _ R04 R5) R6) R7) R8, lt,
        ⟨(K7o Jv hJv (hcd' _ _ (hcd' _ _ hvn))).trans st.v, ?_, yJn, f0, f1, f2, ?_, f4,
          (K7 19 (l1 19 rfl rfl) rfl).trans st.z19, (K7 20 (l1 20 rfl rfl) rfl).trans st.z20,
          (K7 21 (l1 21 rfl rfl) rfl).trans st.z21⟩, ?_, K7o⟩))⟩
      · have t := fd 0 (Nat.le_refl 1)
        rw [p0, c23, e_idx] at t
        exact t
      · rw [f3, p0, e_nx]
      · rw [fk (R + 23) (fun j hj => by rw [Nat.add_assoc]; exact hRR (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
          (fun _ _ => hRR 23 (L 23 rfl)), k6 (R + 23) (hRR 23 (L 23 rfl)), K5 (R + 23) hRn]
        exact x23

end Found.Pnp1447

#print axioms Found.Pnp1447.e_idx
#print axioms Found.Pnp1447.e_nx
#print axioms Found.Pnp1447.jstep
