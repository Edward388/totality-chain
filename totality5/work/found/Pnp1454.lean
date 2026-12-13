/-
  T330 piece 1454. found/Pnp1454 -- the membership scan (route (a)-2, PNP_MAP note 91 progress 98,
  (C1)): a list of n entries of width W with stride W + rest at position P; the scan state lives in an
  area from R4 (field group R4 + 13 .. R4 + 17 with position R4 + 16, entry R4 + 23, compare copies
  R4 + 19, R4 + 20 with scratch R4 + 21, the advance registers R4 + 24 .. R4 + 27 of AdvAt (Pnp1290)
  with the rest in unary in R4 + 25, the count in unary in R4 + 28). MemAt: pop the count (empty:
  Nn), empty the entry register, read the next field onto it, copy it and the value register V,
  compare (CmpGAt of Pnp1442): equal: Y; otherwise move the position by rest and go round.
  mem_run: from the state MSt at P with n entries the run reaches Y and then some entry has the value
  of V, or Nn and then no entry has it (and the count is empty); at both exits the area registers other
  than the position, the entry and the count are as before (ASt); registers outside R4 .. R4 + 91 are kept.

  ent, MSt, ASt, ast_of, MemAt, e_ent, mem_run.
    * ent, MSt, ASt, MemAt; mem_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1290
import found.Pnp1453
import found.Pnp1449

namespace Found.Pnp1454

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_jmp irun1_push)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1290 (AdvAt adv_run)
open Found.Pnp1294 (CopyAt)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1314 (tgt)
open Found.Pnp1315 (cmpN_lt cmpN_gt cmpN_eq cmpL_val tri)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1440 (cp1)
open Found.Pnp1442 (CmpGAt cmp_runG)

/-- Entry i of the list at P with stride W + rest. -/
def ent (xs : List (List Bool)) (k P W rest i : Nat) : List Bool := rdL xs k (P + i * (W + rest)) W []

structure MSt (R4 W rest : Nat) (x : Nat -> List Bool) (P n : Nat) : Prop where
  g0 : x (R4 + 13) = onesL W
  g1 : x (R4 + 14) = []
  g2 : x (R4 + 15) = []
  g3 : binV (x (R4 + 16)) = P
  g4 : x (R4 + 17) = []
  z19 : x (R4 + 19) = []
  z20 : x (R4 + 20) = []
  z21 : x (R4 + 21) = []
  z24 : x (R4 + 24) = []
  w25 : x (R4 + 25) = onesL rest
  z26 : x (R4 + 26) = []
  z27 : x (R4 + 27) = []
  cnt : x (R4 + 28) = onesL n

/-- The registers of the area other than the position, the entry and the count. -/
structure ASt (R4 W rest : Nat) (x : Nat -> List Bool) : Prop where
  g0 : x (R4 + 13) = onesL W
  g1 : x (R4 + 14) = []
  g2 : x (R4 + 15) = []
  g4 : x (R4 + 17) = []
  z19 : x (R4 + 19) = []
  z20 : x (R4 + 20) = []
  z21 : x (R4 + 21) = []
  z24 : x (R4 + 24) = []
  w25 : x (R4 + 25) = onesL rest
  z26 : x (R4 + 26) = []
  z27 : x (R4 + 27) = []

theorem ast_of (R4 W rest : Nat) (x : Nat -> List Bool) (P n : Nat) (st : MSt R4 W rest x P n) : ASt R4 W rest x :=
  ⟨st.g0, st.g1, st.g2, st.g4, st.z19, st.z20, st.z21, st.z24, st.w25, st.z26, st.z27⟩

structure MemAt (q : List IIns) (o k R4 V Y Nn a1 a2 a3 oc nx : Nat) : Prop where
  hd : inthI q o = some (.base (.pop (R4 + 28) Nn a1 a1))
  cl : ClrAt q a1 (R4 + 23) a2
  fl : FldsAt q a2 k (R4 + 13) (fun _ => R4 + 23) 1
  c0 : CopyAt q (a2 + 25 * 1) (R4 + 23) (R4 + 19) (R4 + 21) a3
  c1 : CopyAt q a3 V (R4 + 20) (R4 + 21) (oc + 4)
  cm : CmpGAt q oc (R4 + 19) (R4 + 20) nx Y nx
  pj : inthI q nx = some (.base (.push (R4 + 24) true))
  ad : AdvAt q (nx + 1) (R4 + 24) (R4 + 25) (R4 + 26) (R4 + 16) (R4 + 27)
  bk : inthI q (nx + 1 + 15) = some (.base (.jmp o))

theorem e_ent (P W rest i : Nat) : P + 1 * W + 1 * rest + i * (W + rest) = P + (i + 1) * (W + rest) := by lib_nat

theorem e_ent0 (P W rest : Nat) : P + 0 * (W + rest) = P := by rw [Nat.zero_mul, Nat.add_zero]

theorem mem_run (xs : List (List Bool)) (q : List IIns) (o k R4 V Y Nn a1 a2 a3 oc nx : Nat)
    (he : MemAt q o k R4 V Y Nn a1 a2 a3 oc nx) (hV : V < R4 \/ R4 + 92 <= V) (W rest : Nat) (v : List Bool) :
    forall (n P : Nat) (x : Nat -> List Bool), MSt R4 W rest x P n -> x V = v ->
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Y y /\ (Exists fun i => i < n /\ binV (ent xs k P W rest i) = binV v) /\ ASt R4 W rest y /\
        forall i, (i < R4 \/ R4 + 92 <= i) -> y i = x i) \/
      (IRuns xs q N o x Nn y /\ (forall i, i < n -> binV (ent xs k P W rest i) ≠ binV v) /\ ASt R4 W rest y /\
        y (R4 + 28) = [] /\ forall i, (i < R4 \/ R4 + 92 <= i) -> y i = x i)
  | 0, P, x, st, _ =>
    ⟨1, x, Or.inr ⟨irun1_pop_nil xs q o (R4 + 28) Nn a1 a1 he.hd x st.cnt, fun i hi => absurd hi (Nat.not_lt_zero i),
      ast_of R4 W rest x P 0 st, st.cnt, fun _ _ => rfl⟩⟩
  | m + 1, P, x, st, xV => by
    have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
    have oR : forall z, (z < R4 \/ R4 + 92 <= z) -> forall c, c < 92 -> Nat.beq (R4 + c) z = false := fun z hz c hc => by
      cases hz with
      | inl v => exact nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R4 c))
      | inr v => exact nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R4) v)
    have oR2 : forall z, (z < R4 \/ R4 + 92 <= z) -> forall c, c < 92 -> Nat.beq z (R4 + c) = false := fun z hz c hc =>
      hcd' _ _ (oR z hz c hc)
    -- pop the count
    have R0 := irun1_pop_cons xs q o (R4 + 28) Nn a1 a1 he.hd x true (onesL m) st.cnt
    let x0 := upd x (R4 + 28) (onesL m)
    have k0 : forall i, Nat.beq i (R4 + 28) = false -> x0 i = x i := fun i hi => upd_other x _ i _ hi
    -- empty the entry register
    obtain ⟨y1, R1, c23, k1⟩ := clr_run xs q a1 (R4 + 23) a2 he.cl (x0 (R4 + 23)) x0 rfl
    have K1 : forall c, Nat.beq c 23 = false -> Nat.beq c 28 = false -> y1 (R4 + c) = x (R4 + c) := fun c a b =>
      (k1 _ (nb R4 c 23 a)).trans (k0 _ (nb R4 c 28 b))
    have p1 : binV (y1 (R4 + 13 + 3)) = P := by show binV (y1 (R4 + 16)) = P; rw [K1 16 rfl rfl]; exact st.g3
    -- read the entry
    obtain ⟨N2, y2, _, R2, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q a2 k (R4 + 13) (fun _ => R4 + 23) W 1 he.fl
      (fun i j _ hj => by
        show Nat.beq (R4 + 23) (R4 + 13 + j) = false
        rw [Nat.add_assoc]
        exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 23)) R4))
      (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
      (y1 (R4 + 13 + 3)) y1 ((K1 13 rfl rfl).trans st.g0) ((K1 14 rfl rfl).trans st.g1) ((K1 15 rfl rfl).trans st.g2) rfl
      ((K1 17 rfl rfl).trans st.g4)
    have gR : forall c, (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R4 + c) (R4 + 13 + j) = false := fun c hc j hj => by
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) hc.1) R4)
    have l1 : forall c, Nat.ble 18 c = true -> Nat.ble (c + 1) 92 = true -> 17 < c /\ c < 92 := fun c a b =>
      ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b⟩
    have K2 : forall c, (17 < c /\ c < 92) -> Nat.beq c 23 = false -> Nat.beq c 28 = false -> y2 (R4 + c) = x (R4 + c) :=
      fun c hc a b => (fk _ (gR c hc) (fun _ _ => nb R4 c 23 a)).trans (K1 c a b)
    have K2o : forall i, (i < R4 \/ R4 + 92 <= i) -> y2 i = x i := fun i hi => by
      rw [fk i (fun j hj => by rw [Nat.add_assoc]; exact oR2 i hi (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl)))
        (fun _ _ => oR2 i hi 23 (L 23 rfl)), k1 i (oR2 i hi 23 (L 23 rfl))]
      exact k0 i (oR2 i hi 28 (L 28 rfl))
    have e23 : y2 (R4 + 23) = ent xs k P W rest 0 := by
      have t := fd 0 (Nat.le_refl 1)
      rw [p1, c23] at t
      rw [t]; show rdL xs k (P + 0 * W) W [] = rdL xs k (P + 0 * (W + rest)) W []
      rw [Nat.zero_mul, Nat.zero_mul]
    -- the two copies and the comparison
    obtain ⟨N3, y3, R3, b3, k3⟩ := cp1 xs q (a2 + 25 * 1) (R4 + 23) (R4 + 19) (R4 + 21) a3 he.c0 (nb R4 23 21 rfl)
      (nb R4 19 21 rfl) (nb R4 23 19 rfl) (ent xs k P W rest 0) y2 e23 ((K2 19 (l1 19 rfl rfl) rfl rfl).trans st.z19)
      ((K2 21 (l1 21 rfl rfl) rfl rfl).trans st.z21)
    obtain ⟨N4, y4, R4r, b4, k4⟩ := cp1 xs q a3 V (R4 + 20) (R4 + 21) (oc + 4) he.c1 (oR2 V hV 21 (L 21 rfl))
      (nb R4 20 21 rfl) (oR2 V hV 20 (L 20 rfl)) v y3 ((k3 V (oR2 V hV 19 (L 19 rfl))).trans ((K2o V hV).trans xV))
      ((k3 _ (nb R4 20 19 rfl)).trans ((K2 20 (l1 20 rfl rfl) rfl rfl).trans st.z20))
      ((k3 _ (nb R4 21 19 rfl)).trans ((K2 21 (l1 21 rfl rfl) rfl rfl).trans st.z21))
    obtain ⟨N5, y5, _, R5, z19, z20, k5⟩ := cmp_runG xs q oc nx Y nx (R4 + 19) (R4 + 20) (nb R4 19 20 rfl) (nb R4 20 19 rfl)
      he.cm (ent xs k P W rest 0) v y4 ((k4 _ (nb R4 19 20 rfl)).trans b3) b4
    rw [cmpL_val] at R5
    have K5o : forall i, (i < R4 \/ R4 + 92 <= i) -> y5 i = x i := fun i hi => by
      rw [k5 i (oR2 i hi 19 (L 19 rfl)) (oR2 i hi 20 (L 20 rfl)), k4 i (oR2 i hi 20 (L 20 rfl)),
        k3 i (oR2 i hi 19 (L 19 rfl))]
      exact K2o i hi
    have R05 := iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _
      (iruns_seq xs q _ N2 _ _ _ _ _ _ (iruns_seq xs q 1 _ _ _ _ _ _ _ R0 R1) R2) R3) R4r) R5
    have K5 : forall c, c < 92 -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
        y5 (R4 + c) = y2 (R4 + c) := fun c _ a b d => by
      rw [k5 _ (nb R4 c 19 a) (nb R4 c 20 b), k4 _ (nb R4 c 20 b), k3 _ (nb R4 c 19 a)]
    have go : forall N0, binV (ent xs k P W rest 0) ≠ binV v -> IRuns xs q N0 o x nx y5 ->
        Exists fun N => Exists fun y =>
          (IRuns xs q N o x Y y /\ (Exists fun i => i < m + 1 /\ binV (ent xs k P W rest i) = binV v) /\
            ASt R4 W rest y /\ forall i, (i < R4 \/ R4 + 92 <= i) -> y i = x i) \/
          (IRuns xs q N o x Nn y /\ (forall i, i < m + 1 -> binV (ent xs k P W rest i) ≠ binV v) /\
            ASt R4 W rest y /\ y (R4 + 28) = [] /\ forall i, (i < R4 \/ R4 + 92 <= i) -> y i = x i) := fun N0 hne Rn => by
      have R6 := irun1_push xs q nx (R4 + 24) true he.pj y5
      let y6 := upd y5 (R4 + 24) (true :: y5 (R4 + 24))
      have K6 : forall i, Nat.beq i (R4 + 24) = false -> y6 i = y5 i := fun i h => upd_other y5 _ i _ h
      have z24 : y5 (R4 + 24) = [] := by rw [K5 24 (L 24 rfl) rfl rfl rfl, K2 24 (l1 24 rfl rfl) rfl rfl]; exact st.z24
      have y24 : y6 (R4 + 24) = onesL 1 := by show upd y5 (R4 + 24) (true :: y5 (R4 + 24)) (R4 + 24) = true :: []; rw [upd_same, z24]
      have Y6 : forall c, c < 92 -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
          Nat.beq c 24 = false -> y6 (R4 + c) = y2 (R4 + c) := fun c hc a b d f =>
        (K6 _ (nb R4 c 24 f)).trans (K5 c hc a b d)
      obtain ⟨N7, y7, _, R7, yj, yW, yW2, yp, _, yt, kp⟩ := adv_run xs q (nx + 1) (R4 + 24) (R4 + 25) (R4 + 26) (R4 + 16) (R4 + 27)
        he.ad (nb R4 16 27 rfl) (nb R4 26 25 rfl) (nb R4 16 25 rfl) (nb R4 27 25 rfl) (nb R4 24 25 rfl) (nb R4 16 26 rfl)
        (nb R4 27 26 rfl) (nb R4 24 26 rfl) (nb R4 25 16 rfl) (nb R4 25 27 rfl) (nb R4 26 16 rfl) (nb R4 26 27 rfl)
        (nb R4 25 26 rfl) (nb R4 24 16 rfl) (nb R4 24 27 rfl) (nb R4 25 24 rfl) (nb R4 26 24 rfl) (nb R4 16 24 rfl)
        (nb R4 27 24 rfl) rest ((y6 (R4 + 16)).length + 1 * rest) 1 y6 (y6 (R4 + 16)) y24
        ((Y6 25 (L 25 rfl) rfl rfl rfl rfl).trans ((K2 25 (l1 25 rfl rfl) rfl rfl).trans st.w25))
        ((Y6 26 (L 26 rfl) rfl rfl rfl rfl).trans ((K2 26 (l1 26 rfl rfl) rfl rfl).trans st.z26)) rfl
        ((Y6 27 (L 27 rfl) rfl rfl rfl rfl).trans ((K2 27 (l1 27 rfl rfl) rfl rfl).trans st.z27)) (Nat.le_refl _)
      have K7 : forall c, Nat.beq c 24 = false -> Nat.beq c 25 = false -> Nat.beq c 26 = false -> Nat.beq c 16 = false ->
          Nat.beq c 27 = false -> y7 (R4 + c) = y6 (R4 + c) := fun c a b d f g =>
        kp _ (nb R4 c 24 a) (nb R4 c 25 b) (nb R4 c 26 d) (nb R4 c 16 f) (nb R4 c 27 g)
      have K7o : forall i, (i < R4 \/ R4 + 92 <= i) -> y7 i = x i := fun i hi => by
        rw [kp i (oR2 i hi 24 (L 24 rfl)) (oR2 i hi 25 (L 25 rfl)) (oR2 i hi 26 (L 26 rfl)) (oR2 i hi 16 (L 16 rfl))
          (oR2 i hi 27 (L 27 rfl)), K6 i (oR2 i hi 24 (L 24 rfl))]
        exact K5o i hi
      have R8 := irun1_jmp xs q (nx + 1 + 15) o he.bk y7
      have Y72 : forall c, c < 92 -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
          Nat.beq c 24 = false -> Nat.beq c 25 = false -> Nat.beq c 26 = false -> Nat.beq c 16 = false ->
          Nat.beq c 27 = false -> y7 (R4 + c) = y2 (R4 + c) := fun c hc a b d f g h1 h2 h3 =>
        (K7 c f g h1 h2 h3).trans (Y6 c hc a b d f)
      have p7 : binV (y7 (R4 + 16)) = P + 1 * W + 1 * rest := by
        rw [yp, Y6 16 (L 16 rfl) rfl rfl rfl rfl]
        show binV (y2 (R4 + 13 + 3)) + 1 * rest = _
        rw [f3, p1]
      have z21' : y7 (R4 + 21) = [] := by
        rw [K7 21 rfl rfl rfl rfl rfl, K6 _ (nb R4 21 24 rfl), k5 _ (nb R4 21 19 rfl) (nb R4 21 20 rfl), k4 _ (nb R4 21 20 rfl),
          k3 _ (nb R4 21 19 rfl), K2 21 (l1 21 rfl rfl) rfl rfl]
        exact st.z21
      have c28 : y7 (R4 + 28) = onesL m := by
        rw [Y72 28 (L 28 rfl) rfl rfl rfl rfl rfl rfl rfl rfl, fk _ (gR 28 (l1 28 rfl rfl)) (fun _ _ => nb R4 28 23 rfl),
          k1 _ (nb R4 28 23 rfl)]
        exact upd_same x _ _
      have st7 : MSt R4 W rest y7 (P + 1 * W + 1 * rest) m :=
        ⟨(Y72 13 (L 13 rfl) rfl rfl rfl rfl rfl rfl rfl rfl).trans f0, (Y72 14 (L 14 rfl) rfl rfl rfl rfl rfl rfl rfl rfl).trans f1,
          (Y72 15 (L 15 rfl) rfl rfl rfl rfl rfl rfl rfl rfl).trans f2, p7,
          (Y72 17 (L 17 rfl) rfl rfl rfl rfl rfl rfl rfl rfl).trans f4,
          by rw [K7 19 rfl rfl rfl rfl rfl, K6 _ (nb R4 19 24 rfl)]; exact z19,
          by rw [K7 20 rfl rfl rfl rfl rfl, K6 _ (nb R4 20 24 rfl)]; exact z20, z21', yj, yW, yW2, yt, c28⟩
      obtain ⟨N9, y9, r9⟩ := mem_run xs q o k R4 V Y Nn a1 a2 a3 oc nx he hV W rest v m (P + 1 * W + 1 * rest) y7 st7
        ((K7o V hV).trans xV)
      have R08 := iruns_seq xs q _ 1 _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _ (iruns_seq xs q _ 1 _ _ _ _ _ _ Rn R6) R7) R8
      have sh : forall i, ent xs k (P + 1 * W + 1 * rest) W rest i = ent xs k P W rest (i + 1) := fun i => by
        show rdL xs k (P + 1 * W + 1 * rest + i * (W + rest)) W [] = rdL xs k (P + (i + 1) * (W + rest)) W []
        rw [e_ent]
      cases r9 with
      | inl A =>
        obtain ⟨R9, ⟨i, hi, eq⟩, as9, fr⟩ := A
        rw [sh] at eq
        exact ⟨_, y9, Or.inl ⟨iruns_seq xs q _ N9 _ _ _ _ _ _ R08 R9, ⟨i + 1, Nat.succ_lt_succ hi, eq⟩, as9,
          fun j hj => (fr j hj).trans (K7o j hj)⟩⟩
      | inr B =>
        obtain ⟨R9, ne, as9, c9, fr⟩ := B
        refine ⟨_, y9, Or.inr ⟨iruns_seq xs q _ N9 _ _ _ _ _ _ R08 R9, fun i hi => ?_, as9, c9,
          fun j hj => (fr j hj).trans (K7o j hj)⟩⟩
        cases i with
        | zero => exact hne
        | succ i =>
          have t := ne i (Nat.lt_of_succ_lt_succ hi)
          rw [sh] at t
          exact t
    cases tri (binV (ent xs k P W rest 0)) (binV v) with
    | inl lt =>
      rw [cmpN_lt _ _ _ lt] at R05
      exact go _ (Found.Pnp1449.ne_lt lt) R05
    | inr h =>
      cases h with
      | inl eq =>
        rw [eq, cmpN_eq] at R05
        have z24 : y5 (R4 + 24) = [] := by rw [K5 24 (L 24 rfl) rfl rfl rfl, K2 24 (l1 24 rfl rfl) rfl rfl]; exact st.z24
        have z21 : y5 (R4 + 21) = [] := by
          rw [k5 _ (nb R4 21 19 rfl) (nb R4 21 20 rfl), k4 _ (nb R4 21 20 rfl), k3 _ (nb R4 21 19 rfl), K2 21 (l1 21 rfl rfl) rfl rfl]
          exact st.z21
        have as5 : ASt R4 W rest y5 := ⟨(K5 13 (L 13 rfl) rfl rfl rfl).trans f0, (K5 14 (L 14 rfl) rfl rfl rfl).trans f1,
          (K5 15 (L 15 rfl) rfl rfl rfl).trans f2, (K5 17 (L 17 rfl) rfl rfl rfl).trans f4, z19, z20, z21, z24,
          (K5 25 (L 25 rfl) rfl rfl rfl).trans ((K2 25 (l1 25 rfl rfl) rfl rfl).trans st.w25),
          (K5 26 (L 26 rfl) rfl rfl rfl).trans ((K2 26 (l1 26 rfl rfl) rfl rfl).trans st.z26),
          (K5 27 (L 27 rfl) rfl rfl rfl).trans ((K2 27 (l1 27 rfl rfl) rfl rfl).trans st.z27)⟩
        exact ⟨_, y5, Or.inl ⟨R05, ⟨0, Nat.zero_lt_succ m, eq⟩, as5, K5o⟩⟩
      | inr gt =>
        rw [cmpN_gt _ _ _ gt] at R05
        exact go _ (Found.Pnp1449.ne_gt gt) R05

end Found.Pnp1454

#print axioms Found.Pnp1454.ast_of
#print axioms Found.Pnp1454.e_ent
#print axioms Found.Pnp1454.e_ent0
#print axioms Found.Pnp1454.mem_run
