/-
  T330 piece 1459. found/Pnp1459 -- calling the successor scan (route (a)-2, PNP_MAP note 91
  progress 100, (C1)): MCallAt of Pnp1455 for the successor scan MemIAt of Pnp1458. micall_run: the
  run reaches Y and then the value of V is one more than some entry, or Nn and then the test failed
  for every entry; at both exits the area is back in its resting state CSt, and registers outside the
  area are kept.

  MICallAt, micall_run.
    * MICallAt; micall_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1455
import found.Pnp1458

namespace Found.Pnp1459

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1325 (nb)
open Found.Pnp1371 (incB)
open Found.Pnp1440 (cp1)
open Found.Pnp1454 (ent MSt ASt)
open Found.Pnp1455 (CSt ast_tr)
open Found.Pnp1458 (MemIAt memi_run)

structure MICallAt (q : List IIns) (o k R4 V SP SC Y Nn a1 m0 b1 b2 b3 oc nf nf2 nx f0 f1 f2 g0 g1 : Nat) : Prop where
  c0 : CopyAt q o SP (R4 + 16) (R4 + 21) a1
  c1 : CopyAt q a1 SC (R4 + 28) (R4 + 21) m0
  mm : MemIAt q m0 k R4 V f0 g0 b1 b2 b3 oc nf nf2 nx
  f0c : ClrAt q f0 (R4 + 16) f1
  f1c : ClrAt q f1 (R4 + 28) f2
  f2c : ClrAt q f2 (R4 + 23) Y
  g0c : ClrAt q g0 (R4 + 16) g1
  g1c : ClrAt q g1 (R4 + 23) Nn

theorem micall_run (xs : List (List Bool)) (q : List IIns) (o k R4 V SP SC Y Nn a1 m0 b1 b2 b3 oc nf nf2 nx f0 f1 f2 g0 g1 : Nat)
    (he : MICallAt q o k R4 V SP SC Y Nn a1 m0 b1 b2 b3 oc nf nf2 nx f0 f1 f2 g0 g1)
    (hV : V < R4 \/ R4 + 92 <= V) (hP : SP < R4 \/ R4 + 92 <= SP) (hC : SC < R4 \/ R4 + 92 <= SC)
    (W rest n : Nat) (sp v : List Bool) (x : Nat -> List Bool) (st : CSt R4 W rest x) (xP : x SP = sp)
    (xC : x SC = onesL n) (xV : x V = v) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N o x Y y /\ (Exists fun i => i < n /\ binV v = binV (ent xs k (binV sp) W rest i) + 1) /\
        CSt R4 W rest y /\ forall i, (i < R4 \/ R4 + 92 <= i) -> y i = x i) \/
      (IRuns xs q N o x Nn y /\ (forall i, i < n -> incB (ent xs k (binV sp) W rest i) v = false) /\
        CSt R4 W rest y /\ forall i, (i < R4 \/ R4 + 92 <= i) -> y i = x i) := by
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  have oR2 : forall z, (z < R4 \/ R4 + 92 <= z) -> forall c, c < 92 -> Nat.beq z (R4 + c) = false := fun z hz c hc => by
    cases hz with
    | inl v => exact nb_lt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R4 c))
    | inr v => exact nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R4) v)
  obtain ⟨N1, y1, R1, b1v, k1⟩ := cp1 xs q o SP (R4 + 16) (R4 + 21) a1 he.c0 (oR2 SP hP 21 (L 21 rfl)) (nb R4 16 21 rfl)
    (oR2 SP hP 16 (L 16 rfl)) sp x xP st.z16 st.a.z21
  obtain ⟨N2, y2, R2, b2v, k2⟩ := cp1 xs q a1 SC (R4 + 28) (R4 + 21) m0 he.c1 (oR2 SC hC 21 (L 21 rfl)) (nb R4 28 21 rfl)
    (oR2 SC hC 28 (L 28 rfl)) (onesL n) y1 ((k1 SC (oR2 SC hC 16 (L 16 rfl))).trans xC)
    ((k1 _ (nb R4 28 16 rfl)).trans st.z28) ((k1 _ (nb R4 21 16 rfl)).trans st.a.z21)
  have K2 : forall c, Nat.beq c 16 = false -> Nat.beq c 28 = false -> y2 (R4 + c) = x (R4 + c) := fun c a b =>
    (k2 _ (nb R4 c 28 b)).trans (k1 _ (nb R4 c 16 a))
  have K2o : forall i, (i < R4 \/ R4 + 92 <= i) -> y2 i = x i := fun i hi =>
    (k2 i (oR2 i hi 28 (L 28 rfl))).trans (k1 i (oR2 i hi 16 (L 16 rfl)))
  have ms : MSt R4 W rest y2 (binV sp) n :=
    ⟨(K2 13 rfl rfl).trans st.a.g0, (K2 14 rfl rfl).trans st.a.g1, (K2 15 rfl rfl).trans st.a.g2,
      by rw [k2 _ (nb R4 16 28 rfl), b1v], (K2 17 rfl rfl).trans st.a.g4, (K2 19 rfl rfl).trans st.a.z19,
      (K2 20 rfl rfl).trans st.a.z20, (K2 21 rfl rfl).trans st.a.z21, (K2 24 rfl rfl).trans st.a.z24,
      (K2 25 rfl rfl).trans st.a.w25, (K2 26 rfl rfl).trans st.a.z26, (K2 27 rfl rfl).trans st.a.z27, b2v⟩
  obtain ⟨N3, y3, r3⟩ := memi_run xs q m0 k R4 V f0 g0 b1 b2 b3 oc nf nf2 nx he.mm hV W rest v n (binV sp) y2 ms
    ((K2o V hV).trans xV)
  have R12 := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
  cases r3 with
  | inl A =>
    obtain ⟨R3, ex, as3, fr3⟩ := A
    obtain ⟨y4, R4c, c16, k4⟩ := clr_run xs q f0 (R4 + 16) f1 he.f0c (y3 (R4 + 16)) y3 rfl
    obtain ⟨y5, R5c, c28, k5⟩ := clr_run xs q f1 (R4 + 28) f2 he.f1c (y4 (R4 + 28)) y4 rfl
    obtain ⟨y6, R6c, c23, k6⟩ := clr_run xs q f2 (R4 + 23) Y he.f2c (y5 (R4 + 23)) y5 rfl
    have K6 : forall i, Nat.beq i (R4 + 16) = false -> Nat.beq i (R4 + 28) = false -> Nat.beq i (R4 + 23) = false ->
        y6 i = y3 i := fun i a b d => by rw [k6 i d, k5 i b, k4 i a]
    refine ⟨_, y6, Or.inl ⟨iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _
      (iruns_seq xs q _ N3 _ _ _ _ _ _ R12 R3) R4c) R5c) R6c, ex,
      ⟨ast_tr R4 W rest y3 y6 as3 (fun c a b d => K6 _ (nb R4 c 16 a) (nb R4 c 28 d) (nb R4 c 23 b)),
        by rw [k6 _ (nb R4 16 23 rfl), k5 _ (nb R4 16 28 rfl)]; exact c16, c23, by rw [k6 _ (nb R4 28 23 rfl)]; exact c28⟩,
      fun i hi => (K6 i (oR2 i hi 16 (L 16 rfl)) (oR2 i hi 28 (L 28 rfl)) (oR2 i hi 23 (L 23 rfl))).trans
        ((fr3 i hi).trans (K2o i hi))⟩⟩
  | inr B =>
    obtain ⟨R3, ne, as3, c28, fr3⟩ := B
    obtain ⟨y4, R4c, c16, k4⟩ := clr_run xs q g0 (R4 + 16) g1 he.g0c (y3 (R4 + 16)) y3 rfl
    obtain ⟨y5, R5c, c23, k5⟩ := clr_run xs q g1 (R4 + 23) Nn he.g1c (y4 (R4 + 23)) y4 rfl
    have K5 : forall i, Nat.beq i (R4 + 16) = false -> Nat.beq i (R4 + 23) = false -> y5 i = y3 i := fun i a b => by
      rw [k5 i b, k4 i a]
    refine ⟨_, y5, Or.inr ⟨iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _
      (iruns_seq xs q _ N3 _ _ _ _ _ _ R12 R3) R4c) R5c, ne,
      ⟨ast_tr R4 W rest y3 y5 as3 (fun c a b _ => K5 _ (nb R4 c 16 a) (nb R4 c 23 b)),
        by rw [k5 _ (nb R4 16 23 rfl)]; exact c16, c23, by rw [K5 _ (nb R4 28 16 rfl) (nb R4 28 23 rfl)]; exact c28⟩,
      fun i hi => (K5 i (oR2 i hi 16 (L 16 rfl)) (oR2 i hi 23 (L 23 rfl))).trans ((fr3 i hi).trans (K2o i hi))⟩⟩

end Found.Pnp1459

#print axioms Found.Pnp1459.micall_run
