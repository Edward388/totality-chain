/-
  T330 piece 1393. found/Pnp1393 -- the first stage of the count check on the tape (route (a)-2, step
  (viii), PNP_MAP note 91 progress 76): with the fields at registers R + 0 .. R + 5 (low, n1, n2, g, g3,
  lb), the add temporary at R + 6, the copy temporary at R + 7 and fresh registers R + 8, R + 9,
  R + 10, Cnt1At copies n1, n2 and lb into the fresh registers and checks n1 + n2 = lb (AddEqAt,
  Pnp1390). cnt1_run: it ends at bsel (eqB (addL false n1 n2) lb) Y Nn, the temporaries end empty and
  every register other than R + 6 .. R + 10 is kept. nR, nR': register distinctness from concrete
  offsets; cp_run: copying into an empty register).

  Cnt1At; nR, nR', cp_run, cnt1_run.
    * Cnt1At; cnt1_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1392
import found.Pnp1305

namespace Found.Pnp1393

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1302 (addL)
open Found.Pnp1353 (eqB)
open Found.Pnp1390 (AddEqAt addeq_run)

theorem nR (R a b : Nat) (h : Nat.ble (a + 1) b = true) : Nat.beq (R + a) (R + b) = false :=
  Found.Pnp1305.nb_lt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true h) R)

theorem nR' (R a b : Nat) (h : Nat.ble (b + 1) a = true) : Nat.beq (R + a) (R + b) = false :=
  Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true h) R)

/-- Copying a register into an empty one. -/
theorem cp_run (xs : List (List Bool)) (q : List IIns) (o a b t e : Nat) (he : CopyAt q o a b t e)
    (hat : Nat.beq a t = false) (hbt : Nat.beq b t = false) (hab : Nat.beq a b = false) (hba : Nat.beq b a = false)
    (hta : Nat.beq t a = false) (la : List Bool) (x : Nat -> List Bool) (ha : x a = la) (hb : x b = []) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 7 * la.length + 2 /\ IRuns xs q N o x e y /\
      y b = la /\ y t = [] /\
      forall i, Nat.beq i b = false -> Nat.beq i t = false -> y i = x i := by
  obtain ⟨N, y, bN, Rn, ya, yb, yt, k⟩ := copy_run xs q o a b t e he hat hbt hab hba hta la [] x ha hb ht
  refine ⟨N, y, bN, Rn, by rw [yb]; exact app_nil2 la, yt, fun i hb' ht' => ?_⟩
  cases h : Nat.beq i a with
  | false => exact k i h hb' ht'
  | true => rw [Found.Pnp1279.eq_of_beq i a h, ya, ha]

structure Cnt1At (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 1) (R + 8) (R + 7) a1
  c2 : CopyAt q a1 (R + 2) (R + 9) (R + 7) a2
  c3 : CopyAt q a2 (R + 5) (R + 10) (R + 7) a3
  ae : AddEqAt q a3 (R + 8) (R + 9) (R + 6) (R + 10) a4 Y Nn

def cost1 (n1 n2 lb : List Bool) : Nat :=
  (7 * n1.length + 2) + (7 * n2.length + 2) + (7 * lb.length + 2) +
    (4 * (n1.length + n2.length) + 4 + (3 * (addL false n1 n2).length + 1) + (2 * (addL false n1 n2).length + 2))

theorem cnt1_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) (he : Cnt1At q o R a1 a2 a3 a4 Y Nn)
    (n1 n2 lb : List Bool) (x : Nat -> List Bool) (h1 : x (R + 1) = n1) (h2 : x (R + 2) = n2) (h5 : x (R + 5) = lb)
    (h6 : x (R + 6) = []) (h7 : x (R + 7) = []) (h8 : x (R + 8) = []) (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) :
    Exists fun N => Exists fun y => N <= cost1 n1 n2 lb /\ IRuns xs q N o x (bsel (eqB (addL false n1 n2) lb) Y Nn) y /\
      y (R + 6) = [] /\ y (R + 7) = [] /\
      forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> Nat.beq i (R + 8) = false ->
        Nat.beq i (R + 9) = false -> Nat.beq i (R + 10) = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, p1, u1, k1⟩ := cp_run xs q o (R + 1) (R + 8) (R + 7) a1 he.c1
    (nR R 1 7 rfl) (nR' R 8 7 rfl) (nR R 1 8 rfl) (nR' R 8 1 rfl) (nR' R 7 1 rfl) n1 x h1 h8 h7
  have e2 : y1 (R + 2) = n2 := by rw [k1 _ (nR R 2 8 rfl) (nR R 2 7 rfl)]; exact h2
  have e9 : y1 (R + 9) = [] := by rw [k1 _ (nR' R 9 8 rfl) (nR' R 9 7 rfl)]; exact h9
  obtain ⟨N2, y2, b2, R2, v2, u2, k2⟩ := cp_run xs q a1 (R + 2) (R + 9) (R + 7) a2 he.c2
    (nR R 2 7 rfl) (nR' R 9 7 rfl) (nR R 2 9 rfl) (nR' R 9 2 rfl) (nR' R 7 2 rfl) n2 y1 e2 e9 u1
  have e5 : y2 (R + 5) = lb := by
    rw [k2 _ (nR R 5 9 rfl) (nR R 5 7 rfl), k1 _ (nR R 5 8 rfl) (nR R 5 7 rfl)]; exact h5
  have e10 : y2 (R + 10) = [] := by
    rw [k2 _ (nR' R 10 9 rfl) (nR' R 10 7 rfl), k1 _ (nR' R 10 8 rfl) (nR' R 10 7 rfl)]; exact h10
  obtain ⟨N3, y3, b3, R3, c3, u3, k3⟩ := cp_run xs q a2 (R + 5) (R + 10) (R + 7) a3 he.c3
    (nR R 5 7 rfl) (nR' R 10 7 rfl) (nR R 5 10 rfl) (nR' R 10 5 rfl) (nR' R 7 5 rfl) lb y2 e5 e10 u2
  have f8 : y3 (R + 8) = n1 := by rw [k3 _ (nR R 8 10 rfl) (nR' R 8 7 rfl), k2 _ (nR R 8 9 rfl) (nR' R 8 7 rfl)]; exact p1
  have f9 : y3 (R + 9) = n2 := by rw [k3 _ (nR R 9 10 rfl) (nR' R 9 7 rfl)]; exact v2
  have f6 : y3 (R + 6) = [] := by
    rw [k3 _ (nR R 6 10 rfl) (nR R 6 7 rfl), k2 _ (nR R 6 9 rfl) (nR R 6 7 rfl), k1 _ (nR R 6 8 rfl) (nR R 6 7 rfl)]
    exact h6
  obtain ⟨N4, y4, b4, R4, t4, k4⟩ := addeq_run xs q a3 (R + 8) (R + 9) (R + 6) (R + 10) a4 Y Nn he.ae
    (nR R 8 9 rfl) (nR' R 9 8 rfl) (nR' R 8 6 rfl) (nR R 6 8 rfl) (nR' R 9 6 rfl) (nR R 6 9 rfl)
    (nR R 8 10 rfl) (nR' R 10 8 rfl) (nR' R 10 9 rfl) (nR' R 10 6 rfl) n1 n2 lb y3 f8 f9 f6 c3
  refine ⟨N1 + (N2 + (N3 + N4)), y4, ?_,
    iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3 R4)),
    ?_, ?_, fun i i6 i7 i8 i9 i10 => by rw [k4 i i8 i9 i6 i10, k3 i i10 i7, k2 i i9 i7, k1 i i8 i7]⟩
  · show _ <= (7 * n1.length + 2) + (7 * n2.length + 2) + (7 * lb.length + 2) + _
    have g : forall (a b c d : Nat), a + (b + (c + d)) = a + b + c + d := fun a b c d => by lib_nat
    rw [g]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4
  · exact t4
  · rw [k4 _ (nR R 7 8 rfl) (nR R 7 9 rfl) (nR' R 7 6 rfl) (nR R 7 10 rfl)]; exact u3

end Found.Pnp1393

#print axioms Found.Pnp1393.nR
#print axioms Found.Pnp1393.nR'
#print axioms Found.Pnp1393.cp_run
#print axioms Found.Pnp1393.cnt1_run
