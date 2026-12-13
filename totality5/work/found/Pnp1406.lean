/-
  T330 piece 1406. found/Pnp1406 -- the stages of the count check by values (route (a)-2, step (viii),
  PNP_MAP note 91 progress 79): Cnt1Z, Cnt2Z, Cnt4Z are the stages Cnt1At (Pnp1393), Cnt2At (Pnp1394),
  Cnt4At (Pnp1395) with the value comparisons AddEqZAt (Pnp1404) and PowZAt (Pnp1403) in place of the
  list comparisons; the third stage (Cnt3At) is unchanged. cnt1z_run, cnt2z_run, cnt4z_run: they end at
  the yes label exactly when the value conjunct holds, the temporaries end empty and every register
  outside the temporaries and the fresh registers is kept).

  Cnt1Z, Cnt2Z, Cnt4Z, cost1z, cost2z, cost4z; cnt1z_run, cnt2z_run, cnt4z_run.
    * Cnt1Z, Cnt2Z, Cnt4Z; cnt1z_run, cnt2z_run, cnt4z_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1405

namespace Found.Pnp1406

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1294 (CopyAt)
open Found.Pnp1302 (addL AddAtB add_run)
open Found.Pnp1402 (eqzB)
open Found.Pnp1403 (pwzB PowZAt powz_run)
open Found.Pnp1404 (AddEqZAt addeqz_run)
open Found.Pnp1393 (nR nR' cp_run)

structure Cnt1Z (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 1) (R + 8) (R + 7) a1
  c2 : CopyAt q a1 (R + 2) (R + 9) (R + 7) a2
  c3 : CopyAt q a2 (R + 5) (R + 10) (R + 7) a3
  ae : AddEqZAt q a3 (R + 8) (R + 9) (R + 6) (R + 10) a4 Y Nn

def cost1z (n1 n2 lb : List Bool) : Nat :=
  (7 * n1.length + 2) + (7 * n2.length + 2) + (7 * lb.length + 2) +
    (4 * (n1.length + n2.length) + 4 + (3 * (addL false n1 n2).length + 1) + ((addL false n1 n2).length + lb.length + 2))

theorem cnt1z_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) (he : Cnt1Z q o R a1 a2 a3 a4 Y Nn)
    (n1 n2 lb : List Bool) (x : Nat -> List Bool) (h1 : x (R + 1) = n1) (h2 : x (R + 2) = n2) (h5 : x (R + 5) = lb)
    (h6 : x (R + 6) = []) (h7 : x (R + 7) = []) (h8 : x (R + 8) = []) (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) :
    Exists fun N => Exists fun y => N <= cost1z n1 n2 lb /\ IRuns xs q N o x (bsel (eqzB (addL false n1 n2) lb) Y Nn) y /\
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
  obtain ⟨N4, y4, b4, R4, t4, k4⟩ := addeqz_run xs q a3 (R + 8) (R + 9) (R + 6) (R + 10) a4 Y Nn he.ae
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

structure Cnt2Z (q : List IIns) (o R a1 a2 a3 a4 a5 a6 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 0) (R + 11) (R + 7) a1
  c2 : CopyAt q a1 (R + 1) (R + 12) (R + 7) a2
  ad1 : AddAtB q a2 (R + 11) (R + 12) (R + 6) a3
  c3 : CopyAt q a3 (R + 3) (R + 12) (R + 7) a4
  ad2 : AddAtB q a4 (R + 11) (R + 12) (R + 6) a5
  c4 : CopyAt q a5 (R + 0) (R + 13) (R + 7) a6
  pw : PowZAt q a6 (R + 13) (R + 11) Y Nn

def cost2z (low n1 g : List Bool) : Nat :=
  (7 * low.length + 2) + (7 * n1.length + 2) +
    (4 * (low.length + n1.length) + 4 + (3 * (addL false low n1).length + 1)) + (7 * g.length + 2) +
    (4 * ((addL false low n1).length + g.length) + 4 + (3 * (addL false (addL false low n1) g).length + 1)) +
    (7 * low.length + 2) + (2 * low.length + (addL false (addL false low n1) g).length + 4)

theorem cnt2z_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 a5 a6 Y Nn : Nat)
    (he : Cnt2Z q o R a1 a2 a3 a4 a5 a6 Y Nn)
    (low n1 g : List Bool) (x : Nat -> List Bool) (h0 : x (R + 0) = low) (h1 : x (R + 1) = n1) (h3 : x (R + 3) = g)
    (h6 : x (R + 6) = []) (h7 : x (R + 7) = []) (h11 : x (R + 11) = []) (h12 : x (R + 12) = []) (h13 : x (R + 13) = []) :
    Exists fun N => Exists fun y => N <= cost2z low n1 g /\
      IRuns xs q N o x (bsel (pwzB low (addL false (addL false low n1) g)) Y Nn) y /\
      y (R + 6) = [] /\ y (R + 7) = [] /\
      forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> Nat.beq i (R + 11) = false ->
        Nat.beq i (R + 12) = false -> Nat.beq i (R + 13) = false -> y i = x i := by
  have hR0 : x (R + 0) = low := h0
  obtain ⟨N1, y1, b1, R1, p1, u1, k1⟩ := cp_run xs q o (R + 0) (R + 11) (R + 7) a1 he.c1
    (nR R 0 7 rfl) (nR' R 11 7 rfl) (nR R 0 11 rfl) (nR' R 11 0 rfl) (nR' R 7 0 rfl) low x hR0 h11 h7
  have e1 : y1 (R + 1) = n1 := by rw [k1 _ (nR R 1 11 rfl) (nR R 1 7 rfl)]; exact h1
  have e12 : y1 (R + 12) = [] := by rw [k1 _ (nR' R 12 11 rfl) (nR' R 12 7 rfl)]; exact h12
  obtain ⟨N2, y2, b2, R2, v2, u2, k2⟩ := cp_run xs q a1 (R + 1) (R + 12) (R + 7) a2 he.c2
    (nR R 1 7 rfl) (nR' R 12 7 rfl) (nR R 1 12 rfl) (nR' R 12 1 rfl) (nR' R 7 1 rfl) n1 y1 e1 e12 u1
  have f11 : y2 (R + 11) = low := by rw [k2 _ (nR R 11 12 rfl) (nR' R 11 7 rfl)]; exact p1
  have f6 : y2 (R + 6) = [] := by
    rw [k2 _ (nR R 6 12 rfl) (nR R 6 7 rfl), k1 _ (nR R 6 11 rfl) (nR R 6 7 rfl)]; exact h6
  obtain ⟨N3, y3, b3, R3, s3, v3, t3, k3⟩ := add_run xs q a2 (R + 11) (R + 12) (R + 6) a3 he.ad1
    (nR R 11 12 rfl) (nR' R 12 11 rfl) (nR' R 11 6 rfl) (nR R 6 11 rfl) (nR' R 12 6 rfl) (nR R 6 12 rfl)
    low n1 y2 f11 v2 f6
  have e3 : y3 (R + 3) = g := by
    rw [k3 _ (nR R 3 11 rfl) (nR R 3 12 rfl) (nR R 3 6 rfl), k2 _ (nR R 3 12 rfl) (nR R 3 7 rfl),
      k1 _ (nR R 3 11 rfl) (nR R 3 7 rfl)]; exact h3
  have g7 : y3 (R + 7) = [] := by rw [k3 _ (nR R 7 11 rfl) (nR R 7 12 rfl) (nR' R 7 6 rfl)]; exact u2
  obtain ⟨N4, y4, b4, R4, v4, u4, k4⟩ := cp_run xs q a3 (R + 3) (R + 12) (R + 7) a4 he.c3
    (nR R 3 7 rfl) (nR' R 12 7 rfl) (nR R 3 12 rfl) (nR' R 12 3 rfl) (nR' R 7 3 rfl) g y3 e3 v3 g7
  have f11' : y4 (R + 11) = addL false low n1 := by rw [k4 _ (nR R 11 12 rfl) (nR' R 11 7 rfl)]; exact s3
  have f6' : y4 (R + 6) = [] := by rw [k4 _ (nR R 6 12 rfl) (nR R 6 7 rfl)]; exact t3
  obtain ⟨N5, y5, b5, R5, s5, _, t5, k5⟩ := add_run xs q a4 (R + 11) (R + 12) (R + 6) a5 he.ad2
    (nR R 11 12 rfl) (nR' R 12 11 rfl) (nR' R 11 6 rfl) (nR R 6 11 rfl) (nR' R 12 6 rfl) (nR R 6 12 rfl)
    (addL false low n1) g y4 f11' v4 f6'
  have e0 : y5 (R + 0) = low := by
    rw [k5 _ (nR R 0 11 rfl) (nR R 0 12 rfl) (nR R 0 6 rfl), k4 _ (nR R 0 12 rfl) (nR R 0 7 rfl),
      k3 _ (nR R 0 11 rfl) (nR R 0 12 rfl) (nR R 0 6 rfl), k2 _ (nR R 0 12 rfl) (nR R 0 7 rfl),
      k1 _ (nR R 0 11 rfl) (nR R 0 7 rfl)]; exact hR0
  have e13 : y5 (R + 13) = [] := by
    rw [k5 _ (nR' R 13 11 rfl) (nR' R 13 12 rfl) (nR' R 13 6 rfl), k4 _ (nR' R 13 12 rfl) (nR' R 13 7 rfl),
      k3 _ (nR' R 13 11 rfl) (nR' R 13 12 rfl) (nR' R 13 6 rfl), k2 _ (nR' R 13 12 rfl) (nR' R 13 7 rfl),
      k1 _ (nR' R 13 11 rfl) (nR' R 13 7 rfl)]; exact h13
  have g7' : y5 (R + 7) = [] := by rw [k5 _ (nR R 7 11 rfl) (nR R 7 12 rfl) (nR' R 7 6 rfl)]; exact u4
  obtain ⟨N6, y6, b6, R6, c6, u6, k6⟩ := cp_run xs q a5 (R + 0) (R + 13) (R + 7) a6 he.c4
    (nR R 0 7 rfl) (nR' R 13 7 rfl) (nR R 0 13 rfl) (nR' R 13 0 rfl) (nR' R 7 0 rfl) low y5 e0 e13 g7'
  have f11'' : y6 (R + 11) = addL false (addL false low n1) g := by
    rw [k6 _ (nR R 11 13 rfl) (nR' R 11 7 rfl)]; exact s5
  obtain ⟨N7, y7, b7, R7, k7⟩ := powz_run xs q a6 (R + 13) (R + 11) Y Nn he.pw (nR R 11 13 rfl)
    low _ y6 c6 f11''
  refine ⟨N1 + (N2 + (N3 + (N4 + (N5 + (N6 + N7))))), y7, ?_,
    iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3
      (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6 R7))))),
    ?_, ?_, fun i i6 i7 i11 i12 i13 => by
      rw [k7 i i13 i11, k6 i i13 i7, k5 i i11 i12 i6, k4 i i12 i7, k3 i i11 i12 i6, k2 i i12 i7, k1 i i11 i7]⟩
  · show _ <= (7 * low.length + 2) + (7 * n1.length + 2) + _ + (7 * g.length + 2) + _ + (7 * low.length + 2) + _
    have g : forall (a b c d e f h : Nat), a + (b + (c + (d + (e + (f + h))))) = a + b + c + d + e + f + h :=
      fun a b c d e f h => by lib_nat
    rw [g]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4) b5) b6) b7
  · rw [k7 _ (nR R 6 13 rfl) (nR R 6 11 rfl), k6 _ (nR R 6 13 rfl) (nR R 6 7 rfl)]; exact t5
  · rw [k7 _ (nR R 7 13 rfl) (nR R 7 11 rfl)]; exact u6

structure Cnt4Z (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 2) (R + 16) (R + 7) a1
  c2 : CopyAt q a1 (R + 4) (R + 17) (R + 7) a2
  ad : AddAtB q a2 (R + 16) (R + 17) (R + 6) a3
  c3 : CopyAt q a3 (R + 0) (R + 18) (R + 7) a4
  pw : PowZAt q a4 (R + 18) (R + 16) Y Nn

def cost4z (low n2 g3 : List Bool) : Nat :=
  (7 * n2.length + 2) + (7 * g3.length + 2) +
    (4 * (n2.length + g3.length) + 4 + (3 * (addL false n2 g3).length + 1)) + (7 * low.length + 2) + (2 * low.length + (addL false n2 g3).length + 4)

theorem cnt4z_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) (he : Cnt4Z q o R a1 a2 a3 a4 Y Nn)
    (low n2 g3 : List Bool) (x : Nat -> List Bool) (h0 : x (R + 0) = low) (h2 : x (R + 2) = n2) (h4 : x (R + 4) = g3)
    (h6 : x (R + 6) = []) (h7 : x (R + 7) = []) (h16 : x (R + 16) = []) (h17 : x (R + 17) = []) (h18 : x (R + 18) = []) :
    Exists fun N => Exists fun y => N <= cost4z low n2 g3 /\
      IRuns xs q N o x (bsel (pwzB low (addL false n2 g3)) Y Nn) y /\ y (R + 6) = [] /\ y (R + 7) = [] /\
      forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> Nat.beq i (R + 16) = false ->
        Nat.beq i (R + 17) = false -> Nat.beq i (R + 18) = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, p1, u1, k1⟩ := cp_run xs q o (R + 2) (R + 16) (R + 7) a1 he.c1
    (nR R 2 7 rfl) (nR' R 16 7 rfl) (nR R 2 16 rfl) (nR' R 16 2 rfl) (nR' R 7 2 rfl) n2 x h2 h16 h7
  have e4 : y1 (R + 4) = g3 := by rw [k1 _ (nR R 4 16 rfl) (nR R 4 7 rfl)]; exact h4
  have e17 : y1 (R + 17) = [] := by rw [k1 _ (nR' R 17 16 rfl) (nR' R 17 7 rfl)]; exact h17
  obtain ⟨N2, y2, b2, R2, v2, u2, k2⟩ := cp_run xs q a1 (R + 4) (R + 17) (R + 7) a2 he.c2
    (nR R 4 7 rfl) (nR' R 17 7 rfl) (nR R 4 17 rfl) (nR' R 17 4 rfl) (nR' R 7 4 rfl) g3 y1 e4 e17 u1
  have f16 : y2 (R + 16) = n2 := by rw [k2 _ (nR R 16 17 rfl) (nR' R 16 7 rfl)]; exact p1
  have f6 : y2 (R + 6) = [] := by
    rw [k2 _ (nR R 6 17 rfl) (nR R 6 7 rfl), k1 _ (nR R 6 16 rfl) (nR R 6 7 rfl)]; exact h6
  obtain ⟨N3, y3, b3, R3, s3, _, t3, k3⟩ := add_run xs q a2 (R + 16) (R + 17) (R + 6) a3 he.ad
    (nR R 16 17 rfl) (nR' R 17 16 rfl) (nR' R 16 6 rfl) (nR R 6 16 rfl) (nR' R 17 6 rfl) (nR R 6 17 rfl)
    n2 g3 y2 f16 v2 f6
  have e0 : y3 (R + 0) = low := by
    rw [k3 _ (nR R 0 16 rfl) (nR R 0 17 rfl) (nR R 0 6 rfl), k2 _ (nR R 0 17 rfl) (nR R 0 7 rfl),
      k1 _ (nR R 0 16 rfl) (nR R 0 7 rfl)]; exact h0
  have e18 : y3 (R + 18) = [] := by
    rw [k3 _ (nR' R 18 16 rfl) (nR' R 18 17 rfl) (nR' R 18 6 rfl), k2 _ (nR' R 18 17 rfl) (nR' R 18 7 rfl),
      k1 _ (nR' R 18 16 rfl) (nR' R 18 7 rfl)]; exact h18
  have g7 : y3 (R + 7) = [] := by rw [k3 _ (nR R 7 16 rfl) (nR R 7 17 rfl) (nR' R 7 6 rfl)]; exact u2
  obtain ⟨N4, y4, b4, R4, c4, u4, k4⟩ := cp_run xs q a3 (R + 0) (R + 18) (R + 7) a4 he.c3
    (nR R 0 7 rfl) (nR' R 18 7 rfl) (nR R 0 18 rfl) (nR' R 18 0 rfl) (nR' R 7 0 rfl) low y3 e0 e18 g7
  have f16' : y4 (R + 16) = addL false n2 g3 := by rw [k4 _ (nR R 16 18 rfl) (nR' R 16 7 rfl)]; exact s3
  obtain ⟨N5, y5, b5, R5, k5⟩ := powz_run xs q a4 (R + 18) (R + 16) Y Nn he.pw (nR R 16 18 rfl) low _ y4 c4 f16'
  refine ⟨N1 + (N2 + (N3 + (N4 + N5))), y5, ?_,
    iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3
      (iruns_seq xs q _ _ _ _ _ _ _ _ R4 R5))),
    by rw [k5 _ (nR R 6 18 rfl) (nR R 6 16 rfl), k4 _ (nR R 6 18 rfl) (nR R 6 7 rfl)]; exact t3,
    by rw [k5 _ (nR R 7 18 rfl) (nR R 7 16 rfl)]; exact u4,
    fun i i6 i7 i16 i17 i18 => by rw [k5 i i18 i16, k4 i i18 i7, k3 i i16 i17 i6, k2 i i17 i7, k1 i i16 i7]⟩
  show _ <= (7 * n2.length + 2) + (7 * g3.length + 2) + _ + (7 * low.length + 2) + _
  have g : forall (a b c d e : Nat), a + (b + (c + (d + e))) = a + b + c + d + e := fun a b c d e => by lib_nat
  rw [g]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4) b5

end Found.Pnp1406

#print axioms Found.Pnp1406.cnt1z_run
#print axioms Found.Pnp1406.cnt2z_run
#print axioms Found.Pnp1406.cnt4z_run
