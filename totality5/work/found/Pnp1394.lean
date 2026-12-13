/-
  T330 piece 1394. found/Pnp1394 -- the second stage of the count check on the tape (route (a)-2,
  step (viii), PNP_MAP note 91 progress 76): with the register layout of Pnp1393 and fresh registers
  R + 11, R + 12, R + 13, Cnt2At copies low and n1, adds them (AddAtB, Pnp1302), copies g and adds
  it, copies low and compares the sum with 2^|low| (PowAt, Pnp1391). cnt2_run: it ends at
  bsel (pwB low (addL false (addL false low n1) g)) Y Nn, the temporaries end empty and every
  register other than R + 6, R + 7, R + 11 .. R + 13 is kept).

  Cnt2At, cost2; cnt2_run.
    * Cnt2At; cnt2_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1393

namespace Found.Pnp1394

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1294 (CopyAt)
open Found.Pnp1302 (addL AddAtB add_run)
open Found.Pnp1391 (pwB PowAt pow_run)
open Found.Pnp1393 (nR nR' cp_run)

structure Cnt2At (q : List IIns) (o R a1 a2 a3 a4 a5 a6 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 0) (R + 11) (R + 7) a1
  c2 : CopyAt q a1 (R + 1) (R + 12) (R + 7) a2
  ad1 : AddAtB q a2 (R + 11) (R + 12) (R + 6) a3
  c3 : CopyAt q a3 (R + 3) (R + 12) (R + 7) a4
  ad2 : AddAtB q a4 (R + 11) (R + 12) (R + 6) a5
  c4 : CopyAt q a5 (R + 0) (R + 13) (R + 7) a6
  pw : PowAt q a6 (R + 13) (R + 11) Y Nn

def cost2 (low n1 g : List Bool) : Nat :=
  (7 * low.length + 2) + (7 * n1.length + 2) +
    (4 * (low.length + n1.length) + 4 + (3 * (addL false low n1).length + 1)) + (7 * g.length + 2) +
    (4 * ((addL false low n1).length + g.length) + 4 + (3 * (addL false (addL false low n1) g).length + 1)) +
    (7 * low.length + 2) + (2 * low.length + 3)

theorem cnt2_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 a5 a6 Y Nn : Nat)
    (he : Cnt2At q o R a1 a2 a3 a4 a5 a6 Y Nn)
    (low n1 g : List Bool) (x : Nat -> List Bool) (h0 : x (R + 0) = low) (h1 : x (R + 1) = n1) (h3 : x (R + 3) = g)
    (h6 : x (R + 6) = []) (h7 : x (R + 7) = []) (h11 : x (R + 11) = []) (h12 : x (R + 12) = []) (h13 : x (R + 13) = []) :
    Exists fun N => Exists fun y => N <= cost2 low n1 g /\
      IRuns xs q N o x (bsel (pwB low (addL false (addL false low n1) g)) Y Nn) y /\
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
  obtain ⟨N7, y7, b7, R7, k7⟩ := pow_run xs q a6 (R + 13) (R + 11) Y Nn he.pw (nR R 11 13 rfl)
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

end Found.Pnp1394

#print axioms Found.Pnp1394.cnt2_run
