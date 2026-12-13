/-
  T330 piece 1395. found/Pnp1395 -- the third and fourth stages of the count check on the tape (route
  (a)-2, step (viii), PNP_MAP note 91 progress 76): with the register layout of Pnp1393, Cnt3At copies
  n2 and g into R + 14, R + 15 and checks that one of them is zero (OrZAt, Pnp1389); Cnt4At copies n2
  and g3 into R + 16, R + 17, adds them, copies low into R + 18 and compares the sum with 2^|low|
  (PowAt, Pnp1391). cnt3_run / cnt4_run: they end at the yes label exactly when the conjunct holds,
  the temporaries end empty and every register outside the temporaries and the fresh registers is
  kept).

  Cnt3At, Cnt4At, cost3, cost4; cnt3_run, cnt4_run.
    * Cnt3At, Cnt4At; cnt3_run, cnt4_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1394

namespace Found.Pnp1395

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1294 (CopyAt)
open Found.Pnp1302 (addL AddAtB add_run)
open Found.Pnp1354 (allF)
open Found.Pnp1389 (OrZAt orz_run)
open Found.Pnp1391 (pwB PowAt pow_run)
open Found.Pnp1393 (nR nR' cp_run)

structure Cnt3At (q : List IIns) (o R a1 a2 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 2) (R + 14) (R + 7) a1
  c2 : CopyAt q a1 (R + 3) (R + 15) (R + 7) a2
  oz : OrZAt q a2 (R + 14) (R + 15) Y Nn

def cost3 (n2 g : List Bool) : Nat := (7 * n2.length + 2) + (7 * g.length + 2) + (n2.length + g.length + 2)

theorem cnt3_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 Y Nn : Nat) (he : Cnt3At q o R a1 a2 Y Nn)
    (n2 g : List Bool) (x : Nat -> List Bool) (h2 : x (R + 2) = n2) (h3 : x (R + 3) = g)
    (h7 : x (R + 7) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = []) :
    Exists fun N => Exists fun y => N <= cost3 n2 g /\ IRuns xs q N o x (bsel (allF n2 || allF g) Y Nn) y /\
      y (R + 7) = [] /\
      forall i, Nat.beq i (R + 7) = false -> Nat.beq i (R + 14) = false -> Nat.beq i (R + 15) = false -> y i = x i := by
  obtain ⟨N1, y1, b1, R1, p1, u1, k1⟩ := cp_run xs q o (R + 2) (R + 14) (R + 7) a1 he.c1
    (nR R 2 7 rfl) (nR' R 14 7 rfl) (nR R 2 14 rfl) (nR' R 14 2 rfl) (nR' R 7 2 rfl) n2 x h2 h14 h7
  have e3 : y1 (R + 3) = g := by rw [k1 _ (nR R 3 14 rfl) (nR R 3 7 rfl)]; exact h3
  have e15 : y1 (R + 15) = [] := by rw [k1 _ (nR' R 15 14 rfl) (nR' R 15 7 rfl)]; exact h15
  obtain ⟨N2, y2, b2, R2, v2, u2, k2⟩ := cp_run xs q a1 (R + 3) (R + 15) (R + 7) a2 he.c2
    (nR R 3 7 rfl) (nR' R 15 7 rfl) (nR R 3 15 rfl) (nR' R 15 3 rfl) (nR' R 7 3 rfl) g y1 e3 e15 u1
  have f14 : y2 (R + 14) = n2 := by rw [k2 _ (nR R 14 15 rfl) (nR' R 14 7 rfl)]; exact p1
  obtain ⟨N3, y3, b3, R3, k3⟩ := orz_run xs q a2 (R + 14) (R + 15) Y Nn he.oz n2 g y2 f14 v2 (nR' R 15 14 rfl)
  refine ⟨N1 + (N2 + N3), y3, ?_, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 R3),
    by rw [k3 _ (nR R 7 14 rfl) (nR R 7 15 rfl)]; exact u2,
    fun i i7 i14 i15 => by rw [k3 i i14 i15, k2 i i15 i7, k1 i i14 i7]⟩
  show _ <= (7 * n2.length + 2) + (7 * g.length + 2) + _
  rw [<- Nat.add_assoc]; exact Nat.add_le_add (Nat.add_le_add b1 b2) b3

structure Cnt4At (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) : Prop where
  c1 : CopyAt q o (R + 2) (R + 16) (R + 7) a1
  c2 : CopyAt q a1 (R + 4) (R + 17) (R + 7) a2
  ad : AddAtB q a2 (R + 16) (R + 17) (R + 6) a3
  c3 : CopyAt q a3 (R + 0) (R + 18) (R + 7) a4
  pw : PowAt q a4 (R + 18) (R + 16) Y Nn

def cost4 (low n2 g3 : List Bool) : Nat :=
  (7 * n2.length + 2) + (7 * g3.length + 2) +
    (4 * (n2.length + g3.length) + 4 + (3 * (addL false n2 g3).length + 1)) + (7 * low.length + 2) + (2 * low.length + 3)

theorem cnt4_run (xs : List (List Bool)) (q : List IIns) (o R a1 a2 a3 a4 Y Nn : Nat) (he : Cnt4At q o R a1 a2 a3 a4 Y Nn)
    (low n2 g3 : List Bool) (x : Nat -> List Bool) (h0 : x (R + 0) = low) (h2 : x (R + 2) = n2) (h4 : x (R + 4) = g3)
    (h6 : x (R + 6) = []) (h7 : x (R + 7) = []) (h16 : x (R + 16) = []) (h17 : x (R + 17) = []) (h18 : x (R + 18) = []) :
    Exists fun N => Exists fun y => N <= cost4 low n2 g3 /\
      IRuns xs q N o x (bsel (pwB low (addL false n2 g3)) Y Nn) y /\ y (R + 6) = [] /\ y (R + 7) = [] /\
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
  obtain ⟨N5, y5, b5, R5, k5⟩ := pow_run xs q a4 (R + 18) (R + 16) Y Nn he.pw (nR R 16 18 rfl) low _ y4 c4 f16'
  refine ⟨N1 + (N2 + (N3 + (N4 + N5))), y5, ?_,
    iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3
      (iruns_seq xs q _ _ _ _ _ _ _ _ R4 R5))),
    by rw [k5 _ (nR R 6 18 rfl) (nR R 6 16 rfl), k4 _ (nR R 6 18 rfl) (nR R 6 7 rfl)]; exact t3,
    by rw [k5 _ (nR R 7 18 rfl) (nR R 7 16 rfl)]; exact u4,
    fun i i6 i7 i16 i17 i18 => by rw [k5 i i18 i16, k4 i i18 i7, k3 i i16 i17 i6, k2 i i17 i7, k1 i i16 i7]⟩
  show _ <= (7 * n2.length + 2) + (7 * g3.length + 2) + _ + (7 * low.length + 2) + _
  have g : forall (a b c d e : Nat), a + (b + (c + (d + e))) = a + b + c + d + e := fun a b c d e => by lib_nat
  rw [g]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4) b5

end Found.Pnp1395

#print axioms Found.Pnp1395.cnt3_run
#print axioms Found.Pnp1395.cnt4_run
