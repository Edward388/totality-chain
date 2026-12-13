/-
  T330 piece 1401. found/Pnp1401 -- the window check on the tape (route (a)-2, step (viii), PNP_MAP note
  91 progress 78): the window check runs the first skip check (Sk0At, Pnp1398) at base B, the second (Sk1At,
  Pnp1399) at base B + 14 and the count check (CntAt, Pnp1396) at base B + 28, each going on on success
  and to Nn on failure. win_run: from the fields at B + 0 .. B + 5, B + 14 .. B + 19 and B + 28 .. B + 33
  and empty scratch registers it ends at bsel (winP ...) Y Nn (winP of Pnp1400) within the sum of the
  three costs, keeping every register below B or from B + 47 on).

  win_run.
    * win_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1400

namespace Found.Pnp1401

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1392 (cntP)
open Found.Pnp1393 (cost1)
open Found.Pnp1394 (cost2)
open Found.Pnp1395 (cost3 cost4)
open Found.Pnp1396 (CntAt cnt_run)
open Found.Pnp1398 (skP0 Sk0At sk0_run cost0)
open Found.Pnp1399 (skP1 Sk1At sk1_run cost1s)
open Found.Pnp1400 (winP)

/-- The window check: the three gadgets in turn. -/
theorem win_run (xs : List (List Bool)) (q : List IIns) (o B o1 o2 Y Nn : Nat)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
    (b1 b2 b3 e1 e2 e3 e4 f1 f2 f3 f4 f5 f6 g1 g2 h1 h2 h3 h4 : Nat)
    (G0 : Sk0At q o B a1 a2 a3 a4 a5 a6 a7 a8 a9 o1 Nn) (G1 : Sk1At q o1 (B + 14) c1 c2 c3 c4 c5 c6 c7 c8 c9 o2 Nn)
    (G2 : CntAt q o2 (B + 28) b1 b2 b3 e1 e2 e3 e4 f1 f2 f3 f4 f5 f6 g1 g2 h1 h2 h3 h4 Y Nn)
    (F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb : List Bool) (x : Nat -> List Bool)
    (u0 : x (B + 0) = F0) (u1 : x (B + 1) = D0) (u2 : x (B + 2) = hi0) (u3 : x (B + 3) = hi) (u4 : x (B + 4) = low)
    (u5 : x (B + 5) = k0)
    (v0 : x (B + 14 + 0) = F1) (v1 : x (B + 14 + 1) = D1) (v2 : x (B + 14 + 2) = hi) (v3 : x (B + 14 + 3) = hi1)
    (v4 : x (B + 14 + 4) = low) (v5 : x (B + 14 + 5) = k1)
    (w0 : x (B + 28 + 0) = low) (w1 : x (B + 28 + 1) = n1) (w2 : x (B + 28 + 2) = n2) (w3 : x (B + 28 + 3) = g)
    (w4 : x (B + 28 + 4) = g3) (w5 : x (B + 28 + 5) = lb)
    (z0 : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> x (B + k) = [])
    (z1 : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 14 = true -> x (B + 14 + k) = [])
    (z2 : forall k, 6 <= k -> k < 19 -> x (B + 28 + k) = []) :
    Exists fun N => Exists fun y =>
      N <= cost0 F0 D0 hi0 hi low k0 + cost1s F1 D1 hi hi1 low k1 +
        (cost1 n1 n2 lb + cost2 low n1 g + cost3 n2 g + cost4 low n2 g3) /\
      IRuns xs q N o x (bsel (winP F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb) Y Nn) y /\
      forall i, (i < B \/ B + 47 <= i) -> y i = x i := by
  have L0 : forall j, B + 14 <= B + 14 + j := fun j => Nat.le_add_right _ j
  have L1 : forall j, B + 14 + 14 <= B + 28 + j := fun j => Nat.le_add_right _ j
  have L2 : forall j, B + 14 <= B + 28 + j := fun j => Nat.le_trans (Nat.le_of_ble_eq_true rfl |> fun (t : 14 <= 28) => Nat.add_le_add_left t B) (Nat.le_add_right _ j)
  have O0 : forall i, (i < B \/ B + 47 <= i) -> (i < B + 6 \/ B + 14 <= i) := fun i h => by
    cases h with
    | inl h => exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right B 6))
    | inr h => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 14 <= 47) B) h)
  have O1 : forall i, (i < B \/ B + 47 <= i) -> (i < B + 14 + 6 \/ B + 14 + 14 <= i) := fun i h => by
    cases h with
    | inl h => exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right B 14) (Nat.le_add_right _ 6)))
    | inr h => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 28 <= 47) B) h)
  have O2 : forall i, (i < B \/ B + 47 <= i) -> (i < B + 28 + 6 \/ B + 28 + 19 <= i) := fun i h => by
    cases h with
    | inl h => exact Or.inl (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right B 28) (Nat.le_add_right _ 6)))
    | inr h => exact Or.inr h
  obtain ⟨N0, y0, d0, R0, k0'⟩ := sk0_run xs q o B a1 a2 a3 a4 a5 a6 a7 a8 a9 o1 Nn G0 F0 D0 hi0 hi low k0 x u0 u1 u2 u3 u4 u5 z0
  have P1 : forall j, y0 (B + 14 + j) = x (B + 14 + j) := fun j => k0' _ (Or.inr (L0 j))
  have P2 : forall j, y0 (B + 28 + j) = x (B + 28 + j) := fun j => k0' _ (Or.inr (L2 j))
  cases hA : skP0 F0 D0 hi0 hi low k0 with
  | false =>
    rw [hA] at R0
    rw [show winP F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb = false by
      show (skP0 F0 D0 hi0 hi low k0 && _ && _) = false; rw [hA]; rfl]
    exact ⟨N0, y0, Nat.le_trans d0 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)), R0,
      fun i hi' => k0' i (O0 i hi')⟩
  | true =>
    rw [hA] at R0
    obtain ⟨N1, y1, d1, R1, k1'⟩ := sk1_run xs q o1 (B + 14) c1 c2 c3 c4 c5 c6 c7 c8 c9 o2 Nn G1 F1 D1 hi hi1 low k1 y0
      ((P1 0).trans v0) ((P1 1).trans v1) ((P1 2).trans v2) ((P1 3).trans v3) ((P1 4).trans v4) ((P1 5).trans v5)
      (fun k a b => (P1 k).trans (z1 k a b))
    have Q2 : forall j, y1 (B + 28 + j) = x (B + 28 + j) := fun j => (k1' _ (Or.inr (L1 j))).trans (P2 j)
    cases hB : skP1 F1 D1 hi hi1 low k1 with
    | false =>
      rw [hB] at R1
      rw [show winP F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb = false by
        show (skP0 F0 D0 hi0 hi low k0 && skP1 F1 D1 hi hi1 low k1 && _) = false; rw [hA, hB]; rfl]
      refine ⟨N0 + N1, y1, Nat.le_trans (Nat.add_le_add d0 d1) (Nat.le_add_right _ _),
        iruns_seq xs q _ _ _ _ _ _ _ _ R0 R1, fun i hi' => (k1' i (O1 i hi')).trans (k0' i (O0 i hi'))⟩
    | true =>
      rw [hB] at R1
      obtain ⟨N2, y2, d2, R2, k2'⟩ := cnt_run xs q o2 (B + 28) b1 b2 b3 e1 e2 e3 e4 f1 f2 f3 f4 f5 f6 g1 g2 h1 h2 h3 h4 Y Nn G2
        low n1 n2 g g3 lb y1 ((Q2 0).trans w0) ((Q2 1).trans w1) ((Q2 2).trans w2) ((Q2 3).trans w3) ((Q2 4).trans w4)
        ((Q2 5).trans w5) (fun k a b => (Q2 k).trans (z2 k a b))
      rw [show winP F0 D0 F1 D1 low hi hi0 hi1 k0 k1 n1 n2 g g3 lb = cntP low n1 n2 g g3 lb by
        show (skP0 F0 D0 hi0 hi low k0 && skP1 F1 D1 hi hi1 low k1 && _) = _; rw [hA, hB]; rfl]
      exact ⟨N0 + N1 + N2, y2, Nat.add_le_add (Nat.add_le_add d0 d1) d2,
        iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ R0 R1) R2,
        fun i hi' => (k2' i (O2 i hi')).trans ((k1' i (O1 i hi')).trans (k0' i (O0 i hi')))⟩

end Found.Pnp1401

#print axioms Found.Pnp1401.win_run
