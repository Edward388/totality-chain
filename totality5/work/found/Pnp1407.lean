/-
  T330 piece 1407. found/Pnp1407 -- the count check by values on the tape (route (a)-2, step (viii),
  PNP_MAP note 91 progress 79): CntZAt runs the stages Cnt1Z, Cnt2Z (Pnp1406), Cnt3At (Pnp1395) and
  Cnt4Z (Pnp1406) in turn, each going to the next on success and to Nn on failure. cntz_run: from the
  fields low, n1, n2, g, g3, lb at R + 0 .. R + 5 and empty registers R + 6 .. R + 18 it ends at
  bsel (cntZ low n1 n2 g g3 lb) Y Nn (cntZ of Pnp1405) within cost1z + cost2z + cost3 + cost4z steps,
  keeping every register below R + 6 or from R + 19 on. outW': such registers differ from
  R + 6 .. R + 18).

  CntZAt; outW', cntz_run.
    * CntZAt; cntz_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1406

namespace Found.Pnp1407

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1302 (addL)
open Found.Pnp1402 (eqzB)
open Found.Pnp1354 (allF)
open Found.Pnp1403 (pwzB)
open Found.Pnp1405 (cntZ)
open Found.Pnp1393 (nR nR')
open Found.Pnp1406 (Cnt1Z cnt1z_run cost1z Cnt2Z cnt2z_run cost2z Cnt4Z cnt4z_run cost4z)
open Found.Pnp1395 (Cnt3At cnt3_run cost3)

structure CntZAt (q : List IIns) (o R b1 b2 b3 a1 a2 a3 a4 c1 c2 c3 c4 c5 c6 d1 d2 e1 e2 e3 e4 Y Nn : Nat) : Prop where
  s1 : Cnt1Z q o R a1 a2 a3 a4 b1 Nn
  s2 : Cnt2Z q b1 R c1 c2 c3 c4 c5 c6 b2 Nn
  s3 : Cnt3At q b2 R d1 d2 b3 Nn
  s4 : Cnt4Z q b3 R e1 e2 e3 e4 Y Nn

theorem outW' (R i k : Nat) (hk : 6 <= k) (hk' : k < 19) (h : i < R + 6 \/ R + 19 <= i) : Nat.beq i (R + k) = false := by
  cases h with
  | inl hl => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hl (Nat.add_le_add_left hk R))
  | inr hr => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk' R) hr)

theorem cntz_run (xs : List (List Bool)) (q : List IIns) (o R b1 b2 b3 a1 a2 a3 a4 c1 c2 c3 c4 c5 c6 d1 d2 e1 e2 e3 e4 Y Nn : Nat)
    (he : CntZAt q o R b1 b2 b3 a1 a2 a3 a4 c1 c2 c3 c4 c5 c6 d1 d2 e1 e2 e3 e4 Y Nn)
    (low n1 n2 g g3 lb : List Bool) (x : Nat -> List Bool)
    (h0 : x (R + 0) = low) (h1 : x (R + 1) = n1) (h2 : x (R + 2) = n2) (h3 : x (R + 3) = g) (h4 : x (R + 4) = g3)
    (h5 : x (R + 5) = lb) (hz : forall k, 6 <= k -> k < 19 -> x (R + k) = []) :
    Exists fun N => Exists fun y => N <= cost1z n1 n2 lb + cost2z low n1 g + cost3 n2 g + cost4z low n2 g3 /\
      IRuns xs q N o x (bsel (cntZ low n1 n2 g g3 lb) Y Nn) y /\
      forall i, (i < R + 6 \/ R + 19 <= i) -> y i = x i := by
  have z : forall k, Nat.ble 6 k = true -> Nat.ble (k + 1) 19 = true -> x (R + k) = [] :=
    fun k a b => hz k (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b)
  have ow : forall k i, (i < R + 6 \/ R + 19 <= i) -> Nat.ble 6 k = true -> Nat.ble (k + 1) 19 = true -> Nat.beq i (R + k) = false :=
    fun k i h a b => outW' R i k (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b) h
  have gl : forall (A B C D : Nat), A <= A + B + C + D := fun A B C D => Nat.le_trans (Nat.le_add_right A B) (Nat.le_trans (Nat.le_add_right _ C) (Nat.le_add_right _ D))
  obtain ⟨N1, y1, bd1, R1, t1, u1, k1⟩ := cnt1z_run xs q o R a1 a2 a3 a4 b1 Nn he.s1 n1 n2 lb x h1 h2 h5
    (z 6 rfl rfl) (z 7 rfl rfl) (z 8 rfl rfl) (z 9 rfl rfl) (z 10 rfl rfl)
  cases hA : eqzB (addL false n1 n2) lb with
  | false =>
    rw [hA] at R1
    have hc : cntZ low n1 n2 g g3 lb = false := by
      show (eqzB (addL false n1 n2) lb && _ && _ && _) = false; rw [hA]; rfl
    rw [hc]
    exact ⟨N1, y1, Nat.le_trans bd1 (gl _ _ _ _), R1, fun i hi => k1 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 8 i hi rfl rfl) (ow 9 i hi rfl rfl) (ow 10 i hi rfl rfl)⟩
  | true =>
    rw [hA] at R1
    have p0 : y1 (R + 0) = x (R + 0) := k1 _ (nR R 0 6 rfl) (nR R 0 7 rfl) (nR R 0 8 rfl) (nR R 0 9 rfl) (nR R 0 10 rfl)
    have p1 : y1 (R + 1) = x (R + 1) := k1 _ (nR R 1 6 rfl) (nR R 1 7 rfl) (nR R 1 8 rfl) (nR R 1 9 rfl) (nR R 1 10 rfl)
    have p3 : y1 (R + 3) = x (R + 3) := k1 _ (nR R 3 6 rfl) (nR R 3 7 rfl) (nR R 3 8 rfl) (nR R 3 9 rfl) (nR R 3 10 rfl)
    have q11 : y1 (R + 11) = [] := by rw [k1 _ (nR' R 11 6 rfl) (nR' R 11 7 rfl) (nR' R 11 8 rfl) (nR' R 11 9 rfl) (nR' R 11 10 rfl)]; exact z 11 rfl rfl
    have q12 : y1 (R + 12) = [] := by rw [k1 _ (nR' R 12 6 rfl) (nR' R 12 7 rfl) (nR' R 12 8 rfl) (nR' R 12 9 rfl) (nR' R 12 10 rfl)]; exact z 12 rfl rfl
    have q13 : y1 (R + 13) = [] := by rw [k1 _ (nR' R 13 6 rfl) (nR' R 13 7 rfl) (nR' R 13 8 rfl) (nR' R 13 9 rfl) (nR' R 13 10 rfl)]; exact z 13 rfl rfl
    obtain ⟨N2, y2, bd2, R2, t2, u2, k2⟩ := cnt2z_run xs q b1 R c1 c2 c3 c4 c5 c6 b2 Nn he.s2 low n1 g y1
      (p0.trans h0) (p1.trans h1) (p3.trans h3) t1 u1 q11 q12 q13
    cases hB : pwzB low (addL false (addL false low n1) g) with
    | false =>
      rw [hB] at R2
      have hc : cntZ low n1 n2 g g3 lb = false := by
        show (eqzB (addL false n1 n2) lb && pwzB low (addL false (addL false low n1) g) && _ && _) = false; rw [hA, hB]; rfl
      rw [hc]
      refine ⟨N1 + N2, y2, ?_, iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, fun i hi => by rw [k2 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 11 i hi rfl rfl) (ow 12 i hi rfl rfl) (ow 13 i hi rfl rfl), k1 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 8 i hi rfl rfl) (ow 9 i hi rfl rfl) (ow 10 i hi rfl rfl)]⟩
      exact Nat.le_trans (Nat.add_le_add bd1 bd2) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    | true =>
      rw [hB] at R2
      have r2 : y2 (R + 2) = x (R + 2) := by rw [k2 _ (nR R 2 6 rfl) (nR R 2 7 rfl) (nR R 2 11 rfl) (nR R 2 12 rfl) (nR R 2 13 rfl), k1 _ (nR R 2 6 rfl) (nR R 2 7 rfl) (nR R 2 8 rfl) (nR R 2 9 rfl) (nR R 2 10 rfl)]
      have r3 : y2 (R + 3) = x (R + 3) := by rw [k2 _ (nR R 3 6 rfl) (nR R 3 7 rfl) (nR R 3 11 rfl) (nR R 3 12 rfl) (nR R 3 13 rfl), k1 _ (nR R 3 6 rfl) (nR R 3 7 rfl) (nR R 3 8 rfl) (nR R 3 9 rfl) (nR R 3 10 rfl)]
      have r7 : y2 (R + 7) = [] := u2
      have r14 : y2 (R + 14) = [] := by rw [k2 _ (nR' R 14 6 rfl) (nR' R 14 7 rfl) (nR' R 14 11 rfl) (nR' R 14 12 rfl) (nR' R 14 13 rfl), k1 _ (nR' R 14 6 rfl) (nR' R 14 7 rfl) (nR' R 14 8 rfl) (nR' R 14 9 rfl) (nR' R 14 10 rfl)]; exact z 14 rfl rfl
      have r15 : y2 (R + 15) = [] := by rw [k2 _ (nR' R 15 6 rfl) (nR' R 15 7 rfl) (nR' R 15 11 rfl) (nR' R 15 12 rfl) (nR' R 15 13 rfl), k1 _ (nR' R 15 6 rfl) (nR' R 15 7 rfl) (nR' R 15 8 rfl) (nR' R 15 9 rfl) (nR' R 15 10 rfl)]; exact z 15 rfl rfl
      obtain ⟨N3, y3, bd3, R3, u3, k3⟩ := cnt3_run xs q b2 R d1 d2 b3 Nn he.s3 n2 g y2 (r2.trans h2) (r3.trans h3) r7 r14 r15
      cases hC : (allF n2 || allF g) with
      | false =>
        rw [hC] at R3
        have hc : cntZ low n1 n2 g g3 lb = false := by
          show (eqzB (addL false n1 n2) lb && pwzB low (addL false (addL false low n1) g) && (allF n2 || allF g) && _) = false; rw [hA, hB, hC]; rfl
        rw [hc]
        refine ⟨N1 + (N2 + N3), y3, ?_, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 R3), fun i hi => by rw [k3 i (ow 7 i hi rfl rfl) (ow 14 i hi rfl rfl) (ow 15 i hi rfl rfl), k2 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 11 i hi rfl rfl) (ow 12 i hi rfl rfl) (ow 13 i hi rfl rfl), k1 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 8 i hi rfl rfl) (ow 9 i hi rfl rfl) (ow 10 i hi rfl rfl)]⟩
        rw [<- Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add bd1 bd2) bd3) (Nat.le_add_right _ _)
      | true =>
        rw [hC] at R3
        have s0 : y3 (R + 0) = x (R + 0) := by rw [k3 _ (nR R 0 7 rfl) (nR R 0 14 rfl) (nR R 0 15 rfl), k2 _ (nR R 0 6 rfl) (nR R 0 7 rfl) (nR R 0 11 rfl) (nR R 0 12 rfl) (nR R 0 13 rfl), k1 _ (nR R 0 6 rfl) (nR R 0 7 rfl) (nR R 0 8 rfl) (nR R 0 9 rfl) (nR R 0 10 rfl)]
        have s2 : y3 (R + 2) = x (R + 2) := by rw [k3 _ (nR R 2 7 rfl) (nR R 2 14 rfl) (nR R 2 15 rfl), k2 _ (nR R 2 6 rfl) (nR R 2 7 rfl) (nR R 2 11 rfl) (nR R 2 12 rfl) (nR R 2 13 rfl), k1 _ (nR R 2 6 rfl) (nR R 2 7 rfl) (nR R 2 8 rfl) (nR R 2 9 rfl) (nR R 2 10 rfl)]
        have s4 : y3 (R + 4) = x (R + 4) := by rw [k3 _ (nR R 4 7 rfl) (nR R 4 14 rfl) (nR R 4 15 rfl), k2 _ (nR R 4 6 rfl) (nR R 4 7 rfl) (nR R 4 11 rfl) (nR R 4 12 rfl) (nR R 4 13 rfl), k1 _ (nR R 4 6 rfl) (nR R 4 7 rfl) (nR R 4 8 rfl) (nR R 4 9 rfl) (nR R 4 10 rfl)]
        have s6 : y3 (R + 6) = [] := by rw [k3 _ (nR R 6 7 rfl) (nR R 6 14 rfl) (nR R 6 15 rfl)]; exact t2
        have s16 : y3 (R + 16) = [] := by rw [k3 _ (nR' R 16 7 rfl) (nR' R 16 14 rfl) (nR' R 16 15 rfl), k2 _ (nR' R 16 6 rfl) (nR' R 16 7 rfl) (nR' R 16 11 rfl) (nR' R 16 12 rfl) (nR' R 16 13 rfl), k1 _ (nR' R 16 6 rfl) (nR' R 16 7 rfl) (nR' R 16 8 rfl) (nR' R 16 9 rfl) (nR' R 16 10 rfl)]; exact z 16 rfl rfl
        have s17 : y3 (R + 17) = [] := by rw [k3 _ (nR' R 17 7 rfl) (nR' R 17 14 rfl) (nR' R 17 15 rfl), k2 _ (nR' R 17 6 rfl) (nR' R 17 7 rfl) (nR' R 17 11 rfl) (nR' R 17 12 rfl) (nR' R 17 13 rfl), k1 _ (nR' R 17 6 rfl) (nR' R 17 7 rfl) (nR' R 17 8 rfl) (nR' R 17 9 rfl) (nR' R 17 10 rfl)]; exact z 17 rfl rfl
        have s18 : y3 (R + 18) = [] := by rw [k3 _ (nR' R 18 7 rfl) (nR' R 18 14 rfl) (nR' R 18 15 rfl), k2 _ (nR' R 18 6 rfl) (nR' R 18 7 rfl) (nR' R 18 11 rfl) (nR' R 18 12 rfl) (nR' R 18 13 rfl), k1 _ (nR' R 18 6 rfl) (nR' R 18 7 rfl) (nR' R 18 8 rfl) (nR' R 18 9 rfl) (nR' R 18 10 rfl)]; exact z 18 rfl rfl
        obtain ⟨N4, y4, bd4, R4, _, _, k4⟩ := cnt4z_run xs q b3 R e1 e2 e3 e4 Y Nn he.s4 low n2 g3 y3 (s0.trans h0) (s2.trans h2) (s4.trans h4) s6 u3 s16 s17 s18
        have hc : cntZ low n1 n2 g g3 lb = pwzB low (addL false n2 g3) := by
          show (eqzB (addL false n1 n2) lb && pwzB low (addL false (addL false low n1) g) && (allF n2 || allF g) && _) = _; rw [hA, hB, hC]; rfl
        rw [hc]
        refine ⟨N1 + (N2 + (N3 + N4)), y4, ?_, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3 R4)), fun i hi => by rw [k4 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 16 i hi rfl rfl) (ow 17 i hi rfl rfl) (ow 18 i hi rfl rfl), k3 i (ow 7 i hi rfl rfl) (ow 14 i hi rfl rfl) (ow 15 i hi rfl rfl), k2 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 11 i hi rfl rfl) (ow 12 i hi rfl rfl) (ow 13 i hi rfl rfl), k1 i (ow 6 i hi rfl rfl) (ow 7 i hi rfl rfl) (ow 8 i hi rfl rfl) (ow 9 i hi rfl rfl) (ow 10 i hi rfl rfl)]⟩
        have ga : forall (a b c d : Nat), a + (b + (c + d)) = a + b + c + d := fun a b c d => by lib_nat
        rw [ga]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bd1 bd2) bd3) bd4

end Found.Pnp1407

#print axioms Found.Pnp1407.outW'
#print axioms Found.Pnp1407.cntz_run
