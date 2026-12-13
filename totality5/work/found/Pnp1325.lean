/-
  T330 piece 1325. found/Pnp1325 -- loading a window register (route (a)-2, step (viii), PNP_MAP
  note 91 progress 45, part (c5): WinAt q o R d e is 98 instructions on the registers R + 0 .. R + 9 and d:
  four binary to unary conversions (Pnp1323) of the skip and count fields k0, n1, k1, n2 (R + 0 ..
  R + 3, temporaries R + 4, R + 5, counters R + 6, R + 7) and two segment loads (Pnp1324) from the
  stored cell lists in R + 8 and R + 9 onto the window register d. win_run: it ends at e with d holding
  rA (decL n2 (dropC k1 l1)) (rA (decL n1 (dropC k0 l0)) []), the form of Pnp1322 win_reg, within
  10 (k0 + n1 + k1 + n2) + 8 (widths) + 3 k0 + 5 n1 + 3 k1 + 5 n2 + 12 steps, keeping every register
  outside R + 0 .. R + 9 and d; R + 0 .. R + 7 are left empty and R + 8, R + 9 hold the rest of the
  two stored lists).

  WinAt; beq_off, nb, not8, win_run.
    * WinAt; win_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1324

namespace Found.Pnp1325

open Found.Pnp20 (Cfg upd)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1323 (BUAt bu_run)
open Found.Pnp1324 (SegAt seg_run)
open Found.Pnp1289 (hcd')

structure WinAt (q : List IIns) (o R d e : Nat) : Prop where
  b0 : BUAt q o (R + 0) (R + 4) (R + 6) (R + 5) (o + 19)
  b1 : BUAt q (o + 19) (R + 1) (R + 4) (R + 7) (R + 5) (o + 38)
  s0 : SegAt q (o + 38) (R + 6) (R + 7) (R + 8) d (o + 49)
  b2 : BUAt q (o + 49) (R + 2) (R + 4) (R + 6) (R + 5) (o + 68)
  b3 : BUAt q (o + 68) (R + 3) (R + 4) (R + 7) (R + 5) (o + 87)
  s1 : SegAt q (o + 87) (R + 6) (R + 7) (R + 9) d e

theorem beq_off : forall (R i j : Nat), Nat.beq (R + i) (R + j) = Nat.beq i j
  | 0, i, j => by rw [Nat.zero_add, Nat.zero_add]
  | R + 1, i, j => by
    rw [Nat.add_right_comm R 1 i, Nat.add_right_comm R 1 j]
    exact beq_off R i j

theorem nb (R i j : Nat) (h : Nat.beq i j = false) : Nat.beq (R + i) (R + j) = false := (beq_off R i j).trans h

theorem not8 (j : Nat) : Not (j + 8 <= 7) := fun h =>
  Nat.not_succ_le_self 7 (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.le_refl 7) (Nat.le_add_left 7 j))) h)

/-- Loading a window register. -/
theorem win_run (xs : List (List Bool)) (q : List IIns) (o R d e : Nat) (he : WinAt q o R d e)
    (hdR : forall j, j <= 9 -> Nat.beq (R + j) d = false)
    (k0 n1 k1 n2 : List Bool) (l0 l1 : List (Option Bool)) (x : Nat -> List Bool)
    (h0 : x (R + 0) = k0) (h1 : x (R + 1) = n1) (h2 : x (R + 2) = k1) (h3 : x (R + 3) = n2)
    (h4 : x (R + 4) = []) (h5 : x (R + 5) = []) (h6 : x (R + 6) = []) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = encC l0) (h9 : x (R + 9) = encC l1) (h10 : x d = []) :
    Exists fun N => Exists fun y =>
      N <= (10 * binV k0 + 8 * k0.length + 2) + (10 * binV n1 + 8 * n1.length + 2) +
        (3 * binV k0 + 5 * binV n1 + 2) + (10 * binV k1 + 8 * k1.length + 2) + (10 * binV n2 + 8 * n2.length + 2) +
        (3 * binV k1 + 5 * binV n2 + 2) /\
      IRuns xs q N o x e y /\
      y d = rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) /\
      (forall i, (forall j, j <= 9 -> Nat.beq i (R + j) = false) -> Nat.beq i d = false -> y i = x i) /\
      (forall j, j <= 7 -> y (R + j) = []) /\
      y (R + 8) = encC (dropC (binV n1) (dropC (binV k0) l0)) /\ y (R + 9) = encC (dropC (binV n2) (dropC (binV k1) l1)) := by
  have le9 : forall j, Nat.ble j 9 = true -> j <= 9 := fun j h => Nat.le_of_ble_eq_true h
  have dR : forall j, Nat.ble j 9 = true -> Nat.beq d (R + j) = false := fun j h => hcd' _ _ (hdR j (le9 j h))
  -- run 1: k0 to unary in R + 6
  obtain ⟨N1, y1, b1, R1, a1s, a1t, a1u, a1v, a1k⟩ := bu_run xs q o (R + 0) (R + 4) (R + 6) (R + 5) (o + 19) he.b0
    ⟨nb R 0 4 rfl, nb R 0 6 rfl, nb R 0 5 rfl, nb R 4 6 rfl, nb R 4 5 rfl, nb R 6 5 rfl⟩ k0 x h0 h4 h6 h5
  have k1a : forall j, Nat.beq j 0 = false -> Nat.beq j 4 = false -> Nat.beq j 6 = false -> Nat.beq j 5 = false ->
      y1 (R + j) = x (R + j) := fun j a b c d => a1k (R + j) (nb R j 0 a) (nb R j 4 b) (nb R j 6 c) (nb R j 5 d)
  -- run 2: n1 to unary in R + 7
  obtain ⟨N2, y2, b2, R2, a2s, a2t, a2u, a2v, a2k⟩ := bu_run xs q (o + 19) (R + 1) (R + 4) (R + 7) (R + 5) (o + 38) he.b1
    ⟨nb R 1 4 rfl, nb R 1 7 rfl, nb R 1 5 rfl, nb R 4 7 rfl, nb R 4 5 rfl, nb R 7 5 rfl⟩ n1 y1
    ((k1a 1 rfl rfl rfl rfl).trans h1) a1t ((k1a 7 rfl rfl rfl rfl).trans h7) a1v
  have k2a : forall j, Nat.beq j 1 = false -> Nat.beq j 4 = false -> Nat.beq j 7 = false -> Nat.beq j 5 = false ->
      y2 (R + j) = y1 (R + j) := fun j a b c d => a2k (R + j) (nb R j 1 a) (nb R j 4 b) (nb R j 7 c) (nb R j 5 d)
  have d2 : y2 d = [] := by
    rw [a2k d (dR 1 rfl) (dR 4 rfl) (dR 7 rfl) (dR 5 rfl), a1k d (dR 0 rfl) (dR 4 rfl) (dR 6 rfl) (dR 5 rfl)]; exact h10
  -- run 3: segment 0 onto d
  obtain ⟨N3, y3, b3, R3, a3c1, a3c2, a3s, a3d, a3k⟩ := seg_run xs q (o + 38) (R + 6) (R + 7) (R + 8) d (o + 49) he.s0
    ⟨nb R 6 7 rfl, nb R 6 8 rfl, hdR 6 (le9 6 rfl), nb R 7 8 rfl, hdR 7 (le9 7 rfl), hdR 8 (le9 8 rfl)⟩ (binV k0) (binV n1) l0 []
    y2 ((k2a 6 rfl rfl rfl rfl).trans a1u) a2u ((k2a 8 rfl rfl rfl rfl).trans ((k1a 8 rfl rfl rfl rfl).trans h8))
    d2
  have k3a : forall j, Nat.ble j 9 = true -> Nat.beq j 6 = false -> Nat.beq j 7 = false -> Nat.beq j 8 = false ->
      y3 (R + j) = y2 (R + j) := fun j h a b c => a3k (R + j) (nb R j 6 a) (nb R j 7 b) (nb R j 8 c) (hdR j (le9 j h))
  have y3_4 : y3 (R + 4) = [] := (k3a 4 rfl rfl rfl rfl).trans a2t
  have y3_5 : y3 (R + 5) = [] := (k3a 5 rfl rfl rfl rfl).trans a2v
  have y3_2 : y3 (R + 2) = k1 :=
    (k3a 2 rfl rfl rfl rfl).trans ((k2a 2 rfl rfl rfl rfl).trans ((k1a 2 rfl rfl rfl rfl).trans h2))
  have y3_3 : y3 (R + 3) = n2 :=
    (k3a 3 rfl rfl rfl rfl).trans ((k2a 3 rfl rfl rfl rfl).trans ((k1a 3 rfl rfl rfl rfl).trans h3))
  have y3_9 : y3 (R + 9) = encC l1 :=
    (k3a 9 rfl rfl rfl rfl).trans ((k2a 9 rfl rfl rfl rfl).trans ((k1a 9 rfl rfl rfl rfl).trans h9))
  -- run 4: k1 to unary in R + 6
  obtain ⟨N4, y4, b4, R4, a4s, a4t, a4u, a4v, a4k⟩ := bu_run xs q (o + 49) (R + 2) (R + 4) (R + 6) (R + 5) (o + 68) he.b2
    ⟨nb R 2 4 rfl, nb R 2 6 rfl, nb R 2 5 rfl, nb R 4 6 rfl, nb R 4 5 rfl, nb R 6 5 rfl⟩ k1 y3 y3_2 y3_4 a3c1 y3_5
  have k4a : forall j, Nat.beq j 2 = false -> Nat.beq j 4 = false -> Nat.beq j 6 = false -> Nat.beq j 5 = false ->
      y4 (R + j) = y3 (R + j) := fun j a b c d => a4k (R + j) (nb R j 2 a) (nb R j 4 b) (nb R j 6 c) (nb R j 5 d)
  -- run 5: n2 to unary in R + 7
  obtain ⟨N5, y5, b5, R5, a5s, a5t, a5u, a5v, a5k⟩ := bu_run xs q (o + 68) (R + 3) (R + 4) (R + 7) (R + 5) (o + 87) he.b3
    ⟨nb R 3 4 rfl, nb R 3 7 rfl, nb R 3 5 rfl, nb R 4 7 rfl, nb R 4 5 rfl, nb R 7 5 rfl⟩ n2 y4
    ((k4a 3 rfl rfl rfl rfl).trans y3_3) a4t ((k4a 7 rfl rfl rfl rfl).trans a3c2) a4v
  have k5a : forall j, Nat.beq j 3 = false -> Nat.beq j 4 = false -> Nat.beq j 7 = false -> Nat.beq j 5 = false ->
      y5 (R + j) = y4 (R + j) := fun j a b c d => a5k (R + j) (nb R j 3 a) (nb R j 4 b) (nb R j 7 c) (nb R j 5 d)
  have d5 : y5 d = rA (decL (binV n1) (dropC (binV k0) l0)) [] := by
    rw [a5k d (dR 3 rfl) (dR 4 rfl) (dR 7 rfl) (dR 5 rfl), a4k d (dR 2 rfl) (dR 4 rfl) (dR 6 rfl) (dR 5 rfl)]; exact a3d
  -- run 6: segment 1 onto d
  obtain ⟨N6, y6, b6, R6, a6c1, a6c2, a6s, a6d, a6k⟩ := seg_run xs q (o + 87) (R + 6) (R + 7) (R + 9) d e he.s1
    ⟨nb R 6 7 rfl, nb R 6 9 rfl, hdR 6 (le9 6 rfl), nb R 7 9 rfl, hdR 7 (le9 7 rfl), hdR 9 (le9 9 rfl)⟩ (binV k1) (binV n2) l1
    (rA (decL (binV n1) (dropC (binV k0) l0)) [])
    y5 ((k5a 6 rfl rfl rfl rfl).trans a4u) a5u ((k5a 9 rfl rfl rfl rfl).trans ((k4a 9 rfl rfl rfl rfl).trans y3_9))
    d5
  refine ⟨N1 + (N2 + (N3 + (N4 + (N5 + N6)))), y6, ?_,
    iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 _ _ _ _ _ _ _ R2 (iruns_seq xs q N3 _ _ _ _ _ _ _ R3
      (iruns_seq xs q N4 _ _ _ _ _ _ _ R4 (iruns_seq xs q N5 N6 _ _ _ _ _ _ R5 R6)))), a6d, ?_, ?_, ?_, a6s⟩
  · have e : forall (A B C D E F : Nat), A + (B + (C + (D + (E + F)))) = A + B + C + D + E + F := by
      intro A B C D E F; lib_nat
    rw [e]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4) b5) b6
  · intro i hi hid
    have f : forall j, j <= 9 -> Nat.beq i (R + j) = false := hi
    rw [a6k i (f 6 (Nat.le_of_ble_eq_true rfl)) (f 7 (Nat.le_of_ble_eq_true rfl)) (f 9 (Nat.le_of_ble_eq_true rfl)) hid,
      a5k i (f 3 (Nat.le_of_ble_eq_true rfl)) (f 4 (Nat.le_of_ble_eq_true rfl)) (f 7 (Nat.le_of_ble_eq_true rfl))
        (f 5 (Nat.le_of_ble_eq_true rfl)),
      a4k i (f 2 (Nat.le_of_ble_eq_true rfl)) (f 4 (Nat.le_of_ble_eq_true rfl)) (f 6 (Nat.le_of_ble_eq_true rfl))
        (f 5 (Nat.le_of_ble_eq_true rfl)),
      a3k i (f 6 (Nat.le_of_ble_eq_true rfl)) (f 7 (Nat.le_of_ble_eq_true rfl)) (f 8 (Nat.le_of_ble_eq_true rfl)) hid,
      a2k i (f 1 (Nat.le_of_ble_eq_true rfl)) (f 4 (Nat.le_of_ble_eq_true rfl)) (f 7 (Nat.le_of_ble_eq_true rfl))
        (f 5 (Nat.le_of_ble_eq_true rfl)),
      a1k i (f 0 (Nat.zero_le 9)) (f 4 (Nat.le_of_ble_eq_true rfl)) (f 6 (Nat.le_of_ble_eq_true rfl))
        (f 5 (Nat.le_of_ble_eq_true rfl))]

  · have g6 : forall j, Nat.beq j 6 = false -> Nat.beq j 7 = false -> Nat.beq j 9 = false -> j <= 9 ->
        y6 (R + j) = y5 (R + j) := fun j a b c h => a6k (R + j) (nb R j 6 a) (nb R j 7 b) (nb R j 9 c) (hdR j h)
    intro j hj
    match j, hj with
    | 0, _ =>
      rw [g6 0 rfl rfl rfl (le9 0 rfl), k5a 0 rfl rfl rfl rfl, k4a 0 rfl rfl rfl rfl, k3a 0 rfl rfl rfl rfl,
        k2a 0 rfl rfl rfl rfl]; exact a1s
    | 1, _ => rw [g6 1 rfl rfl rfl (le9 1 rfl), k5a 1 rfl rfl rfl rfl, k4a 1 rfl rfl rfl rfl, k3a 1 rfl rfl rfl rfl]; exact a2s
    | 2, _ => rw [g6 2 rfl rfl rfl (le9 2 rfl), k5a 2 rfl rfl rfl rfl]; exact a4s
    | 3, _ => rw [g6 3 rfl rfl rfl (le9 3 rfl)]; exact a5s
    | 4, _ => rw [g6 4 rfl rfl rfl (le9 4 rfl)]; exact a5t
    | 5, _ => rw [g6 5 rfl rfl rfl (le9 5 rfl)]; exact a5v
    | 6, _ => exact a6c1
    | 7, _ => exact a6c2
    | j + 8, h => exact absurd h (Found.Pnp1325.not8 j)
  · rw [a6k (R + 8) (nb R 8 6 rfl) (nb R 8 7 rfl) (nb R 8 9 rfl) (hdR 8 (le9 8 rfl)), k5a 8 rfl rfl rfl rfl,
      k4a 8 rfl rfl rfl rfl]; exact a3s

end Found.Pnp1325

#print axioms Found.Pnp1325.beq_off
#print axioms Found.Pnp1325.nb
#print axioms Found.Pnp1325.not8
#print axioms Found.Pnp1325.win_run
