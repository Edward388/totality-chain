/-
  T330 piece 1326. found/Pnp1326 -- loading one simulated register with its counters (route (a)-2,
  step (viii), PNP_MAP note 91 progress 45, part (c5): the block simulator of Pnp1305-1306 keeps
  simulated register r < T at checker register r with its counters at Ab T r and Be T r (Cnt). The
  checker's work registers start at R >= 3 T + 1, above all of them (be_lt). LoadAt q o R r T e copies
  the supply of m ones (R + 12) into R + 11 (Pnp1294 CopyAt), loads the window register r from the two
  stored cell lists (Pnp1325 WinAt) and sets its counters from the copy (Pnp1313 CntAt). lreg_run:
  it ends at e with r holding the window register of win_reg, Cnt m (y r) (y (Ab T r)) (y (Be T r)),
  the supply of m ones kept, within (copy) + (load) + (counters) steps, keeping every register outside
  R + 0 .. R + 12, r, Ab T r, Be T r; R + 0 .. R + 7, R + 10 and R + 11 are left empty and R + 8, R + 9
  hold the rest of the two stored lists).

  LoadAt; len_ones1, be_lt, gtR, lreg_run.
    * LoadAt; lreg_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1325
import found.Pnp1313

namespace Found.Pnp1326

open Found.Pnp20 (Cfg upd)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA CopyAt copy_run app_nil2)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1325 (WinAt win_run nb)
open Found.Pnp1313 (CntAt cnt_run Dist5)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab lt_be ab_be)

structure LoadAt (q : List IIns) (o R r T e : Nat) : Prop where
  cp : CopyAt q o (R + 12) (R + 11) (R + 10) (o + 12)
  wn : WinAt q (o + 12) R r (o + 110)
  ct : CntAt q (o + 110) r (R + 10) (R + 11) (Ab T r) (Be T r) e

theorem len_ones1 : forall m : Nat, (onesL m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_ones1 m)

theorem be_lt (T r R : Nat) (hr : r < T) (hR : 3 * T + 1 <= R) : Be T r < R := by
  have e : 3 * T + 1 = T + (T + T + 1) := by lib_nat
  rw [e] at hR
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hr _) hR

/-- Every work register is above r, Ab T r and Be T r. -/
theorem gtR (T r R j : Nat) (hr : r < T) (hR : 3 * T + 1 <= R) :
    Nat.beq (R + j) r = false /\ Nat.beq (R + j) (Ab T r) = false /\ Nat.beq (R + j) (Be T r) = false := by
  have hb : Be T r < R + j := Nat.lt_of_lt_of_le (be_lt T r R hr hR) (Nat.le_add_right R j)
  have ha : Ab T r < R + j := Nat.lt_trans (ab_be T r r hr) hb
  have h0 : r < R + j := Nat.lt_trans (lt_ab T r r hr) ha
  exact ⟨nb_gt _ _ h0, nb_gt _ _ ha, nb_gt _ _ hb⟩

/-- Loading one simulated register with its counters. -/
theorem lreg_run (xs : List (List Bool)) (q : List IIns) (o R r T e : Nat) (he : LoadAt q o R r T e)
    (hr : r < T) (hR : 3 * T + 1 <= R) (m : Nat)
    (k0 n1 k1 n2 : List Bool) (l0 l1 : List (Option Bool)) (x : Nat -> List Bool)
    (h0 : x (R + 0) = k0) (h1 : x (R + 1) = n1) (h2 : x (R + 2) = k1) (h3 : x (R + 3) = n2)
    (h4 : x (R + 4) = []) (h5 : x (R + 5) = []) (h6 : x (R + 6) = []) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = encC l0) (h9 : x (R + 9) = encC l1) (h10 : x (R + 10) = []) (h11 : x (R + 11) = [])
    (h12 : x (R + 12) = onesL m) (hx : x r = []) (hA : x (Ab T r) = []) (hB : x (Be T r) = []) :
    Exists fun N => Exists fun y =>
      N <= (7 * m + 2) + ((10 * binV k0 + 8 * k0.length + 2) + (10 * binV n1 + 8 * n1.length + 2) +
        (3 * binV k0 + 5 * binV n1 + 2) + (10 * binV k1 + 8 * k1.length + 2) + (10 * binV n2 + 8 * n2.length + 2) +
        (3 * binV k1 + 5 * binV n2 + 2)) +
        (9 * (rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) [])).length + 3 * m + 3) /\
      IRuns xs q N o x e y /\
      y r = rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) /\
      Cnt m (y r) (y (Ab T r)) (y (Be T r)) /\ y (R + 12) = onesL m /\
      (forall i, (forall j, j <= 12 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false ->
        Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y i = x i) /\
      (forall j, j <= 7 -> y (R + j) = []) /\ y (R + 8) = encC (dropC (binV n1) (dropC (binV k0) l0)) /\
      y (R + 9) = encC (dropC (binV n2) (dropC (binV k1) l1)) /\ y (R + 10) = [] /\ y (R + 11) = [] := by
  have G : forall j, Nat.beq (R + j) r = false /\ Nat.beq (R + j) (Ab T r) = false /\ Nat.beq (R + j) (Be T r) = false :=
    fun j => gtR T r R j hr hR
  -- copy the supply of m ones into R + 11
  obtain ⟨N1, y1, b1, R1, c1a, c1b, c1t, c1k⟩ := copy_run xs q o (R + 12) (R + 11) (R + 10) (o + 12) he.cp
    (nb R 12 10 rfl) (nb R 11 10 rfl) (nb R 12 11 rfl) (nb R 11 12 rfl) (nb R 10 12 rfl) (onesL m) [] x h12 h11 h10
  have k1a : forall i, Nat.beq i (R + 12) = false -> Nat.beq i (R + 11) = false -> Nat.beq i (R + 10) = false ->
      y1 i = x i := c1k
  have kj : forall j, Nat.ble j 9 = true -> y1 (R + j) = x (R + j) := fun j h =>
    c1k (R + j) (nb R j 12 (bq j 12 h rfl)) (nb R j 11 (bq j 11 h rfl)) (nb R j 10 (bq j 10 h rfl))
  have y1r : y1 r = [] := by
    rw [k1a r (hcd' _ _ (G 12).1) (hcd' _ _ (G 11).1) (hcd' _ _ (G 10).1)]; exact hx
  -- load the window register r
  obtain ⟨N2, y2, b2, R2, w2, k2, e2, e8, e9⟩ := win_run xs q (o + 12) R r (o + 110) he.wn (fun j _ => (G j).1) k0 n1 k1 n2 l0 l1 y1
    ((kj 0 rfl).trans h0) ((kj 1 rfl).trans h1) ((kj 2 rfl).trans h2) ((kj 3 rfl).trans h3)
    ((kj 4 rfl).trans h4) ((kj 5 rfl).trans h5) ((kj 6 rfl).trans h6) ((kj 7 rfl).trans h7)
    ((kj 8 rfl).trans h8) ((kj 9 rfl).trans h9) y1r
  have k2a : forall i, (forall j, j <= 9 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false -> y2 i = y1 i := k2
  have lo9 : forall a, Nat.ble 10 a = true -> forall j, j <= 9 -> Nat.beq (R + a) (R + j) = false :=
    fun a ha j hj => nb R a j (Found.Pnp1305.nb_gt a j (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true ha)))
  have y2_10 : y2 (R + 10) = [] := (k2a _ (lo9 10 rfl) (G 10).1).trans c1t
  have y2_11 : y2 (R + 11) = onesL m := by rw [k2a _ (lo9 11 rfl) (G 11).1, c1b, app_nil2]
  have y2_A : y2 (Ab T r) = [] := by
    rw [k2a _ (fun j _ => hcd' _ _ (G j).2.1) (Found.Pnp1305.nb_gt _ _ (lt_ab T r r hr)),
      k1a _ (hcd' _ _ (G 12).2.1) (hcd' _ _ (G 11).2.1) (hcd' _ _ (G 10).2.1)]; exact hA
  have y2_B : y2 (Be T r) = [] := by
    rw [k2a _ (fun j _ => hcd' _ _ (G j).2.2) (Found.Pnp1305.nb_gt _ _ (lt_be T r r hr)),
      k1a _ (hcd' _ _ (G 12).2.2) (hcd' _ _ (G 11).2.2) (hcd' _ _ (G 10).2.2)]; exact hB
  -- set the counters of r
  have hrA : Nat.beq r (Ab T r) = false := nb_lt _ _ (lt_ab T r r hr)
  have hrB : Nat.beq r (Be T r) = false := nb_lt _ _ (lt_be T r r hr)
  have hAB : Nat.beq (Ab T r) (Be T r) = false := nb_lt _ _ (ab_be T r r hr)
  obtain ⟨N3, y3, b3, R3, y3r, y3t, y3u, y3c, k3⟩ := cnt_run xs q (o + 110) r (R + 10) (R + 11) (Ab T r) (Be T r) e he.ct
    ⟨hcd' _ _ (G 10).1, hcd' _ _ (G 11).1, hrA, hrB, nb R 10 11 rfl, (G 10).2.1, (G 10).2.2, (G 11).2.1, (G 11).2.2, hAB⟩
    m _ y2 w2 y2_10 y2_11 y2_A y2_B
  refine ⟨N1 + N2 + N3, y3, ?_, by rw [Nat.add_assoc]; exact iruns_seq xs q N1 _ _ _ _ _ _ _ R1 (iruns_seq xs q N2 N3 _ _ _ _ _ _ R2 R3),
    y3r, by rw [y3r]; exact y3c, ?_, ?_, ?_, ?_, ?_, y3t, y3u⟩
  · rw [len_ones1] at b1
    exact Nat.add_le_add (Nat.add_le_add b1 b2) b3
  · rw [k3 _ (G 12).1 (nb R 12 10 rfl) (nb R 12 11 rfl) (G 12).2.1 (G 12).2.2,
      k2a _ (lo9 12 rfl) (G 12).1]; exact c1a
  · intro i hi hir hiA hiB
    have f : forall j, j <= 12 -> Nat.beq i (R + j) = false := hi
    rw [k3 i hir (f 10 (Nat.le_of_ble_eq_true rfl)) (f 11 (Nat.le_of_ble_eq_true rfl)) hiA hiB,
      k2a i (fun j hj => f j (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl))) hir,
      k1a i (f 12 (Nat.le_refl 12)) (f 11 (Nat.le_of_ble_eq_true rfl)) (f 10 (Nat.le_of_ble_eq_true rfl))]
  · intro j hj
    rw [k3 _ (G j).1 (nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)) R))
      (nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)) R)) (G j).2.1 (G j).2.2]
    exact e2 j hj
  · rw [k3 _ (G 8).1 (nb R 8 10 rfl) (nb R 8 11 rfl) (G 8).2.1 (G 8).2.2]; exact e8
  · rw [k3 _ (G 9).1 (nb R 9 10 rfl) (nb R 9 11 rfl) (G 9).2.1 (G 9).2.2]; exact e9
where
  bq : forall (j a : Nat), Nat.ble j 9 = true -> Nat.ble 10 a = true -> Nat.beq j a = false :=
    fun j a h1 h2 => Found.Pnp1305.nb_lt j a (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2))

end Found.Pnp1326

#print axioms Found.Pnp1326.len_ones1
#print axioms Found.Pnp1326.be_lt
#print axioms Found.Pnp1326.gtR
#print axioms Found.Pnp1326.lreg_run
