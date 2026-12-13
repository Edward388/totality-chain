/-
  T330 piece 1339. found/Pnp1339 -- loading one simulated register from its witness record (route
  (a)-2, step (viii), PNP_MAP note 91 progress 47, parts (c2) and (c5): the record of register r in a
  block is four binary fields of width w (the skips and counts of the window) followed by two inline
  cell lists of width W (the source lists, as cell codes). RecAt q o k R r T e Nn reads the four
  fields onto R .. R + 3 (Pnp1336), the two lists onto R + 8 and R + 9 (Pnp1337), checks the format of
  both lists (Pnp1338, a bad list leaves to Nn), loads the window register r with its counters
  (Pnp1326) and clears the rests of the two lists (Pnp861), so R .. R + 11 are empty again for the
  next record. The field readers work on R + 13 .. R + 17 with the binary position in R + 16 and the
  width supplies in R + 13 and R + 18. rec_run: it ends at bsel (validB b0 && validB b1) e Nn, where
  b0, b1 are the list fields; when it accepts, r holds the two decodes of the fields (the form of
  load_win, Pnp1328), with its counters, and the position has moved past the record; the cost in
  potential form is a constant times w + W plus the load cost loadB; registers outside
  R .. R + 18, r and its counters are kept).

  RecAt, fldA, loadB; lt13, len_rdL, below, belowG, loG, hiG, fin, len_encC, len_dropC, rest_le, rec_run.
    * RecAt, fldA, loadB; rec_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1338
import found.Pnp861

namespace Found.Pnp1339

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA app_nil2)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1325 (nb)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab lt_be ab_be)
open Found.Pnp1326 (LoadAt lreg_run gtR be_lt)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1337 (FldAtS fldS_run)
open Found.Pnp1338 (validB decC ValCAt val_run)
open Found.Pnp70 (bsel)

structure RecAt (q : List IIns) (o k R r T e Nn : Nat) : Prop where
  fl : FldsAt q o k (R + 13) (fun j => R + j) 4
  l0 : FldAtS q (o + 100) k (R + 18) (R + 13) (R + 8)
  l1 : FldAtS q (o + 125) k (R + 18) (R + 13) (R + 9)
  v0 : ValCAt q (o + 150) (R + 8) (R + 4) (o + 167) Nn
  v1 : ValCAt q (o + 167) (R + 9) (R + 4) (o + 184) Nn
  ld : LoadAt q (o + 184) R r T (o + 310)
  c8 : Found.Pnp861.ClrAt q (o + 310) (R + 8) (o + 311)
  c9 : Found.Pnp861.ClrAt q (o + 311) (R + 9) e

/-- Field j of a record at position pos. -/
def fldA (xs : List (List Bool)) (k pos w j : Nat) : List Bool := rdL xs k (pos + j * w) w []

/-- The cost bound of the window load (Pnp1326). -/
def loadB (k0 n1 k1 n2 : List Bool) (l0 l1 : List (Option Bool)) (m : Nat) : Nat :=
  (7 * m + 2) + ((10 * binV k0 + 8 * k0.length + 2) + (10 * binV n1 + 8 * n1.length + 2) +
    (3 * binV k0 + 5 * binV n1 + 2) + (10 * binV k1 + 8 * k1.length + 2) + (10 * binV n2 + 8 * n2.length + 2) +
    (3 * binV k1 + 5 * binV n2 + 2)) +
    (9 * (rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) [])).length + 3 * m + 3)

theorem lt13 (R a b : Nat) (h : a < b) : Nat.beq (R + a) (R + b) = false := nb_lt _ _ (Nat.add_lt_add_left h R)

theorem len_rdL (xs : List (List Bool)) (k pos w : Nat) : (rdL xs k pos w []).length = w := by
  rw [Found.Pnp1291.rdL_rdS, app_nil2, Found.Pnp1291.len_rdS]

/-- A register below R differs from every work register. -/
theorem below (R a c : Nat) (h : a < R) : Nat.beq a (R + c) = false :=
  nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_add_right R c))

theorem belowG (R a j : Nat) (h : a < R) : Nat.beq a (R + 13 + j) = false :=
  nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 13) (Nat.le_add_right _ j)))

/-- R + c with c < 13 is not a field-reader register. -/
theorem loG (R c j : Nat) (h : c < 13) : Nat.beq (R + c) (R + 13 + j) = false :=
  nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h R) (Nat.le_add_right _ j))

theorem hiG (R j : Nat) (h : j <= 4) : Nat.beq (R + 18) (R + 13 + j) = false :=
  nb_gt _ _ (Nat.lt_of_le_of_lt (Nat.add_le_add_left h (R + 13)) (Nat.lt_succ_self _))

theorem fin (a p n4 n5 n6 X1 X2 W L Q : Nat) (hA : a + p <= X1 + X2 + Q) (h4 : n4 <= 6 * W + 2)
    (h5 : n5 <= 6 * W + 2) (h6 : n6 <= L + 2 * (W + 1)) :
    a + n4 + n5 + n6 + p <= X1 + X2 + 2 * (6 * W + 2) + 2 * (W + 1) + L + Q := by
  have e : a + n4 + n5 + n6 + p = (a + p) + n4 + n5 + n6 := by lib_nat
  have f : X1 + X2 + 2 * (6 * W + 2) + 2 * (W + 1) + L + Q = (X1 + X2 + Q) + (6 * W + 2) + (6 * W + 2) + (L + 2 * (W + 1)) := by
    lib_nat
  rw [e, f]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA h4) h5) h6

theorem len_encC : forall l : List (Option Bool), (encC l).length = 2 * l.length
  | [] => rfl
  | none :: l => by show (encC l).length + 1 + 1 = 2 * (l.length + 1); rw [len_encC l]; lib_nat
  | some _ :: l => by show (encC l).length + 1 + 1 = 2 * (l.length + 1); rw [len_encC l]; lib_nat

theorem len_dropC : forall (n : Nat) (l : List (Option Bool)), (dropC n l).length <= l.length
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, _ :: l => Nat.le_trans (len_dropC n l) (Nat.le_succ _)

/-- The rest of a decoded list is no longer than the stored bits. -/
theorem rest_le (b : List Bool) (hv : validB b = true) (n k : Nat) :
    (encC (dropC n (dropC k (decC b)))).length <= b.length := by
  have e := Found.Pnp1338.enc_dec b hv
  rw [len_encC]
  have t : (encC (decC b)).length = b.length := by rw [e]
  rw [len_encC] at t
  rw [<- t]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans (len_dropC n _) (len_dropC k _))

/-- Loading one simulated register from its witness record. -/
theorem rec_run (xs : List (List Bool)) (q : List IIns) (o k R r T e Nn : Nat) (he : RecAt q o k R r T e Nn)
    (hr : r < T) (hR : 3 * T + 1 <= R) (w W m : Nat) (l : List Bool) (x : Nat -> List Bool)
    (h0 : x (R + 0) = []) (h1 : x (R + 1) = []) (h2 : x (R + 2) = []) (h3 : x (R + 3) = [])
    (h4 : x (R + 4) = []) (h5 : x (R + 5) = []) (h6 : x (R + 6) = []) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = [])
    (h12 : x (R + 12) = onesL m) (g0 : x (R + 13) = onesL w) (g1 : x (R + 14) = []) (g2 : x (R + 15) = [])
    (g3 : x (R + 16) = l) (g4 : x (R + 17) = []) (gS : x (R + 18) = onesL W)
    (hx : x r = []) (hA : x (Ab T r) = []) (hB : x (Be T r) = []) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= 4 * (21 * w + 3) + 2 * (21 * W + 3) + 2 * (6 * W + 2) + 2 * (W + 1) +
        loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
          (decC (rdL xs k (binV l + 4 * w) W [])) (decC (rdL xs k (binV l + 4 * w + W) W [])) m + 6 * ones l /\
      IRuns xs q N o x (bsel (validB (rdL xs k (binV l + 4 * w) W []) && validB (rdL xs k (binV l + 4 * w + W) W []))
        e Nn) y /\
      ((validB (rdL xs k (binV l + 4 * w) W []) && validB (rdL xs k (binV l + 4 * w + W) W [])) = true ->
        y r = rA (decL (binV (fldA xs k (binV l) w 3)) (dropC (binV (fldA xs k (binV l) w 2))
            (decC (rdL xs k (binV l + 4 * w + W) W []))))
          (rA (decL (binV (fldA xs k (binV l) w 1)) (dropC (binV (fldA xs k (binV l) w 0))
            (decC (rdL xs k (binV l + 4 * w) W [])))) []) /\
        Cnt m (y r) (y (Ab T r)) (y (Be T r)) /\ y (R + 12) = onesL m /\
        binV (y (R + 16)) = binV l + 4 * w + W + W /\ y (R + 13) = onesL w /\ y (R + 18) = onesL W /\
        y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 17) = [] /\ (forall j, j <= 11 -> y (R + j) = [])) /\
      forall i, (forall j, j <= 18 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false ->
        Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y i = x i := by
  have bR : Be T r < R := be_lt T r R hr hR
  have aR : Ab T r < R := Nat.lt_trans (ab_be T r r hr) bR
  have rR : r < R := Nat.lt_trans (lt_ab T r r hr) aR
  -- the four binary fields
  obtain ⟨N1, y1, b1, R1, a0, a1, a2, a3, a4, ad, ak⟩ := flds_run xs q o k (R + 13) (fun j => R + j) w 4 he.fl
    (fun i j hi _ => loG R i j (Nat.lt_trans hi (Nat.le_of_ble_eq_true rfl)))
    (fun i j hij _ => lt13 R i j hij) l x g0 g1 g2 g3 g4
  have k1 : forall c, 4 <= c -> c < 13 -> y1 (R + c) = x (R + c) := fun c h1 h2 =>
    ak _ (fun j _ => loG R c j h2) (fun j hj => nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj h1) R))
  have k1S : y1 (R + 18) = onesL W := by
    rw [ak _ (fun j hj => hiG R j hj) (fun j hj => nb_gt _ _ (Nat.add_lt_add_left
      (Nat.lt_trans hj (Nat.le_of_ble_eq_true rfl)) R))]; exact gS
  have k1lo : forall a, a < R -> y1 a = x a := fun a h =>
    ak _ (fun j _ => belowG R a j h) (fun j _ => below R a j h)
  have f0 : y1 (R + 0) = fldA xs k (binV l) w 0 := by rw [ad 0 (Nat.le_of_ble_eq_true rfl), h0]; rfl
  have f1 : y1 (R + 1) = fldA xs k (binV l) w 1 := by rw [ad 1 (Nat.le_of_ble_eq_true rfl), h1]; rfl
  have f2 : y1 (R + 2) = fldA xs k (binV l) w 2 := by rw [ad 2 (Nat.le_of_ble_eq_true rfl), h2]; rfl
  have f3 : y1 (R + 3) = fldA xs k (binV l) w 3 := by rw [ad 3 (Nat.le_of_ble_eq_true rfl), h3]; rfl
  -- the two inline lists
  have l14 : forall j, 1 <= j -> j <= 4 -> j <= 4 := fun _ _ h => h
  obtain ⟨N2, y2, b2, R2, c0, c1, c2, c3, c4, cd, ck, _⟩ := fldS_run xs q (o + 100) k (R + 18) (R + 13) (R + 8) he.l0
    (fun j _ _ => loG R 8 j (Nat.le_of_ble_eq_true rfl)) (nb R 18 8 rfl) (fun j _ hj => hiG R j hj)
    W (y1 (R + 16)) [] y1 k1S a1 a2 rfl a4 ((k1 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h8)
  have k2 : forall c, c < 13 -> Nat.beq c 8 = false -> y2 (R + c) = y1 (R + c) := fun c h hc =>
    ck _ (fun j _ _ => loG R c j h) (nb R c 8 hc) (lt13 R c 18 (Nat.lt_trans h (Nat.le_of_ble_eq_true rfl)))
  have k2lo : forall a, a < R -> y2 a = y1 a := fun a h =>
    ck _ (fun j _ _ => belowG R a j h) (below R a 8 h) (below R a 18 h)
  have k2g0 : y2 (R + 13) = y1 (R + 13) :=
    ck _ (fun j hj _ => nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hj (R + 13))))
      (nb R 13 8 rfl) (nb R 13 18 rfl)
  obtain ⟨N3, y3, b3, R3, d0, d1, d2, d3, d4, dd, dk, _⟩ := fldS_run xs q (o + 125) k (R + 18) (R + 13) (R + 9) he.l1
    (fun j _ _ => loG R 9 j (Nat.le_of_ble_eq_true rfl)) (nb R 18 9 rfl) (fun j _ hj => hiG R j hj)
    W (y2 (R + 16)) [] y2 c0 c1 c2 rfl c4
    ((k2 9 (Nat.le_of_ble_eq_true rfl) rfl).trans ((k1 9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h9))
  have k3 : forall c, c < 13 -> Nat.beq c 9 = false -> y3 (R + c) = y2 (R + c) := fun c h hc =>
    dk _ (fun j _ _ => loG R c j h) (nb R c 9 hc) (lt13 R c 18 (Nat.lt_trans h (Nat.le_of_ble_eq_true rfl)))
  have k3lo : forall a, a < R -> y3 a = y2 a := fun a h =>
    dk _ (fun j _ _ => belowG R a j h) (below R a 9 h) (below R a 18 h)
  have k3g0 : y3 (R + 13) = y2 (R + 13) :=
    dk _ (fun j hj _ => nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hj (R + 13))))
      (nb R 13 9 rfl) (nb R 13 18 rfl)
  -- positions
  have p1 : binV (y1 (R + 16)) = binV l + 4 * w := a3
  have p2 : binV (y2 (R + 16)) = binV l + 4 * w + W := by rw [c3, p1]
  have p3 : binV (y3 (R + 16)) = binV l + 4 * w + W + W := by rw [d3, p2]
  have L0 : y3 (R + 8) = rdL xs k (binV l + 4 * w) W [] := by rw [k3 8 (Nat.le_of_ble_eq_true rfl) rfl, cd, p1]
  have L1 : y3 (R + 9) = rdL xs k (binV l + 4 * w + W) W [] := by rw [dd, p2]
  -- the two format checks
  have y3t : y3 (R + 4) = [] := by
    rw [k3 4 (Nat.le_of_ble_eq_true rfl) rfl, k2 4 (Nat.le_of_ble_eq_true rfl) rfl,
      k1 4 (Nat.le_refl 4) (Nat.le_of_ble_eq_true rfl)]; exact h4
  obtain ⟨N4, y4, b4, R4, ok4, k4⟩ := val_run xs q (o + 150) (R + 8) (R + 4) (o + 167) Nn he.v0 (nb R 8 4 rfl)
    _ y3 L0 y3t
  rw [len_rdL] at b4
  -- the bound up to the lists
  have B3 : N1 + N2 + N3 + 6 * ones (y3 (R + 16)) <= 4 * (21 * w + 3) + 2 * (21 * W + 3) + 6 * ones l := by
    have e : N1 + N2 + N3 + 6 * ones (y3 (R + 16)) + 6 * ones (y1 (R + 16)) + 6 * ones (y2 (R + 16)) =
        (N1 + 6 * ones (y1 (R + 16))) + (N2 + 6 * ones (y2 (R + 16))) + (N3 + 6 * ones (y3 (R + 16))) := by lib_nat
    have f : 4 * (21 * w + 3) + 6 * ones l + (21 * W + 3 + 6 * ones (y1 (R + 16))) + (21 * W + 3 + 6 * ones (y2 (R + 16))) =
        4 * (21 * w + 3) + 2 * (21 * W + 3) + 6 * ones l + 6 * ones (y1 (R + 16)) + 6 * ones (y2 (R + 16)) := by lib_nat
    have t := Nat.add_le_add (Nat.add_le_add b1 b2) b3
    rw [<- e, f] at t
    exact Found.Owf117.cancel_r _ _ _ (Found.Owf117.cancel_r _ _ _ t)
  have k4 : forall i, Nat.beq i (R + 8) = false -> Nat.beq i (R + 4) = false -> y4 i = y3 i := k4
  have y4p : y4 (R + 16) = y3 (R + 16) := k4 _ (nb R 16 8 rfl) (nb R 16 4 rfl)
  cases hv0 : validB (rdL xs k (binV l + 4 * w) W []) with
  | false =>
    rw [hv0] at R4
    refine ⟨N1 + N2 + N3 + N4, y4, ?_, ?_, (fun h => nomatch h), ?_⟩
    · rw [y4p]
      have t := fin (N1 + N2 + N3) (6 * ones (y3 (R + 16))) N4 0 0 (4 * (21 * w + 3)) (2 * (21 * W + 3)) W
        (loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
          (decC (rdL xs k (binV l + 4 * w) W [])) (decC (rdL xs k (binV l + 4 * w + W) W [])) m) (6 * ones l)
        B3 b4 (Nat.zero_le _) (Nat.zero_le _)
      exact t
    · exact iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4
    · intro i hi hir hiA hiB
      have g : forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false := fun j hj => by
        rw [Nat.add_assoc]; exact hi (13 + j) (Nat.le_trans (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))
      rw [k4 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
        dk i (fun j _ hj => g j hj) (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_refl 18)),
        ck i (fun j _ hj => g j hj) (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_refl 18)),
        ak i (fun j hj => g j hj) (fun j hj => hi j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_of_ble_eq_true rfl)))]
  | true =>
    rw [hv0] at R4
    obtain ⟨y4s, y4t, enc0⟩ := ok4 hv0
    have y4s9 : y4 (R + 9) = rdL xs k (binV l + 4 * w + W) W [] := by rw [k4 _ (nb R 9 8 rfl) (nb R 9 4 rfl)]; exact L1
    obtain ⟨N5, y5, b5, R5, ok5, k5⟩ := val_run xs q (o + 167) (R + 9) (R + 4) (o + 184) Nn he.v1 (nb R 9 4 rfl)
      _ y4 y4s9 y4t
    rw [len_rdL] at b5
    have k5 : forall i, Nat.beq i (R + 9) = false -> Nat.beq i (R + 4) = false -> y5 i = y4 i := k5
    have y5p : y5 (R + 16) = y3 (R + 16) := by rw [k5 _ (nb R 16 9 rfl) (nb R 16 4 rfl)]; exact y4p
    cases hv1 : validB (rdL xs k (binV l + 4 * w + W) W []) with
    | false =>
      rw [hv1] at R5
      refine ⟨N1 + N2 + N3 + N4 + N5, y5, ?_, ?_, (fun h => nomatch h), ?_⟩
      · rw [y5p]
        have t := fin (N1 + N2 + N3) (6 * ones (y3 (R + 16))) N4 N5 0 (4 * (21 * w + 3)) (2 * (21 * W + 3)) W
          (loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
            (decC (rdL xs k (binV l + 4 * w) W [])) (decC (rdL xs k (binV l + 4 * w + W) W [])) m) (6 * ones l)
          B3 b4 b5 (Nat.zero_le _)
        have e : N1 + N2 + N3 + N4 + N5 + 6 * ones (y3 (R + 16)) = N1 + N2 + N3 + N4 + N5 + 0 + 6 * ones (y3 (R + 16)) := rfl
        rw [e]; exact t
      · show IRuns xs q _ o x (bsel (true && false) e Nn) y5
        exact iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
          (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5
      · intro i hi hir hiA hiB
        have g : forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false := fun j hj => by
          rw [Nat.add_assoc]; exact hi (13 + j) (Nat.le_trans (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))
        rw [k5 i (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
          k4 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
          dk i (fun j _ hj => g j hj) (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_refl 18)),
          ck i (fun j _ hj => g j hj) (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_refl 18)),
          ak i (fun j hj => g j hj) (fun j hj => hi j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_of_ble_eq_true rfl)))]
    | true =>
      rw [hv1] at R5
      obtain ⟨y5s, y5t, enc1⟩ := ok5 hv1
      -- every register below R + 13 other than the lists, back to x
      have back : forall c, c < 13 -> Nat.beq c 9 = false -> Nat.beq c 8 = false -> Nat.beq c 4 = false ->
          y5 (R + c) = y1 (R + c) := fun c h c9 c8 c4 => by
        rw [k5 _ (nb R c 9 c9) (nb R c 4 c4), k4 _ (nb R c 8 c8) (nb R c 4 c4), k3 c h c9, k2 c h c8]
      have backlo : forall a, a < R -> y5 a = x a := fun a h => by
        rw [k5 _ (below R a 9 h) (below R a 4 h), k4 _ (below R a 8 h) (below R a 4 h), k3lo a h, k2lo a h, k1lo a h]
      have l13 : forall c, c < 13 -> c < 13 := fun _ h => h
      obtain ⟨N6, y6, b6, R6, y6r, y6c, y6u, k6, z07, z8, z9, z10, z11⟩ := lreg_run xs q (o + 184) R r T (o + 310) he.ld hr hR m
        (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
        (decC (rdL xs k (binV l + 4 * w) W [])) (decC (rdL xs k (binV l + 4 * w + W) W [])) y5
        ((back 0 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans f0)
        ((back 1 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans f1)
        ((back 2 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans f2)
        ((back 3 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans f3)
        y5t
        ((back 5 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans ((k1 5 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h5))
        ((back 6 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans ((k1 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h6))
        ((back 7 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans ((k1 7 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h7))
        (by rw [k5 _ (nb R 8 9 rfl) (nb R 8 4 rfl), y4s]; exact enc0)
        (by rw [y5s]; exact enc1)
        ((back 10 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans ((k1 10 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h10))
        ((back 11 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans ((k1 11 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h11))
        ((back 12 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans ((k1 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h12))
        ((backlo r rR).trans hx) ((backlo _ aR).trans hA) ((backlo _ bR).trans hB)
      have k6 : forall i, (forall j, j <= 12 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false ->
          Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y6 i = y5 i := k6
      have hiK : forall c, 13 <= c -> y6 (R + c) = y5 (R + c) := fun c hc =>
        k6 _ (fun j hj => nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj hc) R))
          (nb_gt _ _ (Nat.lt_of_lt_of_le rR (Nat.le_add_right R c)))
          (nb_gt _ _ (Nat.lt_of_lt_of_le aR (Nat.le_add_right R c)))
          (nb_gt _ _ (Nat.lt_of_lt_of_le bR (Nat.le_add_right R c)))
      have up : forall c, 13 <= c -> y5 (R + c) = y3 (R + c) := fun c hc => by
        rw [k5 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))
          (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R)),
          k4 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))
          (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))]
      have y6p : y6 (R + 16) = y3 (R + 16) := by
        rw [hiK 16 (Nat.le_of_ble_eq_true rfl)]; exact up 16 (Nat.le_of_ble_eq_true rfl)
      -- clear the rests of the two lists
      obtain ⟨y7, R7, y7a, y7k⟩ := Found.Pnp861.clr_run xs q (o + 310) (R + 8) (o + 311) he.c8 _ y6 rfl
      obtain ⟨y8, R8, y8a, y8k⟩ := Found.Pnp861.clr_run xs q (o + 311) (R + 9) e he.c9 _ y7 rfl
      have K78 : forall i, Nat.beq i (R + 8) = false -> Nat.beq i (R + 9) = false -> y8 i = y6 i := fun i h8 h9 => by
        rw [y8k i h9]; exact y7k i h8
      have N78 : (y6 (R + 8)).length + 1 + ((y7 (R + 9)).length + 1) <= 2 * (W + 1) := by
        have c8 : (y6 (R + 8)).length <= W := by
          rw [z8]; exact Nat.le_trans (rest_le _ hv0 _ _) (Nat.le_of_eq (len_rdL _ _ _ _))
        have c9 : (y7 (R + 9)).length <= W := by
          rw [y7k _ (nb R 9 8 rfl), z9]; exact Nat.le_trans (rest_le _ hv1 _ _) (Nat.le_of_eq (len_rdL _ _ _ _))
        have e : 2 * (W + 1) = W + 1 + (W + 1) := by lib_nat
        rw [e]; exact Nat.add_le_add (Nat.add_le_add_right c8 1) (Nat.add_le_add_right c9 1)
      have hiK8 : forall c, 13 <= c -> y8 (R + c) = y5 (R + c) := fun c hc => by
        rw [K78 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))
          (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))]
        exact hiK c hc
      have y8p : y8 (R + 16) = y3 (R + 16) := by
        rw [hiK8 16 (Nat.le_of_ble_eq_true rfl)]; exact up 16 (Nat.le_of_ble_eq_true rfl)
      have lo8 : forall a, a < R -> y8 a = y6 a := fun a h => K78 a (below R a 8 h) (below R a 9 h)
      refine ⟨N1 + N2 + N3 + N4 + N5 + (N6 + ((y6 (R + 8)).length + 1 + ((y7 (R + 9)).length + 1))), y8, ?_, ?_,
        fun _ => ⟨by rw [lo8 r rR]; exact y6r, by rw [lo8 r rR, lo8 _ aR, lo8 _ bR]; exact y6c,
          by rw [K78 _ (nb R 12 8 rfl) (nb R 12 9 rfl)]; exact y6u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [y8p]
        exact fin (N1 + N2 + N3) (6 * ones (y3 (R + 16))) N4 N5 _ (4 * (21 * w + 3)) (2 * (21 * W + 3)) W
          (loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
            (decC (rdL xs k (binV l + 4 * w) W [])) (decC (rdL xs k (binV l + 4 * w + W) W [])) m) (6 * ones l)
          B3 b4 b5 (Nat.add_le_add b6 N78)
      · show IRuns xs q _ o x (bsel (true && true) e Nn) y8
        exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
          (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5)
          (iruns_seq xs q N6 _ _ _ _ _ _ _ R6 (iruns_seq xs q _ _ _ _ _ _ _ _ R7 R8))
      · rw [y8p]; exact p3
      · rw [hiK8 13 (Nat.le_refl 13), up 13 (Nat.le_refl 13), k3g0, k2g0]; exact a0
      · rw [hiK8 18 (Nat.le_of_ble_eq_true rfl), up 18 (Nat.le_of_ble_eq_true rfl)]; exact d0
      · rw [hiK8 14 (Nat.le_of_ble_eq_true rfl), up 14 (Nat.le_of_ble_eq_true rfl)]; exact d1
      · rw [hiK8 15 (Nat.le_of_ble_eq_true rfl), up 15 (Nat.le_of_ble_eq_true rfl)]; exact d2
      · rw [hiK8 17 (Nat.le_of_ble_eq_true rfl), up 17 (Nat.le_of_ble_eq_true rfl)]; exact d4
      · intro j hj
        cases Nat.lt_or_ge j 8 with
        | inl h8 =>
          rw [K78 _ (nb_lt _ _ (Nat.add_lt_add_left h8 R))
            (nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_trans h8 (Nat.lt_succ_self 8)) R))]
          exact z07 j (Nat.le_of_lt_succ h8)
        | inr g8 =>
          cases Nat.lt_or_ge j 10 with
          | inr g10 =>
            rw [K78 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) g10) R))
              (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) g10) R))]
            cases Nat.lt_or_ge j 11 with
            | inl h11 =>
              have hj10 : j = 10 := Nat.le_antisymm (Nat.le_of_lt_succ h11) g10
              rw [hj10]; exact z10
            | inr g11 =>
              have hj11 : j = 11 := Nat.le_antisymm hj g11
              rw [hj11]; exact z11
          | inl h10 =>
            cases Nat.lt_or_ge j 9 with
            | inl h9 =>
              have hj8 : j = 8 := Nat.le_antisymm (Nat.le_of_lt_succ h9) g8
              rw [hj8, y8k _ (nb R 8 9 rfl)]; exact y7a
            | inr g9 =>
              have hj9 : j = 9 := Nat.le_antisymm (Nat.le_of_lt_succ h10) g9
              rw [hj9]; exact y8a
      · intro i hi hir hiA hiB
        have g : forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false := fun j hj => by
          rw [Nat.add_assoc]; exact hi (13 + j) (Nat.le_trans (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))
        rw [K78 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 9 (Nat.le_of_ble_eq_true rfl)),
          k6 i (fun j hj => hi j (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl))) hir hiA hiB,
          k5 i (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
          k4 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
          dk i (fun j _ hj => g j hj) (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_refl 18)),
          ck i (fun j _ hj => g j hj) (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_refl 18)),
          ak i (fun j hj => g j hj) (fun j hj => hi j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_of_ble_eq_true rfl)))]

end Found.Pnp1339

#print axioms Found.Pnp1339.lt13
#print axioms Found.Pnp1339.len_rdL
#print axioms Found.Pnp1339.below
#print axioms Found.Pnp1339.belowG
#print axioms Found.Pnp1339.loG
#print axioms Found.Pnp1339.hiG
#print axioms Found.Pnp1339.fin
#print axioms Found.Pnp1339.len_encC
#print axioms Found.Pnp1339.len_dropC
#print axioms Found.Pnp1339.rest_le
#print axioms Found.Pnp1339.rec_run
