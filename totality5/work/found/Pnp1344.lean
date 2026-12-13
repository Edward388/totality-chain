/-
  T330 piece 1344. found/Pnp1344 -- loading one simulated register from a record with pointers (route
  (a)-2, step (viii), PNP_MAP note 91 progress 47, part (i)): the record of register r in a block is
  six binary fields of width w: the skips and counts of the window (as in Pnp1339) and two node
  numbers; the pointers to the source lists are those numbers with the constant slot bits ps of the
  register pushed on (Pnp1343). RecAtP q o k R r T e Nn reads the six fields onto
  R .. R + 5 (Pnp1336), reads the two lists through the pointers in R + 4 and R + 5 onto R + 8 and
  R + 9 with a second reader group on R + 19 .. R + 22 (Pnp1343, which clears the pointers), checks
  the format of both lists (Pnp1338), loads the window register r with its counters (Pnp1326) and
  clears the rests of the lists (Pnp861). rec_runP: it ends at bsel (validB L0 && validB L1) e Nn for
  the lists L0, L1 read at the pointers; when it accepts, r holds the two decodes in the form of
  load_win (Pnp1328) with its counters and the record position has moved by 6 w; the cost in
  potential form is a constant times w + W plus the load cost loadB; registers outside R .. R + 22,
  r and its counters are kept).

  RecAtP, lstP, pB; fin2, len_fldA, rec_runP.
    * RecAtP, lstP, pB; rec_runP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1343
import found.Pnp1339

namespace Found.Pnp1344

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA app_nil2)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1325 (nb)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab lt_be ab_be)
open Found.Pnp1326 (LoadAt lreg_run gtR be_lt)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1338 (validB decC ValCAt val_run)
open Found.Pnp1339 (fldA loadB lt13 len_rdL below belowG loG rest_le)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp70 (bsel)

structure RecAtP (q : List IIns) (o k R r T e Nn : Nat) (ps : List Bool) : Prop where
  fl : FldsAt q o k (R + 13) (fun j => R + j) 6
  p0 : PtrAt q (o + 150) k (R + 18) (R + 18) (R + 4) (R + 8) (o + 189 + ps.length) ps
  p1 : PtrAt q (o + 189 + ps.length) k (R + 18) (R + 18) (R + 5) (R + 9) (o + 228 + ps.length + ps.length) ps
  v0 : ValCAt q (o + 228 + ps.length + ps.length) (R + 8) (R + 4) (o + 245 + ps.length + ps.length) Nn
  v1 : ValCAt q (o + 245 + ps.length + ps.length) (R + 9) (R + 4) (o + 262 + ps.length + ps.length) Nn
  ld : LoadAt q (o + 262 + ps.length + ps.length) R r T (o + 388 + ps.length + ps.length)
  c8 : Found.Pnp861.ClrAt q (o + 388 + ps.length + ps.length) (R + 8) (o + 389 + ps.length + ps.length)
  c9 : Found.Pnp861.ClrAt q (o + 389 + ps.length + ps.length) (R + 9) e

/-- The list of width W at the pointer made from field j of a record at position pos and the slot bits ps. -/
def lstP (xs : List (List Bool)) (k pos w W j : Nat) (ps : List Bool) : List Bool :=
  rdL xs k (binV (rA ps (fldA xs k pos w j))) W []

/-- The cost bound of one pointer read with a field of width w and s slot bits. -/
def pB (w W s : Nat) : Nat := 7 * w + 2 + s + (21 * W + 3 + 6 * (w + s)) + (w + s + W + 1) + (w + 1)

theorem fin2 (a p n2 n3 n4 n5 n6 X P W L Q : Nat) (hA : a + p <= X + Q) (h2 : n2 <= P) (h3 : n3 <= P)
    (h4 : n4 <= 6 * W + 2) (h5 : n5 <= 6 * W + 2) (h6 : n6 <= L + 2 * (W + 1)) :
    a + n2 + n3 + n4 + n5 + n6 + p <= X + 2 * P + 2 * (6 * W + 2) + 2 * (W + 1) + L + Q := by
  have e : a + n2 + n3 + n4 + n5 + n6 + p = (a + p) + n2 + n3 + n4 + n5 + n6 := by lib_nat
  have f : X + 2 * P + 2 * (6 * W + 2) + 2 * (W + 1) + L + Q =
      (X + Q) + P + P + (6 * W + 2) + (6 * W + 2) + (L + 2 * (W + 1)) := by lib_nat
  rw [e, f]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA h2) h3) h4) h5) h6

theorem len_fldA (xs : List (List Bool)) (k pos w j : Nat) : (fldA xs k pos w j).length = w := len_rdL xs k _ w

theorem lo18 (R c j : Nat) (h : c < 18) : Nat.beq (R + c) (R + 18 + j) = false :=
  nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h R) (Nat.le_add_right _ j))

theorem s18 (R j : Nat) (h : 1 <= j) : Nat.beq (R + 18) (R + 18 + j) = false :=
  nb_lt _ _ (Nat.add_lt_add_left h (R + 18))

/-- Loading one simulated register from a record with pointers. -/
theorem rec_runP (xs : List (List Bool)) (q : List IIns) (o k R r T e Nn : Nat) (ps : List Bool) (he : RecAtP q o k R r T e Nn ps)
    (hr : r < T) (hR : 3 * T + 1 <= R) (w W m : Nat) (l : List Bool) (x : Nat -> List Bool)
    (h0 : x (R + 0) = []) (h1 : x (R + 1) = []) (h2 : x (R + 2) = []) (h3 : x (R + 3) = [])
    (h4 : x (R + 4) = []) (h5 : x (R + 5) = []) (h6 : x (R + 6) = []) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = [])
    (h12 : x (R + 12) = onesL m) (g0 : x (R + 13) = onesL w) (g1 : x (R + 14) = []) (g2 : x (R + 15) = [])
    (g3 : x (R + 16) = l) (g4 : x (R + 17) = []) (gS : x (R + 18) = onesL W)
    (q1 : x (R + 19) = []) (q2 : x (R + 20) = []) (q3 : x (R + 21) = []) (q4 : x (R + 22) = [])
    (hx : x r = []) (hA : x (Ab T r) = []) (hB : x (Be T r) = []) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= 6 * (21 * w + 3) + 2 * pB w W ps.length + 2 * (6 * W + 2) + 2 * (W + 1) +
        loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
          (decC (lstP xs k (binV l) w W 4 ps)) (decC (lstP xs k (binV l) w W 5 ps)) m + 6 * ones l /\
      IRuns xs q N o x (bsel (validB (lstP xs k (binV l) w W 4 ps) && validB (lstP xs k (binV l) w W 5 ps)) e Nn) y /\
      ((validB (lstP xs k (binV l) w W 4 ps) && validB (lstP xs k (binV l) w W 5 ps)) = true ->
        y r = rA (decL (binV (fldA xs k (binV l) w 3)) (dropC (binV (fldA xs k (binV l) w 2))
            (decC (lstP xs k (binV l) w W 5 ps))))
          (rA (decL (binV (fldA xs k (binV l) w 1)) (dropC (binV (fldA xs k (binV l) w 0))
            (decC (lstP xs k (binV l) w W 4 ps)))) []) /\
        Cnt m (y r) (y (Ab T r)) (y (Be T r)) /\ y (R + 12) = onesL m /\
        binV (y (R + 16)) = binV l + 6 * w /\ y (R + 13) = onesL w /\ y (R + 18) = onesL W /\
        y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 17) = [] /\ (forall j, j <= 11 -> y (R + j) = []) /\
        y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 21) = [] /\ y (R + 22) = []) /\
      forall i, (forall j, j <= 22 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false ->
        Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y i = x i := by
  have bR : Be T r < R := be_lt T r R hr hR
  have aR : Ab T r < R := Nat.lt_trans (ab_be T r r hr) bR
  have rR : r < R := Nat.lt_trans (lt_ab T r r hr) aR
  have L6 : 6 <= 13 := Nat.le_of_ble_eq_true rfl
  -- the six binary fields
  obtain ⟨N1, y1, b1, R1, a0, a1, a2, a3, a4, ad, ak⟩ := flds_run xs q o k (R + 13) (fun j => R + j) w 6 he.fl
    (fun i j hi _ => loG R i j (Nat.lt_of_lt_of_le hi L6))
    (fun i j hij _ => lt13 R i j hij) l x g0 g1 g2 g3 g4
  have k1 : forall c, 6 <= c -> c < 13 -> y1 (R + c) = x (R + c) := fun c h1 h2 =>
    ak _ (fun j _ => loG R c j h2) (fun j hj => nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj h1) R))
  have k1h : forall c, 18 <= c -> y1 (R + c) = x (R + c) := fun c hc =>
    ak _ (fun j hj => nb_gt _ _ (by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self 17) hc)) R))
      (fun j hj => nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_trans hj (Nat.le_of_ble_eq_true rfl)) hc) R))
  have k1lo : forall a, a < R -> y1 a = x a := fun a h =>
    ak _ (fun j _ => belowG R a j h) (fun j _ => below R a j h)
  have f0 : y1 (R + 0) = fldA xs k (binV l) w 0 := by rw [ad 0 (Nat.le_of_ble_eq_true rfl), h0]; rfl
  have f1 : y1 (R + 1) = fldA xs k (binV l) w 1 := by rw [ad 1 (Nat.le_of_ble_eq_true rfl), h1]; rfl
  have f2 : y1 (R + 2) = fldA xs k (binV l) w 2 := by rw [ad 2 (Nat.le_of_ble_eq_true rfl), h2]; rfl
  have f3 : y1 (R + 3) = fldA xs k (binV l) w 3 := by rw [ad 3 (Nat.le_of_ble_eq_true rfl), h3]; rfl
  have f4 : y1 (R + 4) = fldA xs k (binV l) w 4 := by rw [ad 4 (Nat.le_of_ble_eq_true rfl), h4]; rfl
  have f5 : y1 (R + 5) = fldA xs k (binV l) w 5 := by rw [ad 5 (Nat.le_of_ble_eq_true rfl), h5]; rfl
  -- the two lists through their pointers
  have j14 : forall j, 1 <= j -> j <= 4 -> j <= 4 := fun _ _ h => h
  obtain ⟨N2, y2, b2, R2, s2, z21, z22, z23, z24, z2P, z2D, k2⟩ := ptr_run xs q (o + 150) k (R + 18) (R + 18) (R + 4) (R + 8)
    (o + 189 + ps.length) ps he.p0 (fun j _ _ => lo18 R 8 j (Nat.le_of_ble_eq_true rfl)) (nb R 18 8 rfl) (fun j h _ => s18 R j h)
    (fun j _ _ => lo18 R 4 j (Nat.le_of_ble_eq_true rfl)) (nb R 4 8 rfl) (nb R 4 18 rfl)
    W (fldA xs k (binV l) w 4) [] y1 ((k1h 18 (Nat.le_refl 18)).trans gS)
    ((k1h 19 (Nat.le_of_ble_eq_true rfl)).trans q1) ((k1h 20 (Nat.le_of_ble_eq_true rfl)).trans q2)
    ((k1h 21 (Nat.le_of_ble_eq_true rfl)).trans q3) ((k1h 22 (Nat.le_of_ble_eq_true rfl)).trans q4) f4
    ((k1 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h8)
  rw [len_fldA] at b2
  have K2 : forall c, c < 18 -> Nat.beq c 4 = false -> Nat.beq c 8 = false -> y2 (R + c) = y1 (R + c) := fun c h c4 c8 =>
    k2 _ (fun j _ _ => lo18 R c j h) (nb R c 8 c8) (nb_lt _ _ (Nat.add_lt_add_left h R)) (nb R c 4 c4)
  have K2lo : forall a, a < R -> y2 a = y1 a := fun a h =>
    k2 _ (fun j _ _ => nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 18) (Nat.le_add_right _ j)))) (below R a 8 h) (below R a 18 h) (below R a 4 h)
  obtain ⟨N3, y3, b3, R3, s3, z31, z32, z33, z34, z3P, z3D, k3⟩ := ptr_run xs q (o + 189 + ps.length) k (R + 18) (R + 18) (R + 5) (R + 9)
    (o + 228 + ps.length + ps.length) ps he.p1 (fun j _ _ => lo18 R 9 j (Nat.le_of_ble_eq_true rfl)) (nb R 18 9 rfl) (fun j h _ => s18 R j h)
    (fun j _ _ => lo18 R 5 j (Nat.le_of_ble_eq_true rfl)) (nb R 5 9 rfl) (nb R 5 18 rfl)
    W (fldA xs k (binV l) w 5) [] y2 s2 z21 z22 z23 z24
    ((K2 5 (Nat.le_of_ble_eq_true rfl) rfl rfl).trans f5)
    ((K2 9 (Nat.le_of_ble_eq_true rfl) rfl rfl).trans ((k1 9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h9))
  rw [len_fldA] at b3
  have K3 : forall c, c < 18 -> Nat.beq c 5 = false -> Nat.beq c 9 = false -> y3 (R + c) = y2 (R + c) := fun c h c5 c9 =>
    k3 _ (fun j _ _ => lo18 R c j h) (nb R c 9 c9) (nb_lt _ _ (Nat.add_lt_add_left h R)) (nb R c 5 c5)
  have K3lo : forall a, a < R -> y3 a = y2 a := fun a h =>
    k3 _ (fun j _ _ => nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 18) (Nat.le_add_right _ j)))) (below R a 9 h) (below R a 18 h) (below R a 5 h)
  -- registers below R + 13 other than 4, 5, 8, 9 after the pointer reads
  have K23 : forall c, c < 18 -> Nat.beq c 4 = false -> Nat.beq c 5 = false -> Nat.beq c 8 = false ->
      Nat.beq c 9 = false -> y3 (R + c) = y1 (R + c) := fun c h c4 c5 c8 c9 => by
    rw [K3 c h c5 c9, K2 c h c4 c8]
  have L0 : y3 (R + 8) = lstP xs k (binV l) w W 4 ps := by rw [K3 8 (Nat.le_of_ble_eq_true rfl) rfl rfl, z2D]; rfl
  have L1 : y3 (R + 9) = lstP xs k (binV l) w W 5 ps := by rw [z3D]; rfl
  have y3t : y3 (R + 4) = [] := by rw [K3 4 (Nat.le_of_ble_eq_true rfl) rfl rfl]; exact z2P
  have y3p : y3 (R + 16) = y1 (R + 16) := K23 16 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl
  -- the bound up to the lists
  have B1 : N1 + 6 * ones (y3 (R + 16)) <= 6 * (21 * w + 3) + 6 * ones l := by rw [y3p]; exact b1
  -- the two format checks
  obtain ⟨N4, y4, b4, R4, ok4, k4⟩ := val_run xs q (o + 228 + ps.length + ps.length) (R + 8) (R + 4) (o + 245 + ps.length + ps.length) Nn he.v0 (nb R 8 4 rfl)
    _ y3 L0 y3t
  have lw0 : (lstP xs k (binV l) w W 4 ps).length = W := len_rdL xs k _ W
  have lw1 : (lstP xs k (binV l) w W 5 ps).length = W := len_rdL xs k _ W
  rw [lw0] at b4
  have k4 : forall i, Nat.beq i (R + 8) = false -> Nat.beq i (R + 4) = false -> y4 i = y3 i := k4
  have y4p : y4 (R + 16) = y3 (R + 16) := k4 _ (nb R 16 8 rfl) (nb R 16 4 rfl)
  -- the keep clause up to the third stage
  have keep3 : forall i, (forall j, j <= 22 -> Nat.beq i (R + j) = false) -> y3 i = x i := fun i hi => by
    have g : forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false := fun j hj => by
      rw [Nat.add_assoc]; exact hi (13 + j) (Nat.le_trans (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))
    have g' : forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + 18 + j) = false := fun j _ hj => by
      rw [Nat.add_assoc]; exact hi (18 + j) (Nat.add_le_add_left hj 18)
    rw [k3 i g' (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_of_ble_eq_true rfl)) (hi 5 (Nat.le_of_ble_eq_true rfl)),
      k2 i g' (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 18 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
      ak i (fun j hj => g j hj) (fun j hj => hi j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_of_ble_eq_true rfl)))]
  cases hv0 : validB (lstP xs k (binV l) w W 4 ps) with
  | false =>
    rw [hv0] at R4
    refine ⟨N1 + N2 + N3 + N4, y4, ?_, ?_, (fun h => nomatch h), ?_⟩
    · rw [y4p]
      have t := fin2 N1 (6 * ones (y3 (R + 16))) N2 N3 N4 0 0 (6 * (21 * w + 3)) (pB w W ps.length) W
        (loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
          (decC (lstP xs k (binV l) w W 4 ps)) (decC (lstP xs k (binV l) w W 5 ps)) m) (6 * ones l)
        B1 b2 b3 b4 (Nat.zero_le _) (Nat.zero_le _)
      exact t
    · exact iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4
    · intro i hi _ _ _
      rw [k4 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl))]; exact keep3 i hi
  | true =>
    rw [hv0] at R4
    obtain ⟨y4s, y4t, enc0⟩ := ok4 hv0
    have y4s9 : y4 (R + 9) = lstP xs k (binV l) w W 5 ps := by rw [k4 _ (nb R 9 8 rfl) (nb R 9 4 rfl)]; exact L1
    obtain ⟨N5, y5, b5, R5, ok5, k5⟩ := val_run xs q (o + 245 + ps.length + ps.length) (R + 9) (R + 4) (o + 262 + ps.length + ps.length) Nn he.v1 (nb R 9 4 rfl)
      _ y4 y4s9 y4t
    rw [lw1] at b5
    have k5 : forall i, Nat.beq i (R + 9) = false -> Nat.beq i (R + 4) = false -> y5 i = y4 i := k5
    have y5p : y5 (R + 16) = y3 (R + 16) := by rw [k5 _ (nb R 16 9 rfl) (nb R 16 4 rfl)]; exact y4p
    cases hv1 : validB (lstP xs k (binV l) w W 5 ps) with
    | false =>
      rw [hv1] at R5
      refine ⟨N1 + N2 + N3 + N4 + N5, y5, ?_, ?_, (fun h => nomatch h), ?_⟩
      · rw [y5p]
        have t := fin2 N1 (6 * ones (y3 (R + 16))) N2 N3 N4 N5 0 (6 * (21 * w + 3)) (pB w W ps.length) W
          (loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
            (decC (lstP xs k (binV l) w W 4 ps)) (decC (lstP xs k (binV l) w W 5 ps)) m) (6 * ones l)
          B1 b2 b3 b4 b5 (Nat.zero_le _)
        exact t
      · show IRuns xs q _ o x (bsel (true && false) e Nn) y5
        exact iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
          (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5
      · intro i hi _ _ _
        rw [k5 i (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
          k4 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl))]; exact keep3 i hi
    | true =>
      rw [hv1] at R5
      obtain ⟨y5s, y5t, enc1⟩ := ok5 hv1
      have back : forall c, c < 18 -> Nat.beq c 9 = false -> Nat.beq c 8 = false -> Nat.beq c 4 = false ->
          Nat.beq c 5 = false -> y5 (R + c) = y1 (R + c) := fun c h c9 c8 c4 c5 => by
        rw [k5 _ (nb R c 9 c9) (nb R c 4 c4), k4 _ (nb R c 8 c8) (nb R c 4 c4), K23 c h c4 c5 c8 c9]
      have backlo : forall a, a < R -> y5 a = x a := fun a h => by
        rw [k5 _ (below R a 9 h) (below R a 4 h), k4 _ (below R a 8 h) (below R a 4 h), K3lo a h, K2lo a h, k1lo a h]
      have y5five : y5 (R + 5) = [] := by
        rw [k5 _ (nb R 5 9 rfl) (nb R 5 4 rfl), k4 _ (nb R 5 8 rfl) (nb R 5 4 rfl)]; exact z3P
      have bk : forall c, 6 <= c -> c < 13 -> Nat.beq c 8 = false -> Nat.beq c 9 = false -> y5 (R + c) = x (R + c) :=
        fun c h1 h2 c8 c9 => by
          have c4 : Nat.beq c 4 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
          have c5 : Nat.beq c 5 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
          rw [back c (Nat.lt_trans h2 (Nat.le_of_ble_eq_true rfl)) c9 c8 c4 c5]; exact k1 c h1 h2
      obtain ⟨N6, y6, b6, R6, y6r, y6c, y6u, k6, z07, z8, z9, z10, z11⟩ := lreg_run xs q (o + 262 + ps.length + ps.length) R r T (o + 388 + ps.length + ps.length) he.ld hr hR m
        (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
        (decC (lstP xs k (binV l) w W 4 ps)) (decC (lstP xs k (binV l) w W 5 ps)) y5
        ((back 0 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl).trans f0)
        ((back 1 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl).trans f1)
        ((back 2 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl).trans f2)
        ((back 3 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl).trans f3)
        y5t y5five
        ((bk 6 (Nat.le_refl 6) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h6)
        ((bk 7 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h7)
        (by rw [k5 _ (nb R 8 9 rfl) (nb R 8 4 rfl), y4s]; exact enc0)
        (by rw [y5s]; exact enc1)
        ((bk 10 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h10)
        ((bk 11 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h11)
        ((bk 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h12)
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
      -- clear the rests of the two lists
      obtain ⟨y7, R7, y7a, y7k⟩ := Found.Pnp861.clr_run xs q (o + 388 + ps.length + ps.length) (R + 8) (o + 389 + ps.length + ps.length) he.c8 _ y6 rfl
      obtain ⟨y8, R8, y8a, y8k⟩ := Found.Pnp861.clr_run xs q (o + 389 + ps.length + ps.length) (R + 9) e he.c9 _ y7 rfl
      have K78 : forall i, Nat.beq i (R + 8) = false -> Nat.beq i (R + 9) = false -> y8 i = y6 i := fun i h8 h9 => by
        rw [y8k i h9]; exact y7k i h8
      have N78 : (y6 (R + 8)).length + 1 + ((y7 (R + 9)).length + 1) <= 2 * (W + 1) := by
        have c8 : (y6 (R + 8)).length <= W := by
          rw [z8]; exact Nat.le_trans (rest_le _ hv0 _ _) (Nat.le_of_eq lw0)
        have c9 : (y7 (R + 9)).length <= W := by
          rw [y7k _ (nb R 9 8 rfl), z9]; exact Nat.le_trans (rest_le _ hv1 _ _) (Nat.le_of_eq lw1)
        have e : 2 * (W + 1) = W + 1 + (W + 1) := by lib_nat
        rw [e]; exact Nat.add_le_add (Nat.add_le_add_right c8 1) (Nat.add_le_add_right c9 1)
      have hiK8 : forall c, 13 <= c -> y8 (R + c) = y3 (R + c) := fun c hc => by
        rw [K78 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))
          (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R)), hiK c hc]
        exact up c hc
      have y8p : y8 (R + 16) = y3 (R + 16) := hiK8 16 (Nat.le_of_ble_eq_true rfl)
      have lo8 : forall a, a < R -> y8 a = y6 a := fun a h => K78 a (below R a 8 h) (below R a 9 h)
      refine ⟨N1 + N2 + N3 + N4 + N5 + (N6 + ((y6 (R + 8)).length + 1 + ((y7 (R + 9)).length + 1))), y8, ?_, ?_,
        fun _ => ⟨by rw [lo8 r rR]; exact y6r, by rw [lo8 r rR, lo8 _ aR, lo8 _ bR]; exact y6c,
          by rw [K78 _ (nb R 12 8 rfl) (nb R 12 9 rfl)]; exact y6u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [y8p]
        exact fin2 N1 (6 * ones (y3 (R + 16))) N2 N3 N4 N5 _ (6 * (21 * w + 3)) (pB w W ps.length) W
          (loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
            (decC (lstP xs k (binV l) w W 4 ps)) (decC (lstP xs k (binV l) w W 5 ps)) m) (6 * ones l)
          B1 b2 b3 b4 b5 (Nat.add_le_add b6 N78)
      · show IRuns xs q _ o x (bsel (true && true) e Nn) y8
        exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
          (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5)
          (iruns_seq xs q N6 _ _ _ _ _ _ _ R6 (iruns_seq xs q _ _ _ _ _ _ _ _ R7 R8))
      · rw [y8p, y3p]; exact a3
      · rw [hiK8 13 (Nat.le_refl 13), K23 13 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl]; exact a0
      · rw [hiK8 18 (Nat.le_of_ble_eq_true rfl)]; exact s3
      · rw [hiK8 14 (Nat.le_of_ble_eq_true rfl), K23 14 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl]; exact a1
      · rw [hiK8 15 (Nat.le_of_ble_eq_true rfl), K23 15 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl]; exact a2
      · rw [hiK8 17 (Nat.le_of_ble_eq_true rfl), K23 17 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl]; exact a4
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
      · rw [hiK8 19 (Nat.le_of_ble_eq_true rfl)]; exact z31
      · rw [hiK8 20 (Nat.le_of_ble_eq_true rfl)]; exact z32
      · rw [hiK8 21 (Nat.le_of_ble_eq_true rfl)]; exact z33
      · rw [hiK8 22 (Nat.le_of_ble_eq_true rfl)]; exact z34
      · intro i hi hir hiA hiB
        rw [K78 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 9 (Nat.le_of_ble_eq_true rfl)),
          k6 i (fun j hj => hi j (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl))) hir hiA hiB,
          k5 i (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
          k4 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl))]
        exact keep3 i hi

end Found.Pnp1344

#print axioms Found.Pnp1344.fin2
#print axioms Found.Pnp1344.len_fldA
#print axioms Found.Pnp1344.lo18
#print axioms Found.Pnp1344.s18
#print axioms Found.Pnp1344.rec_runP
