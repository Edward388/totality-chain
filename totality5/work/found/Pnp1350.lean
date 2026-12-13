/-
  T330 piece 1350. found/Pnp1350 -- the readout of one simulated register (route (a)-2, step (viii),
  PNP_MAP note 91 progress 48, part (iv)): after the block is simulated, the readout record of
  register r is three binary fields of width w: the skip k into the source list, the count n of source
  cells and the node number of the source. OutAt q o k R r T J e Nn ps reads the fields onto R .. R + 2
  (Pnp1336), reads the source slot through the pointer made from the source number (Pnp1343) and
  checks its format (Pnp1338), turns k into unary (Pnp1323) and skips k cells (Pnp1318), reads the own
  slot of register r through the pointer made from the block number in J = R + 23 (copied first,
  Pnp1294), checks its format, turns n into unary and runs the padded readout check (Pnp1346), then
  clears the rest of the source and the counters of r (Pnp861). out_run: it ends at bsel okO e Nn,
  where okO says both slots are valid and the check passes; when it accepts, R .. R + 11, r and its
  counters are empty, the supplies and J are kept, the record position has moved by 3 w, and every
  other register is as before; the cost in potential form is costO).

  srcO, ownO, okO, costO, OutAt; cnt_len, finO, out_run.
    * srcO, ownO, okO, costO, OutAt; out_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1349
import found.Pnp1348
import found.Pnp1344

namespace Found.Pnp1350

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA app_nil2 CopyAt copy_run)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC SkipCAt skipC_run)
open Found.Pnp1323 (BUAt Dist4 bu_run)
open Found.Pnp1325 (nb)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab lt_be ab_be)
open Found.Pnp1326 (be_lt len_ones1)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1338 (validB decC ValCAt val_run)
open Found.Pnp1339 (fldA lt13 len_rdL below belowG loG rest_le len_encC)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1344 (pB len_fldA lo18 s18)
open Found.Pnp1346 (okCP ChkAtP chkP_run)
open Found.Pnp70 (bsel)

/-- The source slot named in the readout record at pos. -/
def srcO (xs : List (List Bool)) (k pos w W : Nat) (ps : List Bool) : List Bool :=
  rdL xs k (binV (rA ps (fldA xs k pos w 2))) W []

/-- The own slot of the register, from the block number jv. -/
def ownO (xs : List (List Bool)) (k W : Nat) (ps jv : List Bool) : List Bool := rdL xs k (binV (rA ps jv)) W []

/-- The readout passes. -/
def okO (xs : List (List Bool)) (k pos w W : Nat) (ps jv u : List Bool) : Bool :=
  validB (srcO xs k pos w W ps) && validB (ownO xs k W ps jv) &&
    okCP (binV (fldA xs k pos w 1)) (dropC (binV (fldA xs k pos w 0)) (decC (srcO xs k pos w W ps)))
      (decC (ownO xs k W ps jv)) u

/-- The cost of one readout. -/
def costO (w W s jl a n ul m : Nat) : Nat :=
  3 * (21 * w + 3) + pB w W s + (6 * W + 2) + (10 * a + 8 * w + 2) + (3 * a + 1) + (7 * jl + 2) + pB jl W s +
    (6 * W + 2) + (10 * n + 8 * w + 2) + (5 * n + 7 * ul + W + 4) + (W + 1) + (m + ul + 2)

structure OutAt (q : List IIns) (o k R r T J e Nn : Nat) (ps : List Bool) : Prop where
  fl : FldsAt q o k (R + 13) (fun j => R + j) 3
  p0 : PtrAt q (o + 75) k (R + 18) (R + 18) (R + 2) (R + 8) (o + 114 + ps.length) ps
  v0 : ValCAt q (o + 114 + ps.length) (R + 8) (R + 4) (o + 131 + ps.length) Nn
  bk : BUAt q (o + 131 + ps.length) (R + 0) (R + 5) (R + 6) (R + 7) (o + 150 + ps.length)
  sk : SkipCAt q (o + 150 + ps.length) (R + 6) (R + 8) (o + 153 + ps.length)
  cj : CopyAt q (o + 153 + ps.length) J (R + 3) (R + 4) (o + 165 + ps.length)
  p1 : PtrAt q (o + 165 + ps.length) k (R + 18) (R + 18) (R + 3) (R + 9) (o + 204 + ps.length + ps.length) ps
  v1 : ValCAt q (o + 204 + ps.length + ps.length) (R + 9) (R + 4) (o + 221 + ps.length + ps.length) Nn
  bn : BUAt q (o + 221 + ps.length + ps.length) (R + 1) (R + 5) (R + 6) (R + 7) (o + 240 + ps.length + ps.length)
  ck : ChkAtP q (o + 240 + ps.length + ps.length) (R + 6) (R + 8) (R + 9) r (R + 5) (o + 261 + ps.length + ps.length) Nn
  c8 : Found.Pnp861.ClrAt q (o + 261 + ps.length + ps.length) (R + 8) (o + 262 + ps.length + ps.length)
  ca : Found.Pnp861.ClrAt q (o + 262 + ps.length + ps.length) (Ab T r) (o + 263 + ps.length + ps.length)
  cb : Found.Pnp861.ClrAt q (o + 263 + ps.length + ps.length) (Be T r) e

theorem cnt_len (m : Nat) (u A B : List Bool) (h : Cnt m u A B) : A.length + B.length <= m + u.length := by
  obtain ⟨a, b, hA, hB, he, hz⟩ := h
  rw [hA, hB, len_ones1, len_ones1]
  cases hz with
  | inl h0 =>
    rw [h0, Nat.zero_add]
    rw [h0, Nat.add_zero] at he
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right b u.length) (Nat.le_of_eq he)) (Nat.le_add_right m _)
  | inr h0 =>
    rw [h0, Nat.add_zero]
    rw [h0, Nat.zero_add] at he
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left a m) (Nat.le_of_eq he.symm)) (Nat.le_add_left _ m)

theorem finO (a p n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 X C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 C12 Q : Nat)
    (hA : a + p <= X + Q) (h2 : n2 <= C2) (h3 : n3 <= C3) (h4 : n4 <= C4) (h5 : n5 <= C5) (h6 : n6 <= C6)
    (h7 : n7 <= C7) (h8 : n8 <= C8) (h9 : n9 <= C9) (h10 : n10 <= C10) (h11 : n11 <= C11) (h12 : n12 <= C12) :
    a + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + p <=
      X + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10 + C11 + C12 + Q := by
  have e : a + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 + p =
      (a + p) + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + n12 := by lib_nat
  have f : X + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10 + C11 + C12 + Q =
      (X + Q) + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10 + C11 + C12 := by lib_nat
  rw [e, f]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA h2) h3) h4) h5) h6) h7) h8)
    h9) h10) h11) h12

theorem hiN (R c j : Nat) (h : 18 + j < c) : Nat.beq (R + c) (R + 18 + j) = false :=
  nb_gt _ _ (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left h R)

/-- The readout of one simulated register. -/
theorem out_run (xs : List (List Bool)) (q : List IIns) (o k R r T e Nn : Nat) (ps : List Bool)
    (he : OutAt q o k R r T (R + 23) e Nn ps)
    (hr : r < T) (hR : 3 * T + 1 <= R) (w W m : Nat) (l jv u : List Bool) (x : Nat -> List Bool)
    (h0 : x (R + 0) = []) (h1 : x (R + 1) = []) (h2 : x (R + 2) = []) (h3 : x (R + 3) = [])
    (h4 : x (R + 4) = []) (h5 : x (R + 5) = []) (h6 : x (R + 6) = []) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = [])
    (g0 : x (R + 13) = onesL w) (g1 : x (R + 14) = []) (g2 : x (R + 15) = [])
    (g3 : x (R + 16) = l) (g4 : x (R + 17) = []) (gS : x (R + 18) = onesL W)
    (q1 : x (R + 19) = []) (q2 : x (R + 20) = []) (q3 : x (R + 21) = []) (q4 : x (R + 22) = [])
    (hJ : x (R + 23) = jv) (hx : x r = u) (hc : Cnt m u (x (Ab T r)) (x (Be T r))) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= costO w W ps.length jv.length (binV (fldA xs k (binV l) w 0))
        (binV (fldA xs k (binV l) w 1)) u.length m + 6 * ones l /\
      IRuns xs q N o x (bsel (okO xs k (binV l) w W ps jv u) e Nn) y /\
      (okO xs k (binV l) w W ps jv u = true ->
        (forall j, j <= 11 -> y (R + j) = []) /\ y r = [] /\ y (Ab T r) = [] /\ y (Be T r) = [] /\
        binV (y (R + 16)) = binV l + 3 * w /\ y (R + 13) = onesL w /\ y (R + 18) = onesL W /\
        y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 17) = [] /\
        y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 21) = [] /\ y (R + 22) = [] /\ y (R + 23) = jv /\
        forall i, (forall j, j <= 23 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false ->
          Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y i = x i) := by
  have bR' : Be T r < R := be_lt T r R hr hR
  have aR : Ab T r < R := Nat.lt_trans (ab_be T r r hr) bR'
  have rR : r < R := Nat.lt_trans (lt_ab T r r hr) aR
  have L3 : 3 <= 13 := Nat.le_of_ble_eq_true rfl
  -- stage 1: the three fields
  obtain ⟨N1, y1, b1, R1, a0, a1, a2, a3, a4, ad, ak⟩ := flds_run xs q o k (R + 13) (fun j => R + j) w 3 he.fl
    (fun i j hi _ => loG R i j (Nat.lt_of_lt_of_le hi L3))
    (fun i j hij _ => lt13 R i j hij) l x g0 g1 g2 g3 g4
  have k1 : forall c, 3 <= c -> c < 13 -> y1 (R + c) = x (R + c) := fun c h1 h2 =>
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
  -- stage 2: the source slot through its pointer
  obtain ⟨N2, y2, b2, R2, s2, z21, z22, z23, z24, z2P, z2D, k2⟩ := ptr_run xs q (o + 75) k (R + 18) (R + 18) (R + 2) (R + 8)
    (o + 114 + ps.length) ps he.p0 (fun j _ _ => lo18 R 8 j (Nat.le_of_ble_eq_true rfl)) (nb R 18 8 rfl)
    (fun j h _ => s18 R j h) (fun j _ _ => lo18 R 2 j (Nat.le_of_ble_eq_true rfl)) (nb R 2 8 rfl) (nb R 2 18 rfl)
    W (fldA xs k (binV l) w 2) [] y1 ((k1h 18 (Nat.le_refl 18)).trans gS)
    ((k1h 19 (Nat.le_of_ble_eq_true rfl)).trans q1) ((k1h 20 (Nat.le_of_ble_eq_true rfl)).trans q2)
    ((k1h 21 (Nat.le_of_ble_eq_true rfl)).trans q3) ((k1h 22 (Nat.le_of_ble_eq_true rfl)).trans q4) f2
    ((k1 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h8)
  rw [len_fldA] at b2
  have K2 : forall c, c < 18 -> Nat.beq c 2 = false -> Nat.beq c 8 = false -> y2 (R + c) = y1 (R + c) := fun c h c2 c8 =>
    k2 _ (fun j _ _ => lo18 R c j h) (nb R c 8 c8) (nb_lt _ _ (Nat.add_lt_add_left h R)) (nb R c 2 c2)
  have K2lo : forall a, a < R -> y2 a = y1 a := fun a h =>
    k2 _ (fun j _ _ => nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 18) (Nat.le_add_right _ j))))
      (below R a 8 h) (below R a 18 h) (below R a 2 h)
  have K2J : y2 (R + 23) = y1 (R + 23) :=
    k2 _ (fun j _ hj => hiN R 23 j (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 18) (Nat.le_of_ble_eq_true rfl)))
      (nb R 23 8 rfl) (nb R 23 18 rfl) (nb R 23 2 rfl)
  have z2D' : y2 (R + 8) = srcO xs k (binV l) w W ps := z2D
  have y2f : y2 (R + 4) = [] := by
    rw [K2 4 (Nat.le_of_ble_eq_true rfl) rfl rfl, k1 4 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact h4
  -- stage 3: the format of the source slot
  obtain ⟨N3, y3, b3, R3, ok3, k3⟩ := val_run xs q (o + 114 + ps.length) (R + 8) (R + 4) (o + 131 + ps.length) Nn he.v0
    (nb R 8 4 rfl) _ y2 z2D' y2f
  have lS : (srcO xs k (binV l) w W ps).length = W := len_rdL xs k _ W
  rw [lS] at b3
  have k3 : forall i, Nat.beq i (R + 8) = false -> Nat.beq i (R + 4) = false -> y3 i = y2 i := k3
  have y3p : y3 (R + 16) = y1 (R + 16) := by
    rw [k3 _ (nb R 16 8 rfl) (nb R 16 4 rfl)]; exact K2 16 (Nat.le_of_ble_eq_true rfl) rfl rfl
  have B1 : N1 + 6 * ones (y1 (R + 16)) <= 3 * (21 * w + 3) + 6 * ones l := b1
  cases hv0 : validB (srcO xs k (binV l) w W ps) with
  | false =>
    rw [hv0] at R3
    have hO : okO xs k (binV l) w W ps jv u = false := by
      show (validB (srcO xs k (binV l) w W ps) && _ && _) = false; rw [hv0]; rfl
    refine ⟨N1 + N2 + N3, y3, ?_, ?_, fun h => by rw [hO] at h; exact nomatch h⟩
    · rw [y3p]
      exact finO N1 (6 * ones (y1 (R + 16))) N2 N3 0 0 0 0 0 0 0 0 0 _ _ _ _ _ _ _ _ _ _ _ _ _
        B1 b2 b3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
    · rw [hO]; exact iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3
  | true =>
    rw [hv0] at R3
    obtain ⟨y3s, y3t, enc0⟩ := ok3 hv0
    -- registers of R + c for c < 18 other than 2, 4, 8 are as after stage 1
    have K3 : forall c, c < 18 -> Nat.beq c 2 = false -> Nat.beq c 4 = false -> Nat.beq c 8 = false ->
        y3 (R + c) = y1 (R + c) := fun c h c2 c4 c8 => by
      rw [k3 _ (nb R c 8 c8) (nb R c 4 c4)]; exact K2 c h c2 c8
    have F0 : y3 (R + 0) = fldA xs k (binV l) w 0 := (K3 0 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl).trans f0
    have X5 : forall c, 3 <= c -> c < 13 -> Nat.beq c 4 = false -> Nat.beq c 8 = false -> y3 (R + c) = x (R + c) :=
      fun c h1 h2 c4 c8 => by
        have c2 : Nat.beq c 2 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_refl 3) h1)
        rw [K3 c (Nat.lt_trans h2 (Nat.le_of_ble_eq_true rfl)) c2 c4 c8]; exact k1 c h1 h2
    have D4 : Dist4 (R + 0) (R + 5) (R + 6) (R + 7) :=
      ⟨nb R 0 5 rfl, nb R 0 6 rfl, nb R 0 7 rfl, nb R 5 6 rfl, nb R 5 7 rfl, nb R 6 7 rfl⟩
    -- stage 4: k into unary
    obtain ⟨N4, y4, b4, R4, z40, z45, z46, z47, k4⟩ := bu_run xs q (o + 131 + ps.length) (R + 0) (R + 5) (R + 6) (R + 7)
      (o + 150 + ps.length) he.bk D4 _ y3 F0
      ((X5 5 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h5)
      ((X5 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h6)
      ((X5 7 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h7)
    rw [len_fldA] at b4
    have k4' : forall c, Nat.beq c 0 = false -> Nat.beq c 5 = false -> Nat.beq c 6 = false -> Nat.beq c 7 = false ->
        y4 (R + c) = y3 (R + c) := fun c a b d f => k4 _ (nb R c 0 a) (nb R c 5 b) (nb R c 6 d) (nb R c 7 f)
    have y4S : y4 (R + 8) = encC (decC (srcO xs k (binV l) w W ps)) := by rw [k4' 8 rfl rfl rfl rfl, y3s]; exact enc0
    -- stage 5: skip k source cells
    obtain ⟨N5, y5, b5, R5, z56, z58, k5⟩ := skipC_run xs q (o + 150 + ps.length) (R + 6) (R + 8) (o + 153 + ps.length)
      he.sk (nb R 6 8 rfl) _ _ y4 z46 y4S
    have k5' : forall c, Nat.beq c 6 = false -> Nat.beq c 8 = false -> y5 (R + c) = y4 (R + c) :=
      fun c a b => k5 _ (nb R c 6 a) (nb R c 8 b)
    -- stage 6: copy the block number
    have y5J : y5 (R + 23) = jv := by
      rw [k5' 23 rfl rfl, k4' 23 rfl rfl rfl rfl, k3 _ (nb R 23 8 rfl) (nb R 23 4 rfl), K2J,
        k1h 23 (Nat.le_of_ble_eq_true rfl)]; exact hJ
    have y5three : y5 (R + 3) = [] := by
      rw [k5' 3 rfl rfl, k4' 3 rfl rfl rfl rfl]
      exact (X5 3 (Nat.le_refl 3) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h3
    have y5four : y5 (R + 4) = [] := by rw [k5' 4 rfl rfl, k4' 4 rfl rfl rfl rfl]; exact y3t
    obtain ⟨N6, y6, b6, R6, a6, c6, t6, k6⟩ := copy_run xs q (o + 153 + ps.length) (R + 23) (R + 3) (R + 4)
      (o + 165 + ps.length) he.cj (nb R 23 4 rfl) (nb R 3 4 rfl) (nb R 23 3 rfl) (nb R 3 23 rfl) (nb R 4 23 rfl)
      jv [] y5 y5J y5three y5four
    rw [app_nil2] at c6
    have k6' : forall c, Nat.beq c 23 = false -> Nat.beq c 3 = false -> Nat.beq c 4 = false -> y6 (R + c) = y5 (R + c) :=
      fun c a b d => k6 _ (nb R c 23 a) (nb R c 3 b) (nb R c 4 d)
    -- the registers from 18 on after stage 6
    have up6 : forall c, 18 <= c -> c < 23 -> y6 (R + c) = y2 (R + c) := fun c h1 h2 => by
      have n23 : Nat.beq c 23 = false := nb_lt _ _ h2
      have gt : forall d, d < 18 -> Nat.beq c d = false := fun d hd => nb_gt _ _ (Nat.lt_of_lt_of_le hd h1)
      rw [k6' c n23 (gt 3 (Nat.le_of_ble_eq_true rfl)) (gt 4 (Nat.le_of_ble_eq_true rfl)),
        k5' c (gt 6 (Nat.le_of_ble_eq_true rfl)) (gt 8 (Nat.le_of_ble_eq_true rfl)),
        k4' c (gt 0 (Nat.le_of_ble_eq_true rfl)) (gt 5 (Nat.le_of_ble_eq_true rfl)) (gt 6 (Nat.le_of_ble_eq_true rfl))
          (gt 7 (Nat.le_of_ble_eq_true rfl)),
        k3 _ (nb R c 8 (gt 8 (Nat.le_of_ble_eq_true rfl))) (nb R c 4 (gt 4 (Nat.le_of_ble_eq_true rfl)))]
    have y6nine : y6 (R + 9) = [] := by
      rw [k6' 9 rfl rfl rfl, k5' 9 rfl rfl, k4' 9 rfl rfl rfl rfl]
      exact (X5 9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl).trans h9
    -- stage 7: the own slot through the pointer from the block number
    obtain ⟨N7, y7, b7, R7, s7, z71, z72, z73, z74, z7P, z7D, k7⟩ := ptr_run xs q (o + 165 + ps.length) k (R + 18) (R + 18)
      (R + 3) (R + 9) (o + 204 + ps.length + ps.length) ps he.p1 (fun j _ _ => lo18 R 9 j (Nat.le_of_ble_eq_true rfl))
      (nb R 18 9 rfl) (fun j h _ => s18 R j h) (fun j _ _ => lo18 R 3 j (Nat.le_of_ble_eq_true rfl)) (nb R 3 9 rfl)
      (nb R 3 18 rfl) W jv [] y6 ((up6 18 (Nat.le_refl 18) (Nat.le_of_ble_eq_true rfl)).trans s2)
      ((up6 19 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans z21)
      ((up6 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans z22)
      ((up6 21 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans z23)
      ((up6 22 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans z24) c6 y6nine
    have k7' : forall c, c < 18 -> Nat.beq c 3 = false -> Nat.beq c 9 = false -> y7 (R + c) = y6 (R + c) :=
      fun c h a b => k7 _ (fun j _ _ => lo18 R c j h) (nb R c 9 b) (nb_lt _ _ (Nat.add_lt_add_left h R)) (nb R c 3 a)
    have z7D' : y7 (R + 9) = ownO xs k W ps jv := z7D
    have y7four : y7 (R + 4) = [] := by rw [k7' 4 (Nat.le_of_ble_eq_true rfl) rfl rfl]; exact t6
    -- stage 8: the format of the own slot
    obtain ⟨N8, y8, b8, R8, ok8, k8⟩ := val_run xs q (o + 204 + ps.length + ps.length) (R + 9) (R + 4)
      (o + 221 + ps.length + ps.length) Nn he.v1 (nb R 9 4 rfl) _ y7 z7D' y7four
    have lO : (ownO xs k W ps jv).length = W := len_rdL xs k _ W
    rw [lO] at b8
    have k8 : forall i, Nat.beq i (R + 9) = false -> Nat.beq i (R + 4) = false -> y8 i = y7 i := k8
    -- the position after stage 8
    have y8p : y8 (R + 16) = y1 (R + 16) := by
      rw [k8 _ (nb R 16 9 rfl) (nb R 16 4 rfl), k7' 16 (Nat.le_of_ble_eq_true rfl) rfl rfl, k6' 16 rfl rfl rfl,
        k5' 16 rfl rfl, k4' 16 rfl rfl rfl rfl]
      exact y3p
    have B8 : N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + 6 * ones (y8 (R + 16)) <=
        costO w W ps.length jv.length (binV (fldA xs k (binV l) w 0)) (binV (fldA xs k (binV l) w 1)) u.length m +
          6 * ones l := by
      rw [y8p]
      exact finO N1 (6 * ones (y1 (R + 16))) N2 N3 N4 N5 N6 N7 N8 0 0 0 0 _ _ _ _ _ _ _ _ _ _ _ _ _
        B1 b2 b3 b4 (Nat.le_trans b5 (Nat.le_refl _)) b6 b7 b8 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _)
    have RU8 := iruns_seq xs q _ N8 _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _ (iruns_seq xs q _ N6 _ _ _ _ _ _
      (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _
        (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5) R6) R7) R8
    cases hv1 : validB (ownO xs k W ps jv) with
    | false =>
      have hO : okO xs k (binV l) w W ps jv u = false := by
        show (validB (srcO xs k (binV l) w W ps) && validB (ownO xs k W ps jv) && _) = false; rw [hv0, hv1]; rfl
      refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8, y8, B8, ?_, fun h => by rw [hO] at h; exact nomatch h⟩
      rw [hO]; rw [hv1] at RU8; exact RU8
    | true =>
      rw [hv1] at RU8
      obtain ⟨y8s, y8t, enc1⟩ := ok8 hv1
      -- registers R + c with c < 18 other than 4, 9 after stage 8
      have k8' : forall c, c < 18 -> Nat.beq c 3 = false -> Nat.beq c 4 = false -> Nat.beq c 9 = false ->
          y8 (R + c) = y6 (R + c) := fun c h a b d => by
        rw [k8 _ (nb R c 9 d) (nb R c 4 b)]; exact k7' c h a d
      have F1 : y8 (R + 1) = fldA xs k (binV l) w 1 := by
        rw [k8' 1 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, k6' 1 rfl rfl rfl, k5' 1 rfl rfl, k4' 1 rfl rfl rfl rfl,
          K3 1 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl]; exact f1
      have y8five : y8 (R + 5) = [] := by
        rw [k8' 5 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, k6' 5 rfl rfl rfl, k5' 5 rfl rfl]; exact z45
      have y8six : y8 (R + 6) = [] := by rw [k8' 6 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, k6' 6 rfl rfl rfl]; exact z56
      have y8seven : y8 (R + 7) = [] := by
        rw [k8' 7 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, k6' 7 rfl rfl rfl, k5' 7 rfl rfl]; exact z47
      have D4' : Dist4 (R + 1) (R + 5) (R + 6) (R + 7) :=
        ⟨nb R 1 5 rfl, nb R 1 6 rfl, nb R 1 7 rfl, nb R 5 6 rfl, nb R 5 7 rfl, nb R 6 7 rfl⟩
      -- stage 9: n into unary
      obtain ⟨N9, y9, b9, R9, z91, z95, z96, z97, k9⟩ := bu_run xs q (o + 221 + ps.length + ps.length) (R + 1) (R + 5)
        (R + 6) (R + 7) (o + 240 + ps.length + ps.length) he.bn D4' _ y8 F1 y8five y8six y8seven
      rw [len_fldA] at b9
      have k9' : forall c, Nat.beq c 1 = false -> Nat.beq c 5 = false -> Nat.beq c 6 = false -> Nat.beq c 7 = false ->
          y9 (R + c) = y8 (R + c) := fun c a b d f => k9 _ (nb R c 1 a) (nb R c 5 b) (nb R c 6 d) (nb R c 7 f)
      -- stage 10: the padded readout check
      have rlo : forall c, Nat.beq r (R + c) = false := fun c => below R r c rR
      have y9r : y9 r = u := by
        rw [k9 r (rlo 1) (rlo 5) (rlo 6) (rlo 7), k8 r (rlo 9) (rlo 4), k7 r (fun j _ _ => nb_lt _ _
          (Nat.lt_of_lt_of_le rR (Nat.le_trans (Nat.le_add_right R 18) (Nat.le_add_right _ j)))) (rlo 9) (rlo 18) (rlo 3),
          k6 r (rlo 23) (rlo 3) (rlo 4), k5 r (rlo 6) (rlo 8), k4 r (rlo 0) (rlo 5) (rlo 6) (rlo 7), k3 r (rlo 8) (rlo 4),
          K2lo r rR, k1lo r rR]; exact hx
      have y9s1 : y9 (R + 8) = encC (dropC (binV (fldA xs k (binV l) w 0)) (decC (srcO xs k (binV l) w W ps))) := by
        rw [k9' 8 rfl rfl rfl rfl, k8' 8 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, k6' 8 rfl rfl rfl]; exact z58
      have y9s2 : y9 (R + 9) = encC (decC (ownO xs k W ps jv)) := by rw [k9' 9 rfl rfl rfl rfl, y8s]; exact enc1
      obtain ⟨N10, y10, b10, R10, ok10, k10⟩ := chkP_run xs q (o + 240 + ps.length + ps.length) (R + 6) (R + 8) (R + 9) r
        (R + 5) (o + 261 + ps.length + ps.length) Nn he.ck (nb R 8 9 rfl) (nb R 6 8 rfl) (nb R 6 9 rfl) (rlo 5)
        (nb R 5 9 rfl) (rlo 9) (hcd' _ _ (rlo 6)) (nb R 6 5 rfl) (hcd' _ _ (rlo 8)) (nb R 8 5 rfl)
        (binV (fldA xs k (binV l) w 1)) _ _ u y9 z96 y9s1 y9s2 y9r z95
      have lc : 2 * (decC (ownO xs k W ps jv)).length = W := by
        rw [<- len_encC, <- enc1]; exact lO
      rw [lc] at b10
      have hO : okO xs k (binV l) w W ps jv u = okCP (binV (fldA xs k (binV l) w 1))
          (dropC (binV (fldA xs k (binV l) w 0)) (decC (srcO xs k (binV l) w W ps))) (decC (ownO xs k W ps jv)) u := by
        show (validB (srcO xs k (binV l) w W ps) && validB (ownO xs k W ps jv) && _) = _; rw [hv0, hv1]; rfl
      have RU10 := iruns_seq xs q _ N10 _ _ _ _ _ _ (iruns_seq xs q _ N9 _ _ _ _ _ _ RU8 R9) R10
      have B10 : N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + 6 * ones (y8 (R + 16)) <=
          costO w W ps.length jv.length (binV (fldA xs k (binV l) w 0)) (binV (fldA xs k (binV l) w 1)) u.length m +
            6 * ones l := by
        rw [y8p]
        exact finO N1 (6 * ones (y1 (R + 16))) N2 N3 N4 N5 N6 N7 N8 N9 N10 0 0 _ _ _ _ _ _ _ _ _ _ _ _ _
          B1 b2 b3 b4 (Nat.le_trans b5 (Nat.le_refl _)) b6 b7 b8 b9 b10 (Nat.zero_le _) (Nat.zero_le _)
      cases hk : okCP (binV (fldA xs k (binV l) w 1))
          (dropC (binV (fldA xs k (binV l) w 0)) (decC (srcO xs k (binV l) w W ps))) (decC (ownO xs k W ps jv)) u with
      | false =>
        rw [hk] at RU10
        have y10p : y10 (R + 16) = y8 (R + 16) := by
          rw [k10 _ (nb R 16 6 rfl) (nb R 16 8 rfl) (nb R 16 9 rfl) (nb_gt _ _ (Nat.lt_of_lt_of_le rR (Nat.le_add_right R 16)))
            (nb R 16 5 rfl), k9' 16 rfl rfl rfl rfl]
        refine ⟨_, y10, by rw [y10p]; exact B10, by rw [hO, hk]; exact RU10, fun h => by rw [hO, hk] at h; exact nomatch h⟩
      | true =>
        rw [hk] at RU10
        obtain ⟨o6, o8, o9, oR, o5⟩ := ok10 hk
        have rg : forall c, Nat.beq (R + c) r = false := fun c => nb_gt _ _ (Nat.lt_of_lt_of_le rR (Nat.le_add_right R c))
        have k10' : forall c, Nat.beq c 6 = false -> Nat.beq c 8 = false -> Nat.beq c 9 = false -> Nat.beq c 5 = false ->
            y10 (R + c) = y9 (R + c) := fun c a b d f => k10 _ (nb R c 6 a) (nb R c 8 b) (nb R c 9 d) (rg c) (nb R c 5 f)
        -- the low registers other than r are untouched up to stage 10
        have LOW : forall i, i < R -> Nat.beq i r = false -> y10 i = x i := fun i h hr' => by
          rw [k10 i (below R i 6 h) (below R i 8 h) (below R i 9 h) hr' (below R i 5 h),
            k9 i (below R i 1 h) (below R i 5 h) (below R i 6 h) (below R i 7 h), k8 i (below R i 9 h) (below R i 4 h),
            k7 i (fun j _ _ => nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 18) (Nat.le_add_right _ j))))
              (below R i 9 h) (below R i 18 h) (below R i 3 h),
            k6 i (below R i 23 h) (below R i 3 h) (below R i 4 h), k5 i (below R i 6 h) (below R i 8 h),
            k4 i (below R i 0 h) (below R i 5 h) (below R i 6 h) (below R i 7 h), k3 i (below R i 8 h) (below R i 4 h),
            K2lo i h, k1lo i h]
        have abr : Nat.beq (Ab T r) r = false := nb_gt _ _ (lt_ab T r r hr)
        have bbr : Nat.beq (Be T r) r = false := nb_gt _ _ (Nat.lt_trans (lt_ab T r r hr) (ab_be T r r hr))
        have bab : Nat.beq (Be T r) (Ab T r) = false := nb_gt _ _ (ab_be T r r hr)
        have aR8 : Nat.beq (Ab T r) (R + 8) = false := below R _ 8 aR
        have bR8 : Nat.beq (Be T r) (R + 8) = false := below R _ 8 bR'
        -- stage 11: clear the rest of the source
        obtain ⟨y11, R11, z118, k11⟩ := Found.Pnp861.clr_run xs q _ (R + 8) _ he.c8 _ y10 rfl
        obtain ⟨y12, R12, z12a, k12⟩ := Found.Pnp861.clr_run xs q _ (Ab T r) _ he.ca _ y11 rfl
        obtain ⟨y13, R13, z13b, k13⟩ := Found.Pnp861.clr_run xs q _ (Be T r) _ he.cb _ y12 rfl
        have y12b : y12 (Be T r) = x (Be T r) := by rw [k12 _ bab, k11 _ bR8]; exact LOW _ bR' bbr
        have y11a : y11 (Ab T r) = x (Ab T r) := by rw [k11 _ aR8]; exact LOW _ aR abr
        have l8 : (y10 (R + 8)).length <= W := by
          rw [o8]; have t := rest_le (srcO xs k (binV l) w W ps) hv0 (binV (fldA xs k (binV l) w 1))
            (binV (fldA xs k (binV l) w 0)); rw [lS] at t; exact t
        have lab : (y11 (Ab T r)).length + 1 + ((y12 (Be T r)).length + 1) <= m + u.length + 2 := by
          rw [y11a, y12b]
          have t := cnt_len m u _ _ hc
          have e : (x (Ab T r)).length + 1 + ((x (Be T r)).length + 1) = (x (Ab T r)).length + (x (Be T r)).length + 2 :=
            by lib_nat
          rw [e]; exact Nat.add_le_add_right t 2
        have F : forall c, Nat.beq c 8 = false -> y13 (R + c) = y10 (R + c) := fun c h => by
          rw [k13 _ (nb_gt _ _ (Nat.lt_of_lt_of_le bR' (Nat.le_add_right R c))),
            k12 _ (nb_gt _ _ (Nat.lt_of_lt_of_le aR (Nat.le_add_right R c))), k11 _ (nb R c 8 h)]
        have y13p : y13 (R + 16) = y8 (R + 16) := by
          rw [F 16 rfl, k10' 16 rfl rfl rfl rfl, k9' 16 rfl rfl rfl rfl]
        have p13 : forall c, c < 18 -> Nat.beq c 0 = false -> Nat.beq c 2 = false -> Nat.beq c 3 = false ->
            Nat.beq c 4 = false -> Nat.beq c 5 = false -> Nat.beq c 6 = false -> Nat.beq c 7 = false ->
            Nat.beq c 8 = false -> Nat.beq c 9 = false -> Nat.beq c 1 = false -> y13 (R + c) = y1 (R + c) :=
          fun c h c0 c2 c3 c4 c5 c6 c7 c8 c9 c1 => by
            rw [F c c8, k10' c c6 c8 c9 c5, k9' c c1 c5 c6 c7, k8' c h c3 c4 c9, k6' c (nb_lt _ _ (Nat.lt_trans h
              (Nat.le_of_ble_eq_true rfl))) c3 c4, k5' c c6 c8, k4' c c0 c5 c6 c7]
            exact K3 c h c2 c4 c8
        have p7 : forall c, Nat.beq c 1 = false -> Nat.beq c 5 = false -> Nat.beq c 6 = false -> Nat.beq c 7 = false ->
            Nat.beq c 8 = false -> Nat.beq c 9 = false -> Nat.beq c 4 = false -> y13 (R + c) = y7 (R + c) :=
          fun c c1 c5 c6 c7 c8 c9 c4 => by
            rw [F c c8, k10' c c6 c8 c9 c5, k9' c c1 c5 c6 c7, k8 _ (nb R c 9 c9) (nb R c 4 c4)]
        refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + ((y10 (R + 8)).length + 1) +
          ((y11 (Ab T r)).length + 1 + ((y12 (Be T r)).length + 1)), y13, ?_, ?_, fun _ => ?_⟩
        · rw [y13p, y8p]
          exact finO N1 (6 * ones (y1 (R + 16))) N2 N3 N4 N5 N6 N7 N8 N9 N10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            B1 b2 b3 b4 (Nat.le_trans b5 (Nat.le_refl _)) b6 b7 b8 b9 b10 (Nat.add_le_add_right l8 1) lab
        · rw [hO, hk]
          exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ RU10 R11) (iruns_seq xs q _ _ _ _ _ _ _ _ R12 R13)
        · refine ⟨?_, ?_, ?_, z13b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j hj
            match j, hj with
            | 0, _ => rw [F 0 rfl, k10' 0 rfl rfl rfl rfl, k9' 0 rfl rfl rfl rfl, k8' 0 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl,
                k6' 0 rfl rfl rfl, k5' 0 rfl rfl]; exact z40
            | 1, _ => rw [F 1 rfl, k10' 1 rfl rfl rfl rfl]; exact z91
            | 2, _ => rw [F 2 rfl, k10' 2 rfl rfl rfl rfl, k9' 2 rfl rfl rfl rfl, k8' 2 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl,
                k6' 2 rfl rfl rfl, k5' 2 rfl rfl, k4' 2 rfl rfl rfl rfl, k3 _ (nb R 2 8 rfl) (nb R 2 4 rfl)]; exact z2P
            | 3, _ => rw [p7 3 rfl rfl rfl rfl rfl rfl rfl]; exact z7P
            | 4, _ => rw [F 4 rfl, k10' 4 rfl rfl rfl rfl, k9' 4 rfl rfl rfl rfl]; exact y8t
            | 5, _ => rw [F 5 rfl]; exact o5
            | 6, _ => rw [F 6 rfl]; exact o6
            | 7, _ => rw [F 7 rfl, k10' 7 rfl rfl rfl rfl]; exact z97
            | 8, _ => rw [k13 _ (nb_gt _ _ (Nat.lt_of_lt_of_le bR' (Nat.le_add_right R 8))),
                k12 _ (nb_gt _ _ (Nat.lt_of_lt_of_le aR (Nat.le_add_right R 8)))]; exact z118
            | 9, _ => rw [F 9 rfl]; exact o9
            | 10, _ => rw [p13 10 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
                k1 10 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact h10
            | 11, _ => rw [p13 11 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
                k1 11 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact h11
            | j + 12, h => exact absurd h (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 11)
                (Nat.le_add_left 12 j)))
          · rw [k13 r (nb_lt _ _ (Nat.lt_trans (lt_ab T r r hr) (ab_be T r r hr))), k12 r (nb_lt _ _ (lt_ab T r r hr)),
              k11 r (below R r 8 rR)]; exact oR
          · rw [k13 _ (nb_lt _ _ (ab_be T r r hr))]; exact z12a
          · rw [y13p, y8p]; exact a3
          · rw [p13 13 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]; exact a0
          · rw [p7 18 rfl rfl rfl rfl rfl rfl rfl]; exact s7
          · rw [p13 14 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]; exact a1
          · rw [p13 15 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]; exact a2
          · rw [p13 17 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]; exact a4
          · rw [p7 19 rfl rfl rfl rfl rfl rfl rfl]; exact z71
          · rw [p7 20 rfl rfl rfl rfl rfl rfl rfl]; exact z72
          · rw [p7 21 rfl rfl rfl rfl rfl rfl rfl]; exact z73
          · rw [p7 22 rfl rfl rfl rfl rfl rfl rfl]; exact z74
          · rw [p7 23 rfl rfl rfl rfl rfl rfl rfl, k7 _ (fun j _ hj => hiN R 23 j (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 18)
              (Nat.le_of_ble_eq_true rfl))) (nb R 23 9 rfl) (nb R 23 18 rfl) (nb R 23 3 rfl)]; exact a6
          · intro i hI hr' ha hb
            have hI' : forall c, c <= 23 -> Nat.beq i (R + c) = false := hI
            have hG : forall c j, j <= 4 -> c + 4 <= 23 -> Nat.beq i (R + c + j) = false := fun c j hj hc => by
              rw [Nat.add_assoc]; exact hI' (c + j) (Nat.le_trans (Nat.add_le_add_left hj c) hc)
            rw [k13 i hb, k12 i ha, k11 i (hI' 8 (Nat.le_of_ble_eq_true rfl)),
              k10 i (hI' 6 (Nat.le_of_ble_eq_true rfl)) (hI' 8 (Nat.le_of_ble_eq_true rfl)) (hI' 9 (Nat.le_of_ble_eq_true rfl))
                hr' (hI' 5 (Nat.le_of_ble_eq_true rfl)),
              k9 i (hI' 1 (Nat.le_of_ble_eq_true rfl)) (hI' 5 (Nat.le_of_ble_eq_true rfl)) (hI' 6 (Nat.le_of_ble_eq_true rfl))
                (hI' 7 (Nat.le_of_ble_eq_true rfl)),
              k8 i (hI' 9 (Nat.le_of_ble_eq_true rfl)) (hI' 4 (Nat.le_of_ble_eq_true rfl)),
              k7 i (fun j _ hj => hG 18 j hj (Nat.le_of_ble_eq_true rfl)) (hI' 9 (Nat.le_of_ble_eq_true rfl))
                (hI' 18 (Nat.le_of_ble_eq_true rfl)) (hI' 3 (Nat.le_of_ble_eq_true rfl)),
              k6 i (hI' 23 (Nat.le_refl 23)) (hI' 3 (Nat.le_of_ble_eq_true rfl)) (hI' 4 (Nat.le_of_ble_eq_true rfl)),
              k5 i (hI' 6 (Nat.le_of_ble_eq_true rfl)) (hI' 8 (Nat.le_of_ble_eq_true rfl)),
              k4 i (hI' 0 (Nat.zero_le _)) (hI' 5 (Nat.le_of_ble_eq_true rfl)) (hI' 6 (Nat.le_of_ble_eq_true rfl))
                (hI' 7 (Nat.le_of_ble_eq_true rfl)),
              k3 i (hI' 8 (Nat.le_of_ble_eq_true rfl)) (hI' 4 (Nat.le_of_ble_eq_true rfl)),
              k2 i (fun j _ hj => hG 18 j hj (Nat.le_of_ble_eq_true rfl)) (hI' 8 (Nat.le_of_ble_eq_true rfl))
                (hI' 18 (Nat.le_of_ble_eq_true rfl)) (hI' 2 (Nat.le_of_ble_eq_true rfl))]
            exact ak i (fun j hj => hG 13 j hj (Nat.le_of_ble_eq_true rfl))
              (fun j hj => hI' j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_of_ble_eq_true rfl)))

end Found.Pnp1350

#print axioms Found.Pnp1350.cnt_len
#print axioms Found.Pnp1350.finO
#print axioms Found.Pnp1350.hiN
#print axioms Found.Pnp1350.out_run
