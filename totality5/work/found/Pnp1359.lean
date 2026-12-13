/-
  T330 piece 1359. found/Pnp1359 -- loading one simulated register through the claim table (route
  (a)-2, step (viii), PNP_MAP note 91 progress 52, way (b)): Pnp1344 with the two node fields of the
  record removed. The record of register r is four binary fields of width w (the skips and counts of
  the window); the source list of window segment e is read through the claim table (csrc_run,
  Pnp1358): the block number in J = R + 23 is copied onto R + 4 (resp. R + 5), the claim entry at the
  pointer with slot bits psC0 (resp. psC1) is read onto R + 11, its flag is removed, and the claimed
  node number with the slot bits ps of the register is the pointer of the list read onto R + 8
  (resp. R + 9). So the source node of each window segment is the claimed last toucher by
  construction. RecAtC places the gadgets at the labels a1 .. a13. rec_runC: it ends at
  bsel okRC e Nn, where okRC says both claim entries give a field and both lists are valid; when it
  accepts, r holds the two decodes in the form of load_win (Pnp1328) with its counters and the record
  position has moved by 4 w; the cost in potential form is bounded by recCB; registers outside
  R .. R + 22, r and its counters are kept, in particular J).

  optB, lstC, okRC, recCB, RecAtC; fld_le, pB_mono, finC, rec_runC.
    * optB, lstC, okRC, RecAtC; rec_runC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1358
import found.Pnp1344

namespace Found.Pnp1359

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA app_nil2 CopyAt copy_run)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1325 (nb)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt lt_ab lt_be ab_be)
open Found.Pnp1326 (LoadAt lreg_run gtR be_lt)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1338 (validB decC ValCAt val_run)
open Found.Pnp1339 (fldA loadB lt13 len_rdL below belowG loG rest_le)
open Found.Pnp1344 (pB lo18 s18)
open Found.Pnp1354 (allF)
open Found.Pnp1357 (fixC tgtC fldC)
open Found.Pnp1358 (CSrcAt csrc_run)
open Found.Pnp70 (bsel)

/-- Whether an option holds a value. -/
def optB : Option (List Bool) -> Bool
  | some _ => true
  | none => false

/-- The source list of a window segment read through the claim table. -/
def lstC (xs : List (List Bool)) (k W : Nat) (psC ps jv : List Bool) : List Bool :=
  rdL xs k (binV (rA ps (fldC (fixC (rdL xs k (binV (rA psC jv)) W []))))) W []

/-- The load through the claim table passes. -/
def okRC (xs : List (List Bool)) (k W : Nat) (psC0 psC1 ps jv : List Bool) : Bool :=
  optB (fixC (rdL xs k (binV (rA psC0 jv)) W [])) && optB (fixC (rdL xs k (binV (rA psC1 jv)) W [])) &&
    validB (lstC xs k W psC0 ps jv) && validB (lstC xs k W psC1 ps jv)

structure RecAtC (q : List IIns) (o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e Nn : Nat)
    (psC0 psC1 ps : List Bool) : Prop where
  fl : FldsAt q o k (R + 13) (fun j => R + j) 4
  c0 : CopyAt q (o + 25 * 4) (R + 23) (R + 4) (R + 10) a2
  s0 : CSrcAt q a2 k (R + 18) (R + 18) (R + 4) (R + 11) (R + 8) a3 a4 a5 Nn psC0 ps
  c1 : CopyAt q a5 (R + 23) (R + 5) (R + 10) a6
  s1 : CSrcAt q a6 k (R + 18) (R + 18) (R + 5) (R + 11) (R + 9) a7 a8 a9 Nn psC1 ps
  v0 : ValCAt q a9 (R + 8) (R + 4) a10 Nn
  v1 : ValCAt q a10 (R + 9) (R + 4) a11 Nn
  ld : LoadAt q a11 R r T a12
  c8 : Found.Pnp861.ClrAt q a12 (R + 8) a13
  c9 : Found.Pnp861.ClrAt q a13 (R + 9) e

/-- The field a claim entry gives is no longer than the entry. -/
theorem fld_le (L : List Bool) : (fldC (fixC L)).length <= L.length := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons b u =>
    cases b with
    | true => exact Nat.le_succ _
    | false =>
      show (fldC (match allF u with | true => some [] | false => none)).length <= u.length + 1
      cases allF u with
      | true => exact Nat.zero_le _
      | false => exact Nat.zero_le _

theorem pB_mono (w w' W s : Nat) (h : w <= w') : pB w W s <= pB w' W s := by
  have h7 : 7 * w <= 7 * w' := Nat.mul_le_mul_left 7 h
  have h6 : 6 * (w + s) <= 6 * (w' + s) := Nat.mul_le_mul_left 6 (Nat.add_le_add_right h s)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h7 2) s)
    (Nat.add_le_add_left h6 _)) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h s) W) 1))
    (Nat.add_le_add_right h 1)

theorem finC (n1 P X Q n2 C n3 S0 n4 n5 S1 n6 U n7 n8 L V : Nat) (h1 : n1 + P <= X + Q) (h2 : n2 <= C)
    (h3 : n3 <= S0) (h4 : n4 <= C) (h5 : n5 <= S1) (h6 : n6 <= U) (h7 : n7 <= U) (h8 : n8 <= L + V) :
    n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + P <= X + 2 * C + S0 + S1 + 2 * U + V + L + Q := by
  have e : n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + P = (n1 + P) + n2 + n3 + n4 + n5 + n6 + n7 + n8 := by lib_nat
  have f : X + 2 * C + S0 + S1 + 2 * U + V + L + Q = (X + Q) + C + S0 + C + S1 + U + U + (L + V) := by lib_nat
  rw [e, f]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add h1 h2) h3) h4) h5) h6) h7) h8

/-- The cost bound of one load through the claim table. -/
def recCB (xs : List (List Bool)) (k w W m : Nat) (psC0 psC1 ps jv l : List Bool) : Nat :=
  4 * (21 * w + 3) + 2 * (7 * jv.length + 2) + (pB jv.length W psC0.length + (W + 1) + pB W W ps.length) +
    (pB jv.length W psC1.length + (W + 1) + pB W W ps.length) + 2 * (6 * W + 2) + 2 * (W + 1) +
    loadB (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
      (decC (lstC xs k W psC0 ps jv)) (decC (lstC xs k W psC1 ps jv)) m + 6 * ones l

theorem csB (xs : List (List Bool)) (k W : Nat) (psC ps jv : List Bool) (N : Nat)
    (h : N <= Found.Pnp1358.PB psC jv W + ((rdL xs k (binV (rA psC jv)) W []).length + 1) +
      Found.Pnp1358.PB ps (fldC (fixC (rdL xs k (binV (rA psC jv)) W []))) W) :
    N <= pB jv.length W psC.length + (W + 1) + pB W W ps.length := by
  have l1 := len_rdL xs k (binV (rA psC jv)) W
  have l2 : (fldC (fixC (rdL xs k (binV (rA psC jv)) W []))).length <= W := by
    have t := fld_le (rdL xs k (binV (rA psC jv)) W []); rw [l1] at t; exact t
  rw [l1] at h
  exact Nat.le_trans h (Nat.add_le_add_left (pB_mono _ W W ps.length l2) _)

theorem g23 (R j : Nat) (hj : j <= 4) : Nat.beq (R + 23) (R + 18 + j) = false := by
  rw [Nat.add_assoc]
  exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 18) (Nat.lt_succ_self 22)) R)

/-- Loading one simulated register through the claim table. -/
theorem rec_runC (xs : List (List Bool)) (q : List IIns) (o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e Nn : Nat)
    (psC0 psC1 ps : List Bool) (he : RecAtC q o k R r T a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 e Nn psC0 psC1 ps)
    (hr : r < T) (hR : 3 * T + 1 <= R) (w W m : Nat) (l jv : List Bool) (x : Nat -> List Bool)
    (h0 : x (R + 0) = []) (h1 : x (R + 1) = []) (h2 : x (R + 2) = []) (h3 : x (R + 3) = [])
    (h4 : x (R + 4) = []) (h5 : x (R + 5) = []) (h6 : x (R + 6) = []) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = [])
    (h12 : x (R + 12) = onesL m) (g0 : x (R + 13) = onesL w) (g1 : x (R + 14) = []) (g2 : x (R + 15) = [])
    (g3 : x (R + 16) = l) (g4 : x (R + 17) = []) (gS : x (R + 18) = onesL W)
    (q1 : x (R + 19) = []) (q2 : x (R + 20) = []) (q3 : x (R + 21) = []) (q4 : x (R + 22) = [])
    (hJ : x (R + 23) = jv) (hx : x r = []) (hA : x (Ab T r) = []) (hB : x (Be T r) = []) :
    Exists fun N => Exists fun y =>
      N + 6 * ones (y (R + 16)) <= recCB xs k w W m psC0 psC1 ps jv l /\
      IRuns xs q N o x (bsel (okRC xs k W psC0 psC1 ps jv) e Nn) y /\
      (okRC xs k W psC0 psC1 ps jv = true ->
        y r = rA (decL (binV (fldA xs k (binV l) w 3)) (dropC (binV (fldA xs k (binV l) w 2))
            (decC (lstC xs k W psC1 ps jv))))
          (rA (decL (binV (fldA xs k (binV l) w 1)) (dropC (binV (fldA xs k (binV l) w 0))
            (decC (lstC xs k W psC0 ps jv)))) []) /\
        Cnt m (y r) (y (Ab T r)) (y (Be T r)) /\ y (R + 12) = onesL m /\
        binV (y (R + 16)) = binV l + 4 * w /\ y (R + 13) = onesL w /\ y (R + 18) = onesL W /\
        y (R + 14) = [] /\ y (R + 15) = [] /\ y (R + 17) = [] /\ (forall j, j <= 11 -> y (R + j) = []) /\
        y (R + 19) = [] /\ y (R + 20) = [] /\ y (R + 21) = [] /\ y (R + 22) = []) /\
      forall i, (forall j, j <= 22 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false ->
        Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y i = x i := by
  have bR : Be T r < R := be_lt T r R hr hR
  have aR : Ab T r < R := Nat.lt_trans (ab_be T r r hr) bR
  have rR : r < R := Nat.lt_trans (lt_ab T r r hr) aR
  have L4 : 4 <= 13 := Nat.le_of_ble_eq_true rfl
  -- the four binary fields
  obtain ⟨N1, y1, b1, R1, a0, a1, a2', a3', a4', ad, ak⟩ := flds_run xs q o k (R + 13) (fun j => R + j) w 4 he.fl
    (fun i j hi _ => loG R i j (Nat.lt_of_lt_of_le hi L4))
    (fun i j hij _ => lt13 R i j hij) l x g0 g1 g2 g3 g4
  have k1 : forall c, 4 <= c -> c < 13 -> y1 (R + c) = x (R + c) := fun c h1 h2 =>
    ak _ (fun j _ => loG R c j h2) (fun j hj => nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj h1) R))
  have k1h : forall c, 18 <= c -> y1 (R + c) = x (R + c) := fun c hc =>
    ak _ (fun j hj => nb_gt _ _ (by
      rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13)
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self 17) hc)) R))
      (fun j hj => nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_trans hj (Nat.le_of_ble_eq_true rfl)) hc) R))
  have k1lo : forall a, a < R -> y1 a = x a := fun a h =>
    ak _ (fun j _ => belowG R a j h) (fun j _ => below R a j h)
  have fd0 : y1 (R + 0) = fldA xs k (binV l) w 0 := by rw [ad 0 (Nat.le_of_ble_eq_true rfl), h0]; rfl
  have fd1 : y1 (R + 1) = fldA xs k (binV l) w 1 := by rw [ad 1 (Nat.le_of_ble_eq_true rfl), h1]; rfl
  have fd2 : y1 (R + 2) = fldA xs k (binV l) w 2 := by rw [ad 2 (Nat.le_of_ble_eq_true rfl), h2]; rfl
  have fd3 : y1 (R + 3) = fldA xs k (binV l) w 3 := by rw [ad 3 (Nat.le_of_ble_eq_true rfl), h3]; rfl
  have B1 : N1 + 6 * ones (y1 (R + 16)) <= 4 * (21 * w + 3) + 6 * ones l := b1
  -- copy the block number onto R + 4
  obtain ⟨N2, y2, b2, R2, y2J, y24, y210, k2⟩ := copy_run xs q (o + 25 * 4) (R + 23) (R + 4) (R + 10) a2 he.c0
    (nb R 23 10 rfl) (nb R 4 10 rfl) (nb R 23 4 rfl) (nb R 4 23 rfl) (nb R 10 23 rfl) jv []
    y1 ((k1h 23 (Nat.le_of_ble_eq_true rfl)).trans hJ) ((k1 4 (Nat.le_refl 4) (Nat.le_of_ble_eq_true rfl)).trans h4)
    ((k1 10 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans h10)
  rw [app_nil2] at y24
  have K2 : forall c, Nat.beq c 23 = false -> Nat.beq c 4 = false -> Nat.beq c 10 = false -> y2 (R + c) = y1 (R + c) :=
    fun c a b t => k2 _ (nb R c 23 a) (nb R c 4 b) (nb R c 10 t)
  have K2lo : forall a, a < R -> y2 a = y1 a := fun a h => k2 a (below R a 23 h) (below R a 4 h) (below R a 10 h)
  -- the source list of segment 0 through the claim table
  have G18 : forall c, c < 18 -> forall j, 1 <= j -> j <= 4 -> Nat.beq (R + c) (R + 18 + j) = false :=
    fun c h j _ _ => lo18 R c j h
  have hiS : forall j, 1 <= j -> j <= 4 -> Nat.beq (R + 18) (R + 18 + j) = false := fun j h _ => s18 R j h
  have y2S : y2 (R + 18) = onesL W := by rw [K2 18 rfl rfl rfl, k1h 18 (Nat.le_refl 18)]; exact gS
  have y2q : forall c, 19 <= c -> c <= 22 -> y2 (R + c) = x (R + c) := fun c h1 h2 => by
    have c23 : Nat.beq c 23 = false := nb_lt _ _ (Nat.lt_of_le_of_lt h2 (Nat.le_of_ble_eq_true rfl))
    have c4 : Nat.beq c 4 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
    have c10 : Nat.beq c 10 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
    rw [K2 c c23 c4 c10]; exact k1h c (Nat.le_trans (Nat.le_of_ble_eq_true rfl) h1)
  obtain ⟨N3, y3, b3, R3, ok3, k3⟩ := csrc_run xs q a2 k (R + 18) (R + 18) (R + 4) (R + 11) (R + 8) a3 a4 a5 Nn psC0 ps he.s0
    (G18 11 (Nat.le_of_ble_eq_true rfl)) (G18 8 (Nat.le_of_ble_eq_true rfl)) hiS (G18 4 (Nat.le_of_ble_eq_true rfl))
    (nb R 18 11 rfl) (nb R 18 8 rfl) (nb R 4 11 rfl) (nb R 4 18 rfl) (nb R 11 8 rfl) (nb R 4 8 rfl)
    W jv [] y2 y2S
    ((y2q 19 (Nat.le_refl 19) (Nat.le_of_ble_eq_true rfl)).trans q1)
    ((y2q 20 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans q2)
    ((y2q 21 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)).trans q3)
    ((y2q 22 (Nat.le_of_ble_eq_true rfl) (Nat.le_refl 22)).trans q4) y24
    (by rw [K2 11 rfl rfl rfl, k1 11 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact h11)
    (by rw [K2 8 rfl rfl rfl, k1 8 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact h8)
  have b3' := csB xs k W psC0 ps jv N3 b3
  -- what csrc keeps
  have K3 : forall c, c < 18 -> Nat.beq c 4 = false -> Nat.beq c 11 = false -> Nat.beq c 8 = false ->
      y3 (R + c) = y2 (R + c) := fun c h c4 c11 c8 =>
    k3 _ (G18 c h) (nb R c 4 c4) (nb R c 11 c11) (nb R c 8 c8) (nb_lt _ _ (Nat.add_lt_add_left h R))
  have K3lo : forall a, a < R -> y3 a = y2 a := fun a h =>
    k3 a (fun j _ _ => nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 18) (Nat.le_add_right _ j))))
      (below R a 4 h) (below R a 11 h) (below R a 8 h) (below R a 18 h)
  have K3J : y3 (R + 23) = y2 (R + 23) :=
    k3 _ (fun j _ hj => g23 R j hj)
      (nb R 23 4 rfl) (nb R 23 11 rfl) (nb R 23 8 rfl) (nb R 23 18 rfl)
  -- the keep clause up to the third stage
  have keep3 : forall i, (forall j, j <= 22 -> Nat.beq i (R + j) = false) -> y3 i = x i := fun i hi => by
    have g : forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false := fun j hj => by
      rw [Nat.add_assoc]; exact hi (13 + j) (Nat.le_trans (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))
    have g' : forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + 18 + j) = false := fun j _ hj => by
      rw [Nat.add_assoc]; exact hi (18 + j) (Nat.add_le_add_left hj 18)
    cases h23 : Nat.beq i (R + 23) with
    | false =>
      rw [k3 i g' (hi 4 (Nat.le_of_ble_eq_true rfl)) (hi 11 (Nat.le_of_ble_eq_true rfl)) (hi 8 (Nat.le_of_ble_eq_true rfl))
          (hi 18 (Nat.le_of_ble_eq_true rfl)),
        k2 i h23 (hi 4 (Nat.le_of_ble_eq_true rfl)) (hi 10 (Nat.le_of_ble_eq_true rfl)),
        ak i g (fun j hj => hi j (Nat.le_trans (Nat.le_of_lt hj) (Nat.le_of_ble_eq_true rfl)))]
    | true => rw [Nat.eq_of_beq_eq_true h23, K3J, y2J, hJ]
  have y316 : y3 (R + 16) = y1 (R + 16) := by rw [K3 16 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, K2 16 rfl rfl rfl]
  cases hf0 : fixC (rdL xs k (binV (rA psC0 jv)) W []) with
  | none =>
    rw [hf0] at R3
    have eo : okRC xs k W psC0 psC1 ps jv = false := by unfold okRC; rw [hf0]; rfl
    refine ⟨N1 + N2 + N3 + 0 + 0 + 0 + 0 + 0, y3, ?_, ?_, ?_, ?_⟩
    · rw [y316]
      exact finC N1 _ _ _ N2 _ N3 _ 0 0 _ 0 _ 0 0 _ _ B1 b2 b3' (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _)
    · rw [eo]; exact iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3
    · intro h; rw [eo] at h; exact nomatch h
    · intro i hi _ _ _; exact keep3 i hi
  | some f0 =>
    rw [hf0] at R3
    obtain ⟨d2, dD, dP, s3, w1, w2, w3, w4⟩ := ok3 f0 hf0
    have Lst0 : lstC xs k W psC0 ps jv = rdL xs k (binV (rA ps f0)) W [] := by unfold lstC; rw [hf0]; rfl
    -- copy the block number onto R + 5
    have y3J : y3 (R + 23) = jv := K3J.trans y2J
    obtain ⟨N4, y4, b4, R4, y4J, y45, y410, k4⟩ := copy_run xs q a5 (R + 23) (R + 5) (R + 10) a6 he.c1
      (nb R 23 10 rfl) (nb R 5 10 rfl) (nb R 23 5 rfl) (nb R 5 23 rfl) (nb R 10 23 rfl) jv []
      y3 y3J (by rw [K3 5 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, K2 5 rfl rfl rfl,
        k1 5 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact h5)
      (by rw [K3 10 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl]; exact y210)
    rw [app_nil2] at y45
    have K4 : forall c, Nat.beq c 23 = false -> Nat.beq c 5 = false -> Nat.beq c 10 = false -> y4 (R + c) = y3 (R + c) :=
      fun c a b t => k4 _ (nb R c 23 a) (nb R c 5 b) (nb R c 10 t)
    have K4lo : forall a, a < R -> y4 a = y3 a := fun a h => k4 a (below R a 23 h) (below R a 5 h) (below R a 10 h)
    -- the source list of segment 1 through the claim table
    have y4S : y4 (R + 18) = onesL W := by rw [K4 18 rfl rfl rfl]; exact s3
    obtain ⟨N5, y5, b5, R5, ok5, k5⟩ := csrc_run xs q a6 k (R + 18) (R + 18) (R + 5) (R + 11) (R + 9) a7 a8 a9 Nn psC1 ps he.s1
      (G18 11 (Nat.le_of_ble_eq_true rfl)) (G18 9 (Nat.le_of_ble_eq_true rfl)) hiS (G18 5 (Nat.le_of_ble_eq_true rfl))
      (nb R 18 11 rfl) (nb R 18 9 rfl) (nb R 5 11 rfl) (nb R 5 18 rfl) (nb R 11 9 rfl) (nb R 5 9 rfl)
      W jv [] y4 y4S
      (by rw [K4 19 rfl rfl rfl]; exact w1) (by rw [K4 20 rfl rfl rfl]; exact w2)
      (by rw [K4 21 rfl rfl rfl]; exact w3) (by rw [K4 22 rfl rfl rfl]; exact w4) y45
      (by rw [K4 11 rfl rfl rfl]; exact dD)
      (by rw [K4 9 rfl rfl rfl, K3 9 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, K2 9 rfl rfl rfl,
        k1 9 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact h9)
    have b5' := csB xs k W psC1 ps jv N5 b5
    have K5 : forall c, c < 18 -> Nat.beq c 5 = false -> Nat.beq c 11 = false -> Nat.beq c 9 = false ->
        y5 (R + c) = y4 (R + c) := fun c h c5 c11 c9 =>
      k5 _ (G18 c h) (nb R c 5 c5) (nb R c 11 c11) (nb R c 9 c9) (nb_lt _ _ (Nat.add_lt_add_left h R))
    have K5lo : forall a, a < R -> y5 a = y4 a := fun a h =>
      k5 a (fun j _ _ => nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right R 18) (Nat.le_add_right _ j))))
        (below R a 5 h) (below R a 11 h) (below R a 9 h) (below R a 18 h)
    have K5J : y5 (R + 23) = y4 (R + 23) :=
      k5 _ (fun j _ hj => g23 R j hj)
        (nb R 23 5 rfl) (nb R 23 11 rfl) (nb R 23 9 rfl) (nb R 23 18 rfl)
    have keep5 : forall i, (forall j, j <= 22 -> Nat.beq i (R + j) = false) -> y5 i = x i := fun i hi => by
      have g' : forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + 18 + j) = false := fun j _ hj => by
        rw [Nat.add_assoc]; exact hi (18 + j) (Nat.add_le_add_left hj 18)
      cases h23 : Nat.beq i (R + 23) with
      | false =>
        rw [k5 i g' (hi 5 (Nat.le_of_ble_eq_true rfl)) (hi 11 (Nat.le_of_ble_eq_true rfl)) (hi 9 (Nat.le_of_ble_eq_true rfl))
            (hi 18 (Nat.le_of_ble_eq_true rfl)),
          k4 i h23 (hi 5 (Nat.le_of_ble_eq_true rfl)) (hi 10 (Nat.le_of_ble_eq_true rfl))]
        exact keep3 i hi
      | true => rw [Nat.eq_of_beq_eq_true h23, K5J, y4J, hJ]
    have y516 : y5 (R + 16) = y1 (R + 16) := by
      rw [K5 16 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, K4 16 rfl rfl rfl]; exact y316
    cases hf1 : fixC (rdL xs k (binV (rA psC1 jv)) W []) with
    | none =>
      rw [hf1] at R5
      have eo : okRC xs k W psC0 psC1 ps jv = false := by unfold okRC; rw [hf0, hf1]; rfl
      refine ⟨N1 + N2 + N3 + N4 + N5 + 0 + 0 + 0, y5, ?_, ?_, ?_, ?_⟩
      · rw [y516]
        exact finC N1 _ _ _ N2 _ N3 _ N4 N5 _ 0 _ 0 0 _ _ B1 b2 b3' b4 b5' (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      · rw [eo]
        exact iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
          (iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5
      · intro h; rw [eo] at h; exact nomatch h
      · intro i hi _ _ _; exact keep5 i hi
    | some f1 =>
      rw [hf1] at R5
      obtain ⟨e2, eD, eP, s5, x1, x2, x3, x4⟩ := ok5 f1 hf1
      have Lst1 : lstC xs k W psC1 ps jv = rdL xs k (binV (rA ps f1)) W [] := by unfold lstC; rw [hf1]; rfl
      have lw0 : (lstC xs k W psC0 ps jv).length = W := len_rdL xs k _ W
      have lw1 : (lstC xs k W psC1 ps jv).length = W := len_rdL xs k _ W
      -- the two format checks
      have y58 : y5 (R + 8) = lstC xs k W psC0 ps jv := by
        rw [K5 8 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, K4 8 rfl rfl rfl, Lst0]; exact d2
      have y54 : y5 (R + 4) = [] := by rw [K5 4 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl, K4 4 rfl rfl rfl]; exact dP
      obtain ⟨N6, y6, b6, R6, ok6, k6⟩ := val_run xs q a9 (R + 8) (R + 4) a10 Nn he.v0 (nb R 8 4 rfl) _ y5 y58 y54
      rw [lw0] at b6
      have k6 : forall i, Nat.beq i (R + 8) = false -> Nat.beq i (R + 4) = false -> y6 i = y5 i := k6
      cases hv0 : validB (lstC xs k W psC0 ps jv) with
      | false =>
        rw [hv0] at R6
        have eo : okRC xs k W psC0 psC1 ps jv = false := by unfold okRC; rw [hf0, hf1, hv0]; rfl
        refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + 0 + 0, y6, ?_, ?_, ?_, ?_⟩
        · rw [k6 _ (nb R 16 8 rfl) (nb R 16 4 rfl), y516]
          exact finC N1 _ _ _ N2 _ N3 _ N4 N5 _ N6 _ 0 0 _ _ B1 b2 b3' b4 b5' b6 (Nat.zero_le _) (Nat.zero_le _)
        · rw [eo]
          exact iruns_seq xs q _ N6 _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _
            (iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5) R6
        · intro h; rw [eo] at h; exact nomatch h
        · intro i hi _ _ _
          rw [k6 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl))]; exact keep5 i hi
      | true =>
        rw [hv0] at R6
        obtain ⟨y6s, y6t, enc0⟩ := ok6 hv0
        have y69 : y6 (R + 9) = lstC xs k W psC1 ps jv := by
          rw [k6 _ (nb R 9 8 rfl) (nb R 9 4 rfl), Lst1]; exact e2
        obtain ⟨N7, y7, b7, R7, ok7, k7⟩ := val_run xs q a10 (R + 9) (R + 4) a11 Nn he.v1 (nb R 9 4 rfl) _ y6 y69 y6t
        rw [lw1] at b7
        have k7 : forall i, Nat.beq i (R + 9) = false -> Nat.beq i (R + 4) = false -> y7 i = y6 i := k7
        have y716 : y7 (R + 16) = y1 (R + 16) := by
          rw [k7 _ (nb R 16 9 rfl) (nb R 16 4 rfl), k6 _ (nb R 16 8 rfl) (nb R 16 4 rfl)]; exact y516
        cases hv1 : validB (lstC xs k W psC1 ps jv) with
        | false =>
          rw [hv1] at R7
          have eo : okRC xs k W psC0 psC1 ps jv = false := by unfold okRC; rw [hf0, hf1, hv0, hv1]; rfl
          refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7 + 0, y7, ?_, ?_, ?_, ?_⟩
          · rw [y716]
            exact finC N1 _ _ _ N2 _ N3 _ N4 N5 _ N6 _ N7 0 _ _ B1 b2 b3' b4 b5' b6 b7 (Nat.zero_le _)
          · rw [eo]
            exact iruns_seq xs q _ N7 _ _ _ _ _ _ (iruns_seq xs q _ N6 _ _ _ _ _ _ (iruns_seq xs q _ N5 _ _ _ _ _ _
              (iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _
              (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5) R6) R7
          · intro h; rw [eo] at h; exact nomatch h
          · intro i hi _ _ _
            rw [k7 i (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
              k6 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl))]; exact keep5 i hi
        | true =>
          rw [hv1] at R7
          obtain ⟨y7s, y7t, enc1⟩ := ok7 hv1
          have eo : okRC xs k W psC0 psC1 ps jv = true := by unfold okRC; rw [hf0, hf1, hv0, hv1]; rfl
          -- back to the fields
          have back : forall c, c < 13 -> Nat.beq c 4 = false -> Nat.beq c 5 = false -> Nat.beq c 8 = false ->
              Nat.beq c 9 = false -> Nat.beq c 10 = false -> Nat.beq c 11 = false -> y7 (R + c) = y1 (R + c) :=
            fun c h c4 c5 c8 c9 c10 c11 => by
              have h18 : c < 18 := Nat.lt_trans h (Nat.le_of_ble_eq_true rfl)
              have c23 : Nat.beq c 23 = false := nb_lt _ _ (Nat.lt_trans h (Nat.le_of_ble_eq_true rfl))
              rw [k7 _ (nb R c 9 c9) (nb R c 4 c4), k6 _ (nb R c 8 c8) (nb R c 4 c4), K5 c h18 c5 c11 c9,
                K4 c c23 c5 c10, K3 c h18 c4 c11 c8, K2 c c23 c4 c10]
          have backlo : forall a, a < R -> y7 a = x a := fun a h => by
            rw [k7 _ (below R a 9 h) (below R a 4 h), k6 _ (below R a 8 h) (below R a 4 h), K5lo a h, K4lo a h,
              K3lo a h, K2lo a h, k1lo a h]
          have bk : forall c, 4 <= c -> c < 13 -> Nat.beq c 4 = false -> Nat.beq c 5 = false -> Nat.beq c 8 = false ->
              Nat.beq c 9 = false -> Nat.beq c 10 = false -> Nat.beq c 11 = false -> y7 (R + c) = x (R + c) :=
            fun c h1 h2 c4 c5 c8 c9 c10 c11 => by rw [back c h2 c4 c5 c8 c9 c10 c11]; exact k1 c h1 h2
          have y75 : y7 (R + 5) = [] := by
            rw [k7 _ (nb R 5 9 rfl) (nb R 5 4 rfl), k6 _ (nb R 5 8 rfl) (nb R 5 4 rfl)]; exact eP
          have y710 : y7 (R + 10) = [] := by
            rw [k7 _ (nb R 10 9 rfl) (nb R 10 4 rfl), k6 _ (nb R 10 8 rfl) (nb R 10 4 rfl),
              K5 10 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl]; exact y410
          have y711 : y7 (R + 11) = [] := by
            rw [k7 _ (nb R 11 9 rfl) (nb R 11 4 rfl), k6 _ (nb R 11 8 rfl) (nb R 11 4 rfl)]; exact eD
          obtain ⟨N8, y8, b8, R8, y8r, y8c, y8u, k8, z07, z8, z9, z10, z11⟩ := lreg_run xs q a11 R r T a12 he.ld hr hR m
            (fldA xs k (binV l) w 0) (fldA xs k (binV l) w 1) (fldA xs k (binV l) w 2) (fldA xs k (binV l) w 3)
            (decC (lstC xs k W psC0 ps jv)) (decC (lstC xs k W psC1 ps jv)) y7
            ((back 0 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl).trans fd0)
            ((back 1 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl).trans fd1)
            ((back 2 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl).trans fd2)
            ((back 3 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl).trans fd3)
            y7t y75
            ((bk 6 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl).trans h6)
            ((bk 7 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl).trans h7)
            (by rw [k7 _ (nb R 8 9 rfl) (nb R 8 4 rfl), y6s]; exact enc0)
            (by rw [y7s]; exact enc1)
            y710 y711
            ((bk 12 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) rfl rfl rfl rfl rfl rfl).trans h12)
            ((backlo r rR).trans hx) ((backlo _ aR).trans hA) ((backlo _ bR).trans hB)
          have k8 : forall i, (forall j, j <= 12 -> Nat.beq i (R + j) = false) -> Nat.beq i r = false ->
              Nat.beq i (Ab T r) = false -> Nat.beq i (Be T r) = false -> y8 i = y7 i := k8
          have hiK : forall c, 13 <= c -> y8 (R + c) = y7 (R + c) := fun c hc =>
            k8 _ (fun j hj => nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj hc) R))
              (nb_gt _ _ (Nat.lt_of_lt_of_le rR (Nat.le_add_right R c)))
              (nb_gt _ _ (Nat.lt_of_lt_of_le aR (Nat.le_add_right R c)))
              (nb_gt _ _ (Nat.lt_of_lt_of_le bR (Nat.le_add_right R c)))
          have up : forall c, 13 <= c -> y7 (R + c) = y5 (R + c) := fun c hc => by
            rw [k7 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))
              (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R)),
              k6 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))
              (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))]
          -- clear the rests of the two lists
          obtain ⟨y9, R9, y9a, y9k⟩ := Found.Pnp861.clr_run xs q a12 (R + 8) a13 he.c8 _ y8 rfl
          obtain ⟨y10, R10, y10a, y10k⟩ := Found.Pnp861.clr_run xs q a13 (R + 9) e he.c9 _ y9 rfl
          have K90 : forall i, Nat.beq i (R + 8) = false -> Nat.beq i (R + 9) = false -> y10 i = y8 i := fun i h8 h9 => by
            rw [y10k i h9]; exact y9k i h8
          have N90 : (y8 (R + 8)).length + 1 + ((y9 (R + 9)).length + 1) <= 2 * (W + 1) := by
            have c8 : (y8 (R + 8)).length <= W := by
              rw [z8]; exact Nat.le_trans (rest_le _ hv0 _ _) (Nat.le_of_eq lw0)
            have c9 : (y9 (R + 9)).length <= W := by
              rw [y9k _ (nb R 9 8 rfl), z9]; exact Nat.le_trans (rest_le _ hv1 _ _) (Nat.le_of_eq lw1)
            have e : 2 * (W + 1) = W + 1 + (W + 1) := by lib_nat
            rw [e]; exact Nat.add_le_add (Nat.add_le_add_right c8 1) (Nat.add_le_add_right c9 1)
          have hiK9 : forall c, 13 <= c -> y10 (R + c) = y5 (R + c) := fun c hc => by
            rw [K90 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R))
              (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) hc) R)), hiK c hc]
            exact up c hc
          have rd : forall c, 13 <= c -> c < 18 -> y10 (R + c) = y1 (R + c) := fun c h1 h2 => by
            have c5 : Nat.beq c 5 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
            have c4 : Nat.beq c 4 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
            have c8 : Nat.beq c 8 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
            have c9 : Nat.beq c 9 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
            have c10 : Nat.beq c 10 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
            have c11 : Nat.beq c 11 = false := nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) h1)
            have c23 : Nat.beq c 23 = false := nb_lt _ _ (Nat.lt_trans h2 (Nat.le_of_ble_eq_true rfl))
            rw [hiK9 c h1, K5 c h2 c5 c11 c9, K4 c c23 c5 c10, K3 c h2 c4 c11 c8, K2 c c23 c4 c10]
          have lo10 : forall a, a < R -> y10 a = y8 a := fun a h => K90 a (below R a 8 h) (below R a 9 h)
          refine ⟨N1 + N2 + N3 + N4 + N5 + N6 + N7 + (N8 + ((y8 (R + 8)).length + 1 + ((y9 (R + 9)).length + 1))), y10, ?_, ?_,
            fun _ => ⟨by rw [lo10 r rR]; exact y8r, by rw [lo10 r rR, lo10 _ aR, lo10 _ bR]; exact y8c,
              by rw [K90 _ (nb R 12 8 rfl) (nb R 12 9 rfl)]; exact y8u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
          · rw [rd 16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]
            exact finC N1 _ _ _ N2 _ N3 _ N4 N5 _ N6 _ N7 _ _ _ B1 b2 b3' b4 b5' b6 b7 (Nat.add_le_add b8 N90)
          · rw [eo]
            exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N7 _ _ _ _ _ _ (iruns_seq xs q _ N6 _ _ _ _ _ _
              (iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _
              (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4) R5) R6) R7)
              (iruns_seq xs q N8 _ _ _ _ _ _ _ R8 (iruns_seq xs q _ _ _ _ _ _ _ _ R9 R10))
          · rw [rd 16 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact a3'
          · rw [rd 13 (Nat.le_refl 13) (Nat.le_of_ble_eq_true rfl)]; exact a0
          · rw [hiK9 18 (Nat.le_of_ble_eq_true rfl)]; exact s5
          · rw [rd 14 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact a1
          · rw [rd 15 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact a2'
          · rw [rd 17 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact a4'
          · intro j hj
            cases Nat.lt_or_ge j 8 with
            | inl h8 =>
              rw [K90 _ (nb_lt _ _ (Nat.add_lt_add_left h8 R))
                (nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_trans h8 (Nat.lt_succ_self 8)) R))]
              exact z07 j (Nat.le_of_lt_succ h8)
            | inr g8 =>
              cases Nat.lt_or_ge j 10 with
              | inr g10 =>
                rw [K90 _ (nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) g10) R))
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
                  rw [hj8, y10k _ (nb R 8 9 rfl)]; exact y9a
                | inr g9 =>
                  have hj9 : j = 9 := Nat.le_antisymm (Nat.le_of_lt_succ h10) g9
                  rw [hj9]; exact y10a
          · rw [hiK9 19 (Nat.le_of_ble_eq_true rfl)]; exact x1
          · rw [hiK9 20 (Nat.le_of_ble_eq_true rfl)]; exact x2
          · rw [hiK9 21 (Nat.le_of_ble_eq_true rfl)]; exact x3
          · rw [hiK9 22 (Nat.le_of_ble_eq_true rfl)]; exact x4
          · intro i hi hir hiA hiB
            rw [K90 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 9 (Nat.le_of_ble_eq_true rfl)),
              k8 i (fun j hj => hi j (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl))) hir hiA hiB,
              k7 i (hi 9 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl)),
              k6 i (hi 8 (Nat.le_of_ble_eq_true rfl)) (hi 4 (Nat.le_of_ble_eq_true rfl))]
            exact keep5 i hi

end Found.Pnp1359

#print axioms Found.Pnp1359.fld_le
#print axioms Found.Pnp1359.pB_mono
#print axioms Found.Pnp1359.finC
#print axioms Found.Pnp1359.csB
#print axioms Found.Pnp1359.g23
#print axioms Found.Pnp1359.rec_runC
