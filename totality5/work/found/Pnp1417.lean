/-
  T330 piece 1417. found/Pnp1417 -- a claim entry with its flag and the source high chunk (route
  (a)-2, step (viii), PNP_MAP note 91 progress 81, part (2)): the window check needs the claim flag
  list (for Sk0Z / Sk1Z) and, when the flag is on, the high chunk of the source cell. Layout on the
  base R: reader group R + 1 .. R + 4, supply R + 5 (W ones), node source J = R + 6, pointer source
  R + 7, copy temporary R + 8, flag list R + 9, claim register R + 10, high chunk R + 11. FSrcAt copies
  J onto R + 7, reads the claim entry onto R + 9 through ps1 (PtrAt), copies J again and runs the claim
  reader CSrcAt (Pnp1358) with ps2 onto R + 11. fsrc_run: R + 9 holds the claim entry L, J is kept,
  and when fixC L gives the field f the run ends at e with R + 11 holding the W bits at binV (rA ps2 f)
  and the work registers empty again; otherwise it ends at Nn; every register below R or from R + 12
  on is kept).

  FSrcAt; fr12, fsrc_run.
    * FSrcAt; fsrc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1416
import found.Pnp1358

namespace Found.Pnp1417

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA CopyAt copy_run)
open Found.Pnp1325 (nb)
open Found.Pnp1343 (PtrAt ptr_run)
open Found.Pnp1357 (fixC tgtC fldC)
open Found.Pnp1358 (PB CSrcAt csrc_run)

structure FSrcAt (q : List IIns) (o k R a1 a2 a3 m1 m2 e Nn : Nat) (ps1 ps2 : List Bool) : Prop where
  c1 : CopyAt q o (R + 6) (R + 7) (R + 8) a1
  pa : PtrAt q a1 k (R + 5) R (R + 7) (R + 9) a2 ps1
  c2 : CopyAt q a2 (R + 6) (R + 7) (R + 8) a3
  cs : CSrcAt q a3 k (R + 5) R (R + 7) (R + 10) (R + 11) m1 m2 e Nn ps1 ps2

theorem fr12 (R i k : Nat) (hk : Nat.ble (k + 1) 12 = true) (h : i < R \/ R + 12 <= i) : Nat.beq i (R + k) = false := by
  cases h with
  | inl hl => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hl (Nat.le_add_right R k))
  | inr hr => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true hk) R) hr)

theorem fsrc_run (xs : List (List Bool)) (q : List IIns) (o k R a1 a2 a3 m1 m2 e Nn : Nat) (ps1 ps2 : List Bool)
    (he : FSrcAt q o k R a1 a2 a3 m1 m2 e Nn ps1 ps2) (W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h6 : x (R + 6) = p) (h7 : x (R + 7) = []) (h8 : x (R + 8) = [])
    (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = []) :
    Exists fun N => Exists fun y =>
      N <= (7 * p.length + 2) + PB ps1 p W + (7 * p.length + 2) +
        (PB ps1 p W + ((rdL xs k (binV (rA ps1 p)) W []).length + 1) +
          PB ps2 (fldC (fixC (rdL xs k (binV (rA ps1 p)) W []))) W) /\
      IRuns xs q N o x (tgtC e Nn (fixC (rdL xs k (binV (rA ps1 p)) W []))) y /\
      y (R + 9) = rdL xs k (binV (rA ps1 p)) W [] /\ y (R + 6) = p /\
      (forall f, fixC (rdL xs k (binV (rA ps1 p)) W []) = some f ->
        y (R + 11) = rdL xs k (binV (rA ps2 f)) W [] /\ y (R + 5) = onesL W /\
        y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\
        y (R + 7) = [] /\ y (R + 8) = [] /\ y (R + 10) = []) /\
      (forall i, i < R \/ R + 12 <= i -> y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have u1 : 1 <= 4 := l4
  have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
  have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
  have u4 : 4 <= 4 := Nat.le_refl 4
  -- the registers R + c with c >= 5 differ from the reader group R + 1 .. R + 4
  have hG : forall c, Nat.ble 5 c = true -> forall j, 1 <= j -> j <= 4 -> Nat.beq (R + c) (R + j) = false :=
    fun c hc j _ hj => Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true hc)) R)
  have gG : forall c, Nat.ble 5 c = true -> forall j, 1 <= j -> j <= 4 -> Nat.beq (R + j) (R + c) = false :=
    fun c hc j h1 hj => hcd' _ _ (hG c hc j h1 hj)
  -- 1. copy J onto R + 7
  obtain ⟨N1, y1, b1, R1, a1', c1', t1', k1⟩ := copy_run xs q o (R + 6) (R + 7) (R + 8) a1 he.c1
    (nb R 6 8 rfl) (nb R 7 8 rfl) (nb R 6 7 rfl) (nb R 7 6 rfl) (nb R 8 6 rfl) p [] x h6 h7 h8
  have e7 : y1 (R + 7) = p := by rw [c1']; exact Found.Pnp1294.app_nil2 p
  have k1' : forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> Nat.beq i (R + 8) = false ->
      y1 i = x i := k1
  have y1g : forall j, 1 <= j -> j <= 4 -> y1 (R + j) = x (R + j) := fun j a b =>
    k1' _ (gG 6 rfl j a b) (gG 7 rfl j a b) (gG 8 rfl j a b)
  -- 2. read the claim entry onto R + 9
  obtain ⟨N2, y2, b2, R2, s2, z1, z2, z3, z4, p2, d2, k2⟩ := ptr_run xs q a1 k (R + 5) R (R + 7) (R + 9) a2 ps1 he.pa
    (hG 9 rfl) (nb R 5 9 rfl) (hG 5 rfl) (hG 7 rfl) (nb R 7 9 rfl) (nb R 7 5 rfl) W p [] y1
    (by rw [k1' _ (nb R 5 6 rfl) (nb R 5 7 rfl) (nb R 5 8 rfl)]; exact h5)
    (by rw [y1g 1 l1 u1]; exact g1) (by rw [y1g 2 l2 u2]; exact g2) (by rw [y1g 3 l3 u3]; exact g3)
    (by rw [y1g 4 l4 u4]; exact g4) e7 (by rw [k1' _ (nb R 9 6 rfl) (nb R 9 7 rfl) (nb R 9 8 rfl)]; exact h9)
  have k2' : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false) -> Nat.beq i (R + 9) = false ->
      Nat.beq i (R + 5) = false -> Nat.beq i (R + 7) = false -> y2 i = y1 i := k2
  have y2c : forall c, Nat.ble 5 c = true -> Nat.beq (R + c) (R + 9) = false -> Nat.beq (R + c) (R + 5) = false ->
      Nat.beq (R + c) (R + 7) = false -> y2 (R + c) = y1 (R + c) := fun c hc a b d => k2' _ (hG c hc) a b d
  -- 3. copy J onto R + 7 again
  have e6 : y2 (R + 6) = p := by rw [y2c 6 rfl (nb R 6 9 rfl) (nb R 6 5 rfl) (nb R 6 7 rfl)]; exact a1'
  have e8 : y2 (R + 8) = [] := by rw [y2c 8 rfl (nb R 8 9 rfl) (nb R 8 5 rfl) (nb R 8 7 rfl)]; exact t1'
  obtain ⟨N3, y3, b3, R3, a3', c3', t3', k3⟩ := copy_run xs q a2 (R + 6) (R + 7) (R + 8) a3 he.c2
    (nb R 6 8 rfl) (nb R 7 8 rfl) (nb R 6 7 rfl) (nb R 7 6 rfl) (nb R 8 6 rfl) p [] y2 e6 p2 e8
  have k3' : forall i, Nat.beq i (R + 6) = false -> Nat.beq i (R + 7) = false -> Nat.beq i (R + 8) = false ->
      y3 i = y2 i := k3
  have f7 : y3 (R + 7) = p := by rw [c3']; exact Found.Pnp1294.app_nil2 p
  have y3g : forall j, 1 <= j -> j <= 4 -> y3 (R + j) = [] := fun j a b => by
    rw [k3' _ (gG 6 rfl j a b) (gG 7 rfl j a b) (gG 8 rfl j a b)]
    cases j with
    | zero => exact absurd a (by exact Nat.not_succ_le_zero 0)
    | succ j' =>
      cases j' with
      | zero => exact z1
      | succ j2 =>
        cases j2 with
        | zero => exact z2
        | succ j3 =>
          cases j3 with
          | zero => exact z3
          | succ j4 =>
            cases j4 with
            | zero => exact z4
            | succ j5 => exact absurd b (by exact Nat.not_succ_le_self 4 |> fun _ => Nat.not_le_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j5)))))))
  -- 4. the claim reader
  have s3 : y3 (R + 5) = onesL W := by rw [k3' _ (nb R 5 6 rfl) (nb R 5 7 rfl) (nb R 5 8 rfl)]; exact s2
  have d10 : y3 (R + 10) = [] := by
    rw [k3' _ (nb R 10 6 rfl) (nb R 10 7 rfl) (nb R 10 8 rfl), y2c 10 rfl (nb R 10 9 rfl) (nb R 10 5 rfl) (nb R 10 7 rfl),
      k1' _ (nb R 10 6 rfl) (nb R 10 7 rfl) (nb R 10 8 rfl)]; exact h10
  have d11 : y3 (R + 11) = [] := by
    rw [k3' _ (nb R 11 6 rfl) (nb R 11 7 rfl) (nb R 11 8 rfl), y2c 11 rfl (nb R 11 9 rfl) (nb R 11 5 rfl) (nb R 11 7 rfl),
      k1' _ (nb R 11 6 rfl) (nb R 11 7 rfl) (nb R 11 8 rfl)]; exact h11
  obtain ⟨N4, y, b4, R4, ok4, k4⟩ := csrc_run xs q a3 k (R + 5) R (R + 7) (R + 10) (R + 11) m1 m2 e Nn ps1 ps2 he.cs
    (hG 10 rfl) (hG 11 rfl) (hG 5 rfl) (hG 7 rfl) (nb R 5 10 rfl) (nb R 5 11 rfl) (nb R 7 10 rfl) (nb R 7 5 rfl)
    (nb R 10 11 rfl) (nb R 7 11 rfl) W p [] y3 s3 (y3g 1 l1 u1) (y3g 2 l2 u2) (y3g 3 l3 u3) (y3g 4 l4 u4) f7 d10 d11
  have k4' : forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false) -> Nat.beq i (R + 7) = false ->
      Nat.beq i (R + 10) = false -> Nat.beq i (R + 11) = false -> Nat.beq i (R + 5) = false -> y i = y3 i := k4
  have y9 : y (R + 9) = rdL xs k (binV (rA ps1 p)) W [] := by
    rw [k4' _ (hG 9 rfl) (nb R 9 7 rfl) (nb R 9 10 rfl) (nb R 9 11 rfl) (nb R 9 5 rfl), k3' _ (nb R 9 6 rfl) (nb R 9 7 rfl) (nb R 9 8 rfl)]; exact d2
  have y6 : y (R + 6) = p := by
    rw [k4' _ (hG 6 rfl) (nb R 6 7 rfl) (nb R 6 10 rfl) (nb R 6 11 rfl) (nb R 6 5 rfl)]; exact a3'
  refine ⟨N1 + N2 + N3 + N4, y, ?_, ?_, y9, y6, ?_, ?_⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) b4
  · exact iruns_seq xs q (N1 + N2 + N3) N4 _ _ _ _ _ _
      (iruns_seq xs q (N1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R4
  · intro f hf
    obtain ⟨o11, o10, o7, o5, o1, o2, o3, o4⟩ := ok4 f hf
    refine ⟨o11, o5, o1, o2, o3, o4, o7, ?_, o10⟩
    rw [k4' _ (hG 8 rfl) (nb R 8 7 rfl) (nb R 8 10 rfl) (nb R 8 11 rfl) (nb R 8 5 rfl)]; exact t3'
  · intro i hi
    have fj : forall j, 1 <= j -> j <= 4 -> Nat.beq i (R + j) = false := fun j _ hj =>
      fr12 R i j (Nat.ble_eq_true_of_le (Nat.succ_le_succ (Nat.le_trans hj (Nat.le_of_ble_eq_true rfl)))) hi
    rw [k4' i fj (fr12 R i 7 rfl hi) (fr12 R i 10 rfl hi) (fr12 R i 11 rfl hi) (fr12 R i 5 rfl hi),
      k3' i (fr12 R i 6 rfl hi) (fr12 R i 7 rfl hi) (fr12 R i 8 rfl hi),
      k2' i fj (fr12 R i 9 rfl hi) (fr12 R i 5 rfl hi) (fr12 R i 7 rfl hi),
      k1' i (fr12 R i 6 rfl hi) (fr12 R i 7 rfl hi) (fr12 R i 8 rfl hi)]

end Found.Pnp1417

#print axioms Found.Pnp1417.fr12
#print axioms Found.Pnp1417.fsrc_run
