/-
  T330 piece 1421. found/Pnp1421 -- placing the own cell for the window check (route (a)-2, step (viii),
  PNP_MAP note 91 progress 82): the window check of Pnp1411 runs on the base B = R + 16 and needs hi at
  B + 3 and B + 16, low at B + 4, B + 18 and B + 28, and lb at B + 33. OwnPlAt reads the own cell
  (OwnAt, Pnp1418: low, hi, lb at R + 13, R + 14, R + 15) and copies or moves the chunks there
  (copy temporary R + 8): hi onto R + 19, then moved onto R + 32; low onto R + 20 and R + 34, then moved
  onto R + 44; lb moved onto R + 49. ownpl_run: the six targets hold the chunks, R + 13 .. R + 15 are
  empty again with the reader group, R + 7 and R + 8, and every register other than these and the six
  targets is kept).

  OwnPlAt; cpe_run, ge16, ownpl_run.
    * OwnPlAt; ownpl_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1420

namespace Found.Pnp1421

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (rA CopyAt copy_run)
open Found.Pnp1325 (nb)
open Found.Pnp1358 (PB)
open Found.Pnp1418 (OwnAt own_run fr16)
open Found.Pnp1420 (MvcAt mvc_run)

/-- Copying onto an empty register. -/
theorem cpe_run (xs : List (List Bool)) (q : List IIns) (o a b t e : Nat) (he : CopyAt q o a b t e)
    (hat : Nat.beq a t = false) (hbt : Nat.beq b t = false) (hab : Nat.beq a b = false)
    (la : List Bool) (x : Nat -> List Bool) (ha : x a = la) (hb : x b = []) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 7 * la.length + 2 /\ IRuns xs q N o x e y /\
      y a = la /\ y b = la /\ y t = [] /\
      forall i, Nat.beq i a = false -> Nat.beq i b = false -> Nat.beq i t = false -> y i = x i := by
  obtain ⟨N, y, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o a b t e he hat hbt hab (hcd' _ _ hab) (hcd' _ _ hat) la [] x ha hb ht
  exact ⟨N, y, b1, R1, a1, by rw [c1]; exact Found.Pnp1294.app_nil2 la, t1, k1⟩

structure OwnPlAt (q : List IIns) (o k R a1 e1 a2 e2 a3 e3 o1 o2 o3 o4 o5 o6 o7 o8 e : Nat) (ps0 ps1 ps2 : List Bool) : Prop where
  ow : OwnAt q o k R a1 e1 a2 e2 a3 e3 ps0 ps1 ps2
  m1 : CopyAt q e3 (R + 14) (R + 19) (R + 8) o1
  m2 : MvcAt q o1 (R + 14) (R + 32) (R + 8) o3 o2
  m3 : CopyAt q o3 (R + 13) (R + 20) (R + 8) o4
  m4 : CopyAt q o4 (R + 13) (R + 34) (R + 8) o5
  m5 : MvcAt q o5 (R + 13) (R + 44) (R + 8) o7 o6
  m6 : MvcAt q o7 (R + 15) (R + 49) (R + 8) e o8

theorem ge16 (R c d : Nat) (hc : Nat.ble 16 c = true) (hd : Nat.ble (d + 1) 16 = true) : Nat.beq (R + c) (R + d) = false :=
  Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hd) (Nat.le_of_ble_eq_true hc)) R)

theorem ownpl_run (xs : List (List Bool)) (q : List IIns) (o k R a1 e1 a2 e2 a3 e3 o1 o2 o3 o4 o5 o6 o7 o8 e : Nat)
    (ps0 ps1 ps2 : List Bool) (he : OwnPlAt q o k R a1 e1 a2 e2 a3 e3 o1 o2 o3 o4 o5 o6 o7 o8 e ps0 ps1 ps2)
    (s W : Nat) (p : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h12 : x (R + 12) = onesL s) (h6 : x (R + 6) = p) (h7 : x (R + 7) = [])
    (h8 : x (R + 8) = []) (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (t19 : x (R + 19) = []) (t20 : x (R + 20) = []) (t32 : x (R + 32) = []) (t34 : x (R + 34) = [])
    (t44 : x (R + 44) = []) (t49 : x (R + 49) = []) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x e y /\
      y (R + 19) = rdL xs k (binV (rA ps1 p)) W [] /\ y (R + 32) = rdL xs k (binV (rA ps1 p)) W [] /\
      y (R + 20) = rdL xs k (binV (rA ps0 p)) s [] /\ y (R + 34) = rdL xs k (binV (rA ps0 p)) s [] /\
      y (R + 44) = rdL xs k (binV (rA ps0 p)) s [] /\ y (R + 49) = rdL xs k (binV (rA ps2 p)) W [] /\
      y (R + 13) = [] /\ y (R + 14) = [] /\ y (R + 15) = [] /\
      y (R + 1) = [] /\ y (R + 2) = [] /\ y (R + 3) = [] /\ y (R + 4) = [] /\ y (R + 7) = [] /\ y (R + 8) = [] /\
      y (R + 5) = onesL W /\ y (R + 12) = onesL s /\ y (R + 6) = p /\
      (forall c, Nat.ble 9 c = true -> Nat.ble (c + 1) 12 = true -> y (R + c) = x (R + c)) /\
      (forall c, Nat.ble 16 c = true -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 32 = false ->
        Nat.beq c 34 = false -> Nat.beq c 44 = false -> Nat.beq c 49 = false -> y (R + c) = x (R + c)) /\
      (forall i, i < R \/ R + 50 <= i -> y i = x i) := by
  obtain ⟨N0, y0, _, R0, d13, d14, d15, s5, s12, j6, z1, z2, z3, z4, z7, z8, k9, k0⟩ :=
    own_run xs q o k R a1 e1 a2 e2 a3 e3 ps0 ps1 ps2 he.ow s W p x g1 g2 g3 g4 h5 h12 h6 h7 h8 h13 h14 h15
  have k0c : forall c, Nat.ble 16 c = true -> y0 (R + c) = x (R + c) := fun c hc =>
    k0 _ (Or.inr (Nat.add_le_add_left (Nat.le_of_ble_eq_true hc) R))
  -- the frame of a copy or move step on sources and temporaries below R + 16
  -- 1. hi onto R + 19
  obtain ⟨N1, y1, _, R1, a1', c1, t1, k1⟩ := cpe_run xs q e3 (R + 14) (R + 19) (R + 8) o1 he.m1
    (nb R 14 8 rfl) (nb R 19 8 rfl) (nb R 14 19 rfl) _ y0 d14 (by rw [k0c 19 rfl]; exact t19) z8
  -- 2. hi moved onto R + 32
  obtain ⟨N2, y2, _, R2, a2', c2, t2, k2⟩ := mvc_run xs q o1 (R + 14) (R + 32) (R + 8) o3 o2 he.m2
    (nb R 14 8 rfl) (nb R 32 8 rfl) (nb R 14 32 rfl) _ [] y1 a1'
    (by rw [k1 _ (nb R 32 14 rfl) (nb R 32 19 rfl) (nb R 32 8 rfl), k0c 32 rfl]; exact t32) t1
  -- 3. low onto R + 20
  have l13 : y2 (R + 13) = rdL xs k (binV (rA ps0 p)) s [] := by
    rw [k2 _ (nb R 13 14 rfl) (nb R 13 32 rfl) (nb R 13 8 rfl), k1 _ (nb R 13 14 rfl) (nb R 13 19 rfl) (nb R 13 8 rfl)]
    exact d13
  obtain ⟨N3, y3, _, R3, a3', c3, t3, k3⟩ := cpe_run xs q o3 (R + 13) (R + 20) (R + 8) o4 he.m3
    (nb R 13 8 rfl) (nb R 20 8 rfl) (nb R 13 20 rfl) _ y2 l13
    (by rw [k2 _ (nb R 20 14 rfl) (nb R 20 32 rfl) (nb R 20 8 rfl), k1 _ (nb R 20 14 rfl) (nb R 20 19 rfl) (nb R 20 8 rfl),
      k0c 20 rfl]; exact t20) t2
  -- 4. low onto R + 34
  obtain ⟨N4, y4, _, R4, a4', c4, t4, k4⟩ := cpe_run xs q o4 (R + 13) (R + 34) (R + 8) o5 he.m4
    (nb R 13 8 rfl) (nb R 34 8 rfl) (nb R 13 34 rfl) _ y3 a3'
    (by rw [k3 _ (nb R 34 13 rfl) (nb R 34 20 rfl) (nb R 34 8 rfl), k2 _ (nb R 34 14 rfl) (nb R 34 32 rfl) (nb R 34 8 rfl),
      k1 _ (nb R 34 14 rfl) (nb R 34 19 rfl) (nb R 34 8 rfl), k0c 34 rfl]; exact t34) t3
  -- 5. low moved onto R + 44
  obtain ⟨N5, y5, _, R5, a5', c5, t5, k5⟩ := mvc_run xs q o5 (R + 13) (R + 44) (R + 8) o7 o6 he.m5
    (nb R 13 8 rfl) (nb R 44 8 rfl) (nb R 13 44 rfl) _ [] y4 a4'
    (by rw [k4 _ (nb R 44 13 rfl) (nb R 44 34 rfl) (nb R 44 8 rfl), k3 _ (nb R 44 13 rfl) (nb R 44 20 rfl) (nb R 44 8 rfl),
      k2 _ (nb R 44 14 rfl) (nb R 44 32 rfl) (nb R 44 8 rfl), k1 _ (nb R 44 14 rfl) (nb R 44 19 rfl) (nb R 44 8 rfl),
      k0c 44 rfl]; exact t44) t4
  -- 6. lb moved onto R + 49
  have l15 : y5 (R + 15) = rdL xs k (binV (rA ps2 p)) W [] := by
    rw [k5 _ (nb R 15 13 rfl) (nb R 15 44 rfl) (nb R 15 8 rfl), k4 _ (nb R 15 13 rfl) (nb R 15 34 rfl) (nb R 15 8 rfl),
      k3 _ (nb R 15 13 rfl) (nb R 15 20 rfl) (nb R 15 8 rfl), k2 _ (nb R 15 14 rfl) (nb R 15 32 rfl) (nb R 15 8 rfl),
      k1 _ (nb R 15 14 rfl) (nb R 15 19 rfl) (nb R 15 8 rfl)]; exact d15
  obtain ⟨N6, y, _, R6, a6', c6, t6, k6⟩ := mvc_run xs q o7 (R + 15) (R + 49) (R + 8) e o8 he.m6
    (nb R 15 8 rfl) (nb R 49 8 rfl) (nb R 15 49 rfl) _ [] y5 l15
    (by rw [k5 _ (nb R 49 13 rfl) (nb R 49 44 rfl) (nb R 49 8 rfl), k4 _ (nb R 49 13 rfl) (nb R 49 34 rfl) (nb R 49 8 rfl),
      k3 _ (nb R 49 13 rfl) (nb R 49 20 rfl) (nb R 49 8 rfl), k2 _ (nb R 49 14 rfl) (nb R 49 32 rfl) (nb R 49 8 rfl),
      k1 _ (nb R 49 14 rfl) (nb R 49 19 rfl) (nb R 49 8 rfl), k0c 49 rfl]; exact t49) t5
  -- a register R + c with c a small offset outside the steps' registers passes all six steps
  have pass : forall c, Nat.beq c 8 = false -> Nat.beq c 13 = false -> Nat.beq c 14 = false -> Nat.beq c 15 = false ->
      Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 32 = false -> Nat.beq c 34 = false ->
      Nat.beq c 44 = false -> Nat.beq c 49 = false -> y (R + c) = y0 (R + c) := fun c h8' h13' h14' h15' h19 h20 h32 h34 h44 h49 => by
    rw [k6 _ (nb R c 15 h15') (nb R c 49 h49) (nb R c 8 h8'), k5 _ (nb R c 13 h13') (nb R c 44 h44) (nb R c 8 h8'),
      k4 _ (nb R c 13 h13') (nb R c 34 h34) (nb R c 8 h8'), k3 _ (nb R c 13 h13') (nb R c 20 h20) (nb R c 8 h8'),
      k2 _ (nb R c 14 h14') (nb R c 32 h32) (nb R c 8 h8'), k1 _ (nb R c 14 h14') (nb R c 19 h19) (nb R c 8 h8')]
  have pv : forall c, Nat.beq c 8 = false -> Nat.beq c 13 = false -> Nat.beq c 14 = false -> Nat.beq c 15 = false ->
      Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 32 = false -> Nat.beq c 34 = false ->
      Nat.beq c 44 = false -> Nat.beq c 49 = false -> forall v, y0 (R + c) = v -> y (R + c) = v :=
    fun c a b d f g h i j l m v hv => (pass c a b d f g h i j l m).trans hv
  refine ⟨N0 + N1 + N2 + N3 + N4 + N5 + N6, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _
      (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ R0 R1) R2) R3) R4) R5) R6
  · rw [k6 _ (nb R 19 15 rfl) (nb R 19 49 rfl) (nb R 19 8 rfl), k5 _ (nb R 19 13 rfl) (nb R 19 44 rfl) (nb R 19 8 rfl),
      k4 _ (nb R 19 13 rfl) (nb R 19 34 rfl) (nb R 19 8 rfl), k3 _ (nb R 19 13 rfl) (nb R 19 20 rfl) (nb R 19 8 rfl),
      k2 _ (nb R 19 14 rfl) (nb R 19 32 rfl) (nb R 19 8 rfl)]; exact c1
  · rw [k6 _ (nb R 32 15 rfl) (nb R 32 49 rfl) (nb R 32 8 rfl), k5 _ (nb R 32 13 rfl) (nb R 32 44 rfl) (nb R 32 8 rfl),
      k4 _ (nb R 32 13 rfl) (nb R 32 34 rfl) (nb R 32 8 rfl), k3 _ (nb R 32 13 rfl) (nb R 32 20 rfl) (nb R 32 8 rfl), c2]
    exact Found.Pnp1294.app_nil2 _
  · rw [k6 _ (nb R 20 15 rfl) (nb R 20 49 rfl) (nb R 20 8 rfl), k5 _ (nb R 20 13 rfl) (nb R 20 44 rfl) (nb R 20 8 rfl),
      k4 _ (nb R 20 13 rfl) (nb R 20 34 rfl) (nb R 20 8 rfl)]; exact c3
  · rw [k6 _ (nb R 34 15 rfl) (nb R 34 49 rfl) (nb R 34 8 rfl), k5 _ (nb R 34 13 rfl) (nb R 34 44 rfl) (nb R 34 8 rfl)]; exact c4
  · rw [k6 _ (nb R 44 15 rfl) (nb R 44 49 rfl) (nb R 44 8 rfl), c5]; exact Found.Pnp1294.app_nil2 _
  · rw [c6]; exact Found.Pnp1294.app_nil2 _
  · rw [k6 _ (nb R 13 15 rfl) (nb R 13 49 rfl) (nb R 13 8 rfl)]; exact a5'
  · rw [k6 _ (nb R 14 15 rfl) (nb R 14 49 rfl) (nb R 14 8 rfl), k5 _ (nb R 14 13 rfl) (nb R 14 44 rfl) (nb R 14 8 rfl),
      k4 _ (nb R 14 13 rfl) (nb R 14 34 rfl) (nb R 14 8 rfl), k3 _ (nb R 14 13 rfl) (nb R 14 20 rfl) (nb R 14 8 rfl)]; exact a2'
  · exact a6'
  · exact pv 1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ z1
  · exact pv 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ z2
  · exact pv 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ z3
  · exact pv 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ z4
  · exact pv 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ z7
  · exact t6
  · exact pv 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ s5
  · exact pv 12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ s12
  · exact pv 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ j6
  · intro c h9 h12
    have lo : forall d, Nat.ble (d + 1) 9 = true -> Nat.beq c d = false := fun d hd =>
      Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hd) (Nat.le_of_ble_eq_true h9))
    have hi' : forall d, Nat.ble 12 d = true -> Nat.beq c d = false := fun d hd =>
      Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h12) (Nat.le_of_ble_eq_true hd))
    rw [pass c (lo 8 rfl) (hi' 13 rfl) (hi' 14 rfl) (hi' 15 rfl) (hi' 19 rfl) (hi' 20 rfl) (hi' 32 rfl) (hi' 34 rfl)
      (hi' 44 rfl) (hi' 49 rfl), k9 c h9 h12]
  · intro c hc h19 h20 h32 h34 h44 h49
    have b16 : forall d, Nat.ble (d + 1) 16 = true -> Nat.beq c d = false := fun d hd => by
      cases hb : Nat.beq c d with
      | false => rfl
      | true =>
        have e := Nat.eq_of_beq_eq_true hb
        rw [e] at hc
        exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true hd) (Nat.le_of_ble_eq_true hc)) (Nat.lt_irrefl d)
    rw [pass c (b16 8 rfl) (b16 13 rfl) (b16 14 rfl) (b16 15 rfl) h19 h20 h32 h34 h44 h49, k0c c hc]
  · intro i hi
    have hi16 : i < R \/ R + 16 <= i := by
      cases hi with
      | inl h => exact Or.inl h
      | inr h => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 16 <= 50) R) h)
    have f : forall d, Nat.ble (d + 1) 50 = true -> Nat.beq i (R + d) = false := fun d hd => by
      cases hi with
      | inl h => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le h (Nat.le_add_right R d))
      | inr h => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.le_of_ble_eq_true hd) R) h)
    rw [k6 i (f 15 rfl) (f 49 rfl) (f 8 rfl), k5 i (f 13 rfl) (f 44 rfl) (f 8 rfl), k4 i (f 13 rfl) (f 34 rfl) (f 8 rfl),
      k3 i (f 13 rfl) (f 20 rfl) (f 8 rfl), k2 i (f 14 rfl) (f 32 rfl) (f 8 rfl), k1 i (f 14 rfl) (f 19 rfl) (f 8 rfl),
      k0 i hi16]

end Found.Pnp1421

#print axioms Found.Pnp1421.cpe_run
#print axioms Found.Pnp1421.ge16
#print axioms Found.Pnp1421.ownpl_run
