/-
  T330 piece 1440. found/Pnp1440 -- the start of the item loop (route (a)-2, PNP_MAP note 91
  progress 93): the list of items begins with a count field (binary, width W) at position value 0.
  PreAt: copy the supply onesL W (register WS) onto R + 13, R + 18, V + 5, V + 63 and the supply
  onesL s (register SS) onto V + 12 (V = R + 24; temporary R + 14), then read the count field onto
  R + 19 (FldsAt of Pnp1336) and turn it into unary on the loop counter Kc (BUAt of Pnp1323).
  cp1: a copy onto an empty register through an empty temporary changes only the target.
  pre_run: from an empty work area R .. R + 91 and an empty Kc, it ends at e with the state after an
  item (OSt) at position value W, the window part ready (WReady, block value []), Kc holding the
  count in unary, and every register outside the work area other than Kc as at the start; this is
  the start state that loop_run of Pnp1438 asks for.

  cp1, PreAt, pre_run.
    * PreAt; pre_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1438

namespace Found.Pnp1440

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1305 (nb_lt nb_gt)
open Found.Pnp1323 (BUAt Dist4 bu_run)
open Found.Pnp1325 (nb)
open Found.Pnp1336 (FldsAt flds_run)
open Found.Pnp1430 (fN)
open Found.Pnp1432 (WReady)
open Found.Pnp1434 (OSt)

theorem cp1 (xs : List (List Bool)) (q : List IIns) (o a b t e : Nat) (he : CopyAt q o a b t e)
    (hat : Nat.beq a t = false) (hbt : Nat.beq b t = false) (hab : Nat.beq a b = false)
    (la : List Bool) (x : Nat -> List Bool) (ha : x a = la) (hb : x b = []) (ht : x t = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\ y b = la /\
      forall i, Nat.beq i b = false -> y i = x i := by
  obtain ⟨N, y, _, R, ya, yb, yt, k⟩ := copy_run xs q o a b t e he hat hbt hab (hcd' _ _ hab) (hcd' _ _ hat) la [] x ha hb ht
  refine ⟨N, y, R, yb.trans (app_nil2 la), fun i hi => ?_⟩
  cases h1 : Nat.beq i a with
  | true => rw [Found.Pnp115.beq_eq i a h1, ya, ha]
  | false =>
    cases h2 : Nat.beq i t with
    | true => rw [Found.Pnp115.beq_eq i t h2, yt, ht]
    | false => exact k i h1 hi h2

structure PreAt (q : List IIns) (o k R WS SS Kc a1 a2 a3 a4 a5 e : Nat) : Prop where
  c1 : CopyAt q o WS (R + 13) (R + 14) a1
  c2 : CopyAt q a1 WS (R + 18) (R + 14) a2
  c3 : CopyAt q a2 WS (R + 24 + 5) (R + 14) a3
  c4 : CopyAt q a3 WS (R + 24 + 63) (R + 14) a4
  c5 : CopyAt q a4 SS (R + 24 + 12) (R + 14) a5
  fl : FldsAt q a5 k (R + 13) (fun _ => R + 19) 1
  bu : BUAt q (a5 + 25 * 1) (R + 19) (R + 20) Kc (R + 21) e

theorem pre_run (xs : List (List Bool)) (q : List IIns) (o k R WS SS Kc a1 a2 a3 a4 a5 e : Nat)
    (he : PreAt q o k R WS SS Kc a1 a2 a3 a4 a5 e)
    (hWS : WS < R \/ R + 92 <= WS) (hSS : SS < R \/ R + 92 <= SS) (hK : Kc < R \/ R + 92 <= Kc)
    (W s : Nat) (x : Nat -> List Bool)
    (hz : forall c, c < 92 -> x (R + c) = []) (xW : x WS = onesL W) (xS : x SS = onesL s) (xK : x Kc = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x e y /\ OSt R W y (0 + 1 * W) /\ WReady R W s [] y /\
      y Kc = onesL (binV (fN xs k 0 W 0)) /\
      forall i, (i < R \/ R + 92 <= i) -> Nat.beq i Kc = false -> y i = x i := by
  have oR : forall z, (z < R \/ R + 92 <= z) -> forall c, c < 92 -> Nat.beq z (R + c) = false /\ Nat.beq (R + c) z = false :=
    fun z hz c hc => by
      cases hz with
      | inl v => exact ⟨nb_lt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c)), nb_gt _ _ (Nat.lt_of_lt_of_le v (Nat.le_add_right R c))⟩
      | inr v => exact ⟨nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v), nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) v)⟩
  have L : forall c, Nat.ble (c + 1) 92 = true -> c < 92 := fun c h => Nat.le_of_ble_eq_true h
  have W14 := oR WS hWS 14 (L 14 rfl)
  have S14 := oR SS hSS 14 (L 14 rfl)
  -- the five copies
  obtain ⟨N1, y1, R1, b1, k1⟩ := cp1 xs q o WS (R + 13) (R + 14) a1 he.c1 W14.1 (nb R 13 14 rfl) (oR WS hWS 13 (L 13 rfl)).1
    (onesL W) x xW (hz 13 (L 13 rfl)) (hz 14 (L 14 rfl))
  have w1 : y1 WS = onesL W := (k1 WS (oR WS hWS 13 (L 13 rfl)).1).trans xW
  have r1 : forall c, c < 92 -> Nat.beq c 13 = false -> y1 (R + c) = [] := fun c hc h => (k1 _ (nb R c 13 h)).trans (hz c hc)
  obtain ⟨N2, y2, R2, b2, k2⟩ := cp1 xs q a1 WS (R + 18) (R + 14) a2 he.c2 W14.1 (nb R 18 14 rfl) (oR WS hWS 18 (L 18 rfl)).1
    (onesL W) y1 w1 (r1 18 (L 18 rfl) rfl) (r1 14 (L 14 rfl) rfl)
  have w2 : y2 WS = onesL W := (k2 WS (oR WS hWS 18 (L 18 rfl)).1).trans w1
  have r2 : forall c, c < 92 -> Nat.beq c 13 = false -> Nat.beq c 18 = false -> y2 (R + c) = [] := fun c hc h a =>
    (k2 _ (nb R c 18 a)).trans (r1 c hc h)
  obtain ⟨N3, y3, R3, b3, k3⟩ := cp1 xs q a2 WS (R + 24 + 5) (R + 14) a3 he.c3 W14.1 (nb R 29 14 rfl) (oR WS hWS 29 (L 29 rfl)).1
    (onesL W) y2 w2 (r2 29 (L 29 rfl) rfl rfl) (r2 14 (L 14 rfl) rfl rfl)
  have w3 : y3 WS = onesL W := (k3 WS (oR WS hWS 29 (L 29 rfl)).1).trans w2
  have r3 : forall c, c < 92 -> Nat.beq c 13 = false -> Nat.beq c 18 = false -> Nat.beq c 29 = false -> y3 (R + c) = [] :=
    fun c hc h a d => (k3 _ (nb R c 29 d)).trans (r2 c hc h a)
  obtain ⟨N4, y4, R4, b4, k4⟩ := cp1 xs q a3 WS (R + 24 + 63) (R + 14) a4 he.c4 W14.1 (nb R 87 14 rfl) (oR WS hWS 87 (L 87 rfl)).1
    (onesL W) y3 w3 (r3 87 (L 87 rfl) rfl rfl rfl) (r3 14 (L 14 rfl) rfl rfl rfl)
  have r4 : forall c, c < 92 -> Nat.beq c 13 = false -> Nat.beq c 18 = false -> Nat.beq c 29 = false ->
      Nat.beq c 87 = false -> y4 (R + c) = [] := fun c hc h a d f => (k4 _ (nb R c 87 f)).trans (r3 c hc h a d)
  have s4 : y4 SS = onesL s := by
    rw [k4 SS (oR SS hSS 87 (L 87 rfl)).1, k3 SS (oR SS hSS 29 (L 29 rfl)).1, k2 SS (oR SS hSS 18 (L 18 rfl)).1,
      k1 SS (oR SS hSS 13 (L 13 rfl)).1]; exact xS
  obtain ⟨N5, y5, R5, b5, k5⟩ := cp1 xs q a4 SS (R + 24 + 12) (R + 14) a5 he.c5 S14.1 (nb R 36 14 rfl) (oR SS hSS 36 (L 36 rfl)).1
    (onesL s) y4 s4 (r4 36 (L 36 rfl) rfl rfl rfl rfl) (r4 14 (L 14 rfl) rfl rfl rfl rfl)
  have r5 : forall c, c < 92 -> Nat.beq c 13 = false -> Nat.beq c 18 = false -> Nat.beq c 29 = false ->
      Nat.beq c 87 = false -> Nat.beq c 36 = false -> y5 (R + c) = [] := fun c hc h a d f g =>
    (k5 _ (nb R c 36 g)).trans (r4 c hc h a d f)
  have v13 : y5 (R + 13) = onesL W := by
    rw [k5 _ (nb R 13 36 rfl), k4 _ (nb R 13 87 rfl), k3 _ (nb R 13 29 rfl), k2 _ (nb R 13 18 rfl)]; exact b1
  have v18 : y5 (R + 18) = onesL W := by
    rw [k5 _ (nb R 18 36 rfl), k4 _ (nb R 18 87 rfl), k3 _ (nb R 18 29 rfl)]; exact b2
  have v29 : y5 (R + 24 + 5) = onesL W := by
    rw [k5 _ (nb R 29 36 rfl), k4 _ (nb R 29 87 rfl)]; exact b3
  have v87 : y5 (R + 24 + 63) = onesL W := by
    rw [k5 _ (nb R 87 36 rfl)]; exact b4
  have K5 : forall i, (i < R \/ R + 92 <= i) -> y5 i = x i := fun i hi => by
    have o := oR i hi
    rw [k5 i (o 36 (L 36 rfl)).1, k4 i (o 87 (L 87 rfl)).1, k3 i (o 29 (L 29 rfl)).1, k2 i (o 18 (L 18 rfl)).1,
      k1 i (o 13 (L 13 rfl)).1]
  -- the count field onto R + 19
  have p0 : y5 (R + 13 + 3) = [] := r5 16 (L 16 rfl) rfl rfl rfl rfl rfl
  obtain ⟨N6, y6, _, R6, f0, f1, f2, f3, f4, fd, fk⟩ := flds_run xs q a5 k (R + 13) (fun _ => R + 19) W 1 he.fl
    (fun i j _ hj => by
      show Nat.beq (R + 19) (R + 13 + j) = false
      rw [Nat.add_assoc]
      exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl : 17 < 19)) R))
    (fun i j hij hj => absurd (Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)) (Nat.not_lt_zero i))
    [] y5 v13 (r5 14 (L 14 rfl) rfl rfl rfl rfl rfl) (r5 15 (L 15 rfl) rfl rfl rfl rfl rfl) p0
    (r5 17 (L 17 rfl) rfl rfl rfl rfl rfl)
  have gR : forall c, c < 13 \/ (17 < c /\ c < 92) -> forall j, j <= 4 -> Nat.beq (R + c) (R + 13 + j) = false := fun c hc j hj => by
    rw [Nat.add_assoc]
    cases hc with
    | inl v => exact nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_of_lt_of_le v (Nat.le_add_right 13 j)) R)
    | inr v => exact nb_gt _ _ (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) v.1) R)
  have K6 : forall c, c < 13 \/ (17 < c /\ c < 92) -> Nat.beq c 19 = false -> y6 (R + c) = y5 (R + c) :=
    fun c hc h => fk _ (gR c hc) (fun _ _ => nb R c 19 h)
  have s6 : y6 (R + 19) = fN xs k 0 W 0 := by
    have t := fd 0 (Nat.le_refl 1)
    rw [r5 19 (L 19 rfl) rfl rfl rfl rfl rfl] at t
    exact t
  have K6o : forall i, (i < R \/ R + 92 <= i) -> y6 i = y5 i := fun i hi => fk i
    (fun j hj => by rw [Nat.add_assoc]; exact (oR i hi (13 + j) (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj 13) (Nat.le_of_ble_eq_true rfl))).1)
    (fun _ _ => (oR i hi 19 (L 19 rfl)).1)
  have KR := oR Kc hK
  have hd : Dist4 (R + 19) (R + 20) Kc (R + 21) :=
    ⟨nb R 19 20 rfl, (KR 19 (L 19 rfl)).2, nb R 19 21 rfl, (KR 20 (L 20 rfl)).2, nb R 20 21 rfl, (KR 21 (L 21 rfl)).1⟩
  have u6 : y6 Kc = [] := (K6o Kc hK).trans ((K5 Kc hK).trans xK)
  obtain ⟨N7, y7, _, R7, z19, z20, zK, z21, k7⟩ := bu_run xs q (a5 + 25 * 1) (R + 19) (R + 20) Kc (R + 21) e he.bu hd
    (fN xs k 0 W 0) y6 s6 ((K6 20 (Or.inr ⟨Nat.le_of_ble_eq_true rfl, L 20 rfl⟩) rfl).trans (r5 20 (L 20 rfl) rfl rfl rfl rfl rfl)) u6
    ((K6 21 (Or.inr ⟨Nat.le_of_ble_eq_true rfl, L 21 rfl⟩) rfl).trans (r5 21 (L 21 rfl) rfl rfl rfl rfl rfl))
  have K7 : forall c, c < 92 -> Nat.beq c 19 = false -> Nat.beq c 20 = false -> Nat.beq c 21 = false ->
      y7 (R + c) = y6 (R + c) := fun c hc a b d => k7 _ (nb R c 19 a) (nb R c 20 b) (KR c hc).2 (nb R c 21 d)
  -- registers of the work area kept by the field read and the unary conversion
  have Y : forall c, c < 92 -> (c < 13 \/ 21 < c) -> y7 (R + c) = y5 (R + c) := fun c hc h => by
    cases h with
    | inl v =>
      rw [K7 c hc (nb_lt _ _ (Nat.lt_trans v (Nat.le_of_ble_eq_true rfl))) (nb_lt _ _ (Nat.lt_trans v (Nat.le_of_ble_eq_true rfl)))
        (nb_lt _ _ (Nat.lt_trans v (Nat.le_of_ble_eq_true rfl)))]
      exact K6 c (Or.inl v) (nb_lt _ _ (Nat.lt_trans v (Nat.le_of_ble_eq_true rfl)))
    | inr v =>
      rw [K7 c hc (nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) v)) (nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) v))
        (nb_gt _ _ v)]
      exact K6 c (Or.inr ⟨Nat.lt_trans (Nat.le_of_ble_eq_true rfl) v, hc⟩) (nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) v))
  have VV : forall c, c < 68 -> y7 (R + 24 + c) = y5 (R + 24 + c) := fun c hc => by
    rw [Nat.add_assoc]
    exact Y (24 + c) (Nat.add_lt_add_left hc 24) (Or.inr (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 24 c)))
  have r5' : forall c, 24 + c < 92 -> Nat.beq (24 + c) 29 = false -> Nat.beq (24 + c) 87 = false ->
      Nat.beq (24 + c) 36 = false -> y5 (R + 24 + c) = [] := fun c hc d f g => by
    have g18 : 18 < 24 + c := Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (Nat.le_add_right 24 c)
    rw [Nat.add_assoc]
    exact r5 (24 + c) hc (nb_gt _ _ (Nat.lt_trans (Nat.le_of_ble_eq_true rfl) g18)) (nb_gt _ _ g18) d f g
  have l68 : forall c, Nat.ble (c + 1) 68 = true -> c < 68 := fun c h => Nat.le_of_ble_eq_true h
  have hi : forall c, Nat.ble (c + 1) 63 = true -> 24 + c < 87 := fun c h =>
    Nat.add_lt_add_left (Nat.le_of_ble_eq_true h) 24
  refine ⟨_, y7, iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ _ _ _ _ _ _ _ R2 (iruns_seq xs q _ _ _ _ _ _ _ _ R3
    (iruns_seq xs q _ _ _ _ _ _ _ _ R4 (iruns_seq xs q _ _ _ _ _ _ _ _ R5 (iruns_seq xs q _ _ _ _ _ _ _ _ R6 R7))))),
    ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, fun c a b d f g => ?_, fun c a b => ?_, ?_, ?_, ?_, ?_, ?_⟩, zK, ?_⟩
  · have c13 : j < 13 := Nat.lt_of_le_of_lt hj (Nat.le_of_ble_eq_true rfl)
    rw [Y j (Nat.lt_trans c13 (Nat.le_of_ble_eq_true rfl)) (Or.inl c13)]
    exact r5 j (Nat.lt_trans c13 (Nat.le_of_ble_eq_true rfl)) (nb_lt _ _ c13) (nb_lt _ _ (Nat.lt_trans c13 (Nat.le_of_ble_eq_true rfl)))
      (nb_lt _ _ (Nat.lt_trans c13 (Nat.le_of_ble_eq_true rfl))) (nb_lt _ _ (Nat.lt_trans c13 (Nat.le_of_ble_eq_true rfl)))
      (nb_lt _ _ (Nat.lt_trans c13 (Nat.le_of_ble_eq_true rfl)))
  · rw [K7 13 (L 13 rfl) rfl rfl rfl]; exact f0
  · rw [K7 14 (L 14 rfl) rfl rfl rfl]; exact f1
  · rw [K7 15 (L 15 rfl) rfl rfl rfl]; exact f2
  · rw [K7 16 (L 16 rfl) rfl rfl rfl]; exact f3
  · rw [K7 17 (L 17 rfl) rfl rfl rfl]; exact f4
  · rw [K7 18 (L 18 rfl) rfl rfl rfl, K6 18 (Or.inr ⟨Nat.le_of_ble_eq_true rfl, L 18 rfl⟩) rfl]; exact v18
  · exact z19
  · exact z20
  · exact z21
  · rw [Y 22 (L 22 rfl) (Or.inr (Nat.le_of_ble_eq_true rfl))]; exact r5 22 (L 22 rfl) rfl rfl rfl rfl rfl
  · rw [VV 5 (l68 5 rfl)]; exact v29
  · rw [VV 6 (l68 6 rfl)]; exact r5' 6 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl
  · rw [VV 12 (l68 12 rfl)]; exact b5
  · have c16 : c < 16 := Nat.le_of_ble_eq_true b
    rw [VV c (Nat.lt_trans c16 (Nat.le_of_ble_eq_true rfl))]
    exact r5' c (Nat.add_lt_add_left (Nat.lt_trans c16 (Nat.le_of_ble_eq_true rfl) : c < 68) 24)
      ((Found.Pnp1325.beq_off 24 c 5).trans d)
      (nb_lt _ _ (Nat.add_lt_add_left (Nat.lt_trans c16 (Nat.le_of_ble_eq_true rfl) : c < 63) 24))
      ((Found.Pnp1325.beq_off 24 c 12).trans g)
  · have c40 : 29 < 24 + c := Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl : 5 < 16) (Nat.le_of_ble_eq_true a)) 24
    rw [VV c (Nat.lt_trans (Nat.le_of_ble_eq_true b) (Nat.le_of_ble_eq_true rfl))]
    exact r5' c (Nat.lt_trans (hi c b) (Nat.le_of_ble_eq_true rfl)) (nb_gt _ _ c40) (nb_lt _ _ (hi c b))
      (nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl) (Nat.add_le_add_left (Nat.le_of_ble_eq_true a) 24)))
  · rw [VV 63 (l68 63 rfl)]; exact v87
  · rw [VV 64 (l68 64 rfl)]; exact r5' 64 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl
  · rw [VV 65 (l68 65 rfl)]; exact r5' 65 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl
  · rw [VV 66 (l68 66 rfl)]; exact r5' 66 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl
  · rw [VV 67 (l68 67 rfl)]; exact r5' 67 (Nat.le_of_ble_eq_true rfl) rfl rfl rfl
  · intro i hi' hiK
    have o := oR i hi'
    rw [k7 i (o 19 (L 19 rfl)).1 (o 20 (L 20 rfl)).1 hiK (o 21 (L 21 rfl)).1, K6o i hi', K5 i hi']

end Found.Pnp1440

#print axioms Found.Pnp1440.cp1
#print axioms Found.Pnp1440.pre_run
