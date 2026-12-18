/-
  T330 piece 1424. found/Pnp1424 -- the window record check (route (a)-2, step (viii), PNP_MAP note 91
  progress 83): WinRecAt reads the eight record fields onto their places (fldpl_run, Pnp1423), the own
  skeleton cell (ownpl_run, Pnp1421) and the two claims with their source high chunks (clmpl_run,
  Pnp1422), all on the base B = R + 16, then runs the window check (winz_run, Pnp1411). The label
  lists of the parts are bundled existentially (OwnPlE, ClmPlE, WinZE). winrec_run: from the node
  number p at R + 6, the record position l at R + 66 and empty work registers, the run ends at
  wTg Y Nn ...: at Nn when a claim entry is refused, and otherwise at Y or Nn as the window check winZ
  of the read values says).

  OwnPlE, ClmPlE, WinZE, WinRecAt, WinOut, fW, wTg, allGeB, rngFreeB; allGe_nth, outR, or_le,
    rng_nth, winrec_run.
    * WinRecAt, wTg; winrec_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1423

namespace Found.Pnp1424

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1325 (nb)
open Found.Pnp70 (bsel)
open Found.Pnp1336 (FldsAt)
open Found.Pnp1357 (fixC fldC)
open Found.Pnp1410 (winZ)
open Found.Pnp1421 (OwnPlAt ownpl_run)
open Found.Pnp1422 (tg2 ClmPlAt clmpl_run)
open Found.Pnp1423 (nthN wl fldpl_run notInB notIn_nth)

def OwnPlE (q : List IIns) (o k R e : Nat) (ps0 ps1 ps2 : List Bool) : Prop :=
  Exists fun a1 => Exists fun e1 => Exists fun a2 => Exists fun e2 => Exists fun a3 => Exists fun e3 =>
  Exists fun o1 => Exists fun o2 => Exists fun o3 => Exists fun o4 => Exists fun o5 => Exists fun o6 =>
  Exists fun o7 => Exists fun o8 => OwnPlAt q o k R a1 e1 a2 e2 a3 e3 o1 o2 o3 o4 o5 o6 o7 o8 e ps0 ps1 ps2

def ClmPlE (q : List IIns) (o k R e Nn : Nat) (c0 c1 h : List Bool) : Prop :=
  Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun m1 => Exists fun m2 => Exists fun e1 =>
  Exists fun b1 => Exists fun b2 => Exists fun b3 => Exists fun n1 => Exists fun n2 => Exists fun n3 =>
  Exists fun n4 => Exists fun e2 => Exists fun d1 => Exists fun d2 => Exists fun d3 => Exists fun p1 =>
  Exists fun p2 => Exists fun e3 => Exists fun c1' => Exists fun c2' => Exists fun c3' => Exists fun c4' =>
  ClmPlAt q o k R a1 a2 a3 m1 m2 e1 b1 b2 b3 n1 n2 n3 n4 e2 d1 d2 d3 p1 p2 e3 c1' c2' c3' c4' e Nn c0 c1 h

def WinZE (q : List IIns) (o B Y Nn : Nat) : Prop :=
  Exists fun o1 => Exists fun o2 =>
  Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 => Exists fun a6 =>
  Exists fun a7 => Exists fun a8 => Exists fun a9 =>
  Exists fun c1 => Exists fun c2 => Exists fun c3 => Exists fun c4 => Exists fun c5 => Exists fun c6 =>
  Exists fun c7 => Exists fun c8 => Exists fun c9 =>
  Exists fun b1 => Exists fun b2 => Exists fun b3 => Exists fun e1 => Exists fun e2 => Exists fun e3 =>
  Exists fun e4 => Exists fun f1 => Exists fun f2 => Exists fun f3 => Exists fun f4 => Exists fun f5 =>
  Exists fun f6 => Exists fun g1 => Exists fun g2 => Exists fun h1 => Exists fun h2 => Exists fun h3 =>
  Exists fun h4 => Exists fun d1 => Exists fun d2 => Exists fun d3 =>
  Exists fun m0 => Exists fun b1' => Exists fun b2' => Exists fun b3' => Exists fun b4' => Exists fun b5' =>
  Exists fun b6' => Exists fun b7' =>
  Found.Pnp1408.Sk0Z q o B a1 a2 a3 a4 a5 a6 a7 a8 a9 o1 Nn /\
  Found.Pnp1667.Sk1ZT q o1 (B + 14) d1 d2 d3 c1 c2 c3 c4 c5 c6 c7 c8 c9 m0 b1' b2' b3' b4' b5' b6' b7' o2 Nn /\
  Found.Pnp1407.CntZAt q o2 (B + 28) b1 b2 b3 e1 e2 e3 e4 f1 f2 f3 f4 f5 f6 g1 g2 h1 h2 h3 h4 Y Nn

structure WinRecAt (q : List IIns) (o k R e1 e2 Y Nn : Nat) (ps0 ps1 ps2 c0 c1 h : List Bool) : Prop where
  fp : FldsAt q o k (R + 63) (fun j => R + nthN wl j) 8
  op : OwnPlE q (o + 25 * 8) k R e1 ps0 ps1 ps2
  cp : ClmPlE q e1 k R e2 Nn c0 c1 h
  wz : WinZE q e2 (R + 16) Y Nn

/-- Field j of the record at position l. -/
def fW (xs : List (List Bool)) (k : Nat) (l : List Bool) (W j : Nat) : List Bool := rdL xs k (binV l + j * W) W []

/-- The end of the window record check. -/
def wTg (xs : List (List Bool)) (k Y Nn s W : Nat) (p l : List Bool) (ps0 ps1 ps2 c0 c1 h : List Bool) : Nat :=
  tg2 (bsel (winZ (rdL xs k (binV (rA c0 p)) W []) (fW xs k l W 4) (rdL xs k (binV (rA c1 p)) W []) (fW xs k l W 5)
      (rdL xs k (binV (rA ps0 p)) s []) (rdL xs k (binV (rA ps1 p)) W [])
      (rdL xs k (binV (rA h (fldC (fixC (rdL xs k (binV (rA c0 p)) W []))))) W [])
      (rdL xs k (binV (rA h (fldC (fixC (rdL xs k (binV (rA c1 p)) W []))))) W [])
      (fW xs k l W 0) (fW xs k l W 2) (fW xs k l W 1) (fW xs k l W 3) (fW xs k l W 6) (fW xs k l W 7)
      (rdL xs k (binV (rA ps2 p)) W [])) Y Nn) Nn
    (fixC (rdL xs k (binV (rA c0 p)) W [])) (fixC (rdL xs k (binV (rA c1 p)) W []))

def allGeB (c : Nat) : List Nat -> Bool
  | [] => true
  | a :: l => Nat.ble c a && allGeB c l

theorem allGe_nth (c : Nat) : forall (l : List Nat) (j : Nat), allGeB c l = true -> j < l.length -> c <= nthN l j
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => Nat.le_of_ble_eq_true (Found.Pnp1423.andT2 _ _ h).1
  | _ :: l, j + 1, h, hj => allGe_nth c l j (Found.Pnp1423.andT2 _ _ h).2 (Nat.lt_of_succ_lt_succ hj)

theorem outR (a b c d : Nat) (ha : a <= c) (hb : c < b) (hd : d < a \/ b <= d) : Nat.beq c d = false := by
  cases hd with
  | inl h => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le h ha)
  | inr h => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le hb h)

def rngFreeB (a b : Nat) : List Nat -> Bool
  | [] => true
  | d :: l => (Nat.blt d a || Nat.ble b d) && rngFreeB a b l

theorem or_le : forall (u v : Bool), (u || v) = true -> u = true \/ v = true
  | true, _, _ => Or.inl rfl
  | false, true, _ => Or.inr rfl
  | false, false, h => nomatch h

theorem rng_nth (a b c : Nat) (ha : a <= c) (hb : c < b) : forall (l : List Nat) (j : Nat), rngFreeB a b l = true ->
    j < l.length -> Nat.beq c (nthN l j) = false
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, h, _ => outR a b c _ ha hb (by
      cases or_le _ _ (Found.Pnp1423.andT2 _ _ h).1 with
      | inl u => exact Or.inl (Nat.le_of_ble_eq_true u)
      | inr v => exact Or.inr (Nat.le_of_ble_eq_true v))
  | _ :: l, j + 1, h, hj => rng_nth a b c ha hb l j (Found.Pnp1423.andT2 _ _ h).2 (Nat.lt_of_succ_lt_succ hj)

/-- The work registers after an answered window record check. -/
structure WinOut (R W s : Nat) (p l : List Bool) (x y : Nat -> List Bool) : Prop where
  lo : forall c, Nat.ble 1 c = true -> Nat.ble (c + 1) 16 = true -> Nat.beq c 5 = false -> Nat.beq c 6 = false ->
    Nat.beq c 12 = false -> y (R + c) = []
  s5 : y (R + 5) = onesL W
  s6 : y (R + 6) = p
  s12 : y (R + 12) = onesL s
  g0 : y (R + 63 + 0) = onesL W
  g1 : y (R + 63 + 1) = []
  g2 : y (R + 63 + 2) = []
  g3 : binV (y (R + 63 + 3)) = binV l + 8 * W
  g4 : y (R + 63 + 4) = []
  fr : forall i, i < R \/ R + 68 <= i -> y i = x i

/-- The window record check. -/
theorem winrec_run (xs : List (List Bool)) (q : List IIns) (o k R e1 e2 Y Nn : Nat) (ps0 ps1 ps2 c0 c1 h : List Bool)
    (he : WinRecAt q o k R e1 e2 Y Nn ps0 ps1 ps2 c0 c1 h) (s W : Nat) (p l : List Bool) (x : Nat -> List Bool)
    (g1 : x (R + 1) = []) (g2 : x (R + 2) = []) (g3 : x (R + 3) = []) (g4 : x (R + 4) = [])
    (h5 : x (R + 5) = onesL W) (h6 : x (R + 6) = p) (h7 : x (R + 7) = []) (h8 : x (R + 8) = [])
    (h9 : x (R + 9) = []) (h10 : x (R + 10) = []) (h11 : x (R + 11) = []) (h12 : x (R + 12) = onesL s)
    (h13 : x (R + 13) = []) (h14 : x (R + 14) = []) (h15 : x (R + 15) = [])
    (hB : forall c, Nat.ble 16 c = true -> Nat.ble (c + 1) 63 = true -> x (R + c) = [])
    (f0 : x (R + 63 + 0) = onesL W) (f1 : x (R + 63 + 1) = []) (f2 : x (R + 63 + 2) = []) (f3 : x (R + 63 + 3) = l)
    (f4 : x (R + 63 + 4) = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (wTg xs k Y Nn s W p l ps0 ps1 ps2 c0 c1 h) y /\
      (forall f0 f1, fixC (rdL xs k (binV (rA c0 p)) W []) = some f0 -> fixC (rdL xs k (binV (rA c1 p)) W []) = some f1 ->
        WinOut R W s p l x y) := by
  have hO : forall i c, c < 68 -> (i < R \/ R + 68 <= i) -> Nat.beq i (R + c) = false := fun i c hc hi => by
    cases hi with
    | inl u => exact Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le u (Nat.le_add_right R c))
    | inr u => exact Found.Pnp1305.nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) u)
  have hO50 : forall i, (i < R \/ R + 68 <= i) -> (i < R \/ R + 50 <= i) := fun i hi => by
    cases hi with
    | inl u => exact Or.inl u
    | inr u => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 50 <= 68) R) u)
  have hO16 : forall i, (i < R \/ R + 68 <= i) -> (i < R + 16 \/ R + 16 + 47 <= i) := fun i hi => by
    cases hi with
    | inl u => exact Or.inl (Nat.lt_of_lt_of_le u (Nat.le_add_right R 16))
    | inr u => exact Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 63 <= 68) R) u)
  have hG : forall c j, c < 63 -> Nat.beq (R + c) (R + 63 + j) = false := fun c j hc =>
    Found.Pnp1305.nb_lt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc R) (Nat.le_add_right _ j))
  obtain ⟨N1, y1, _, R1, fa0, fa1, fa2, fa3, fa4, yd, yk⟩ := fldpl_run xs q o k R W he.fp l x f0 f1 f2 f3 f4
    (fun j hj => hB _ (Nat.ble_eq_true_of_le (allGe_nth 16 wl j rfl hj)) (Nat.ble_eq_true_of_le (Found.Pnp1423.nthN_bd 63 wl j rfl hj)))
  have F1 : forall c, c < 63 -> (forall j, j < 8 -> Nat.beq c (nthN wl j) = false) -> y1 (R + c) = x (R + c) :=
    fun c hc hn => yk (R + c) (fun j _ => hG c j hc) (fun j hj => nb R c (nthN wl j) (hn j hj))
  have F1n : forall c, c < 63 -> notInB c wl = true -> y1 (R + c) = x (R + c) := fun c hc hn =>
    F1 c hc (fun j hj => notIn_nth c wl j hn hj)
  have lt63 : forall c, Nat.ble (c + 1) 63 = true -> c < 63 := fun c h => Nat.le_of_ble_eq_true h
  have E : forall c, Nat.ble (c + 1) 63 = true -> notInB c wl = true -> forall v, x (R + c) = v -> y1 (R + c) = v :=
    fun c hc hn v hv => (F1n c (lt63 c hc) hn).trans hv
  have EB : forall c, Nat.ble 16 c = true -> Nat.ble (c + 1) 63 = true -> notInB c wl = true -> y1 (R + c) = [] :=
    fun c h1 h2 hn => E c h2 hn [] (hB c h1 h2)
  obtain ⟨a1, b1, a2, b2, a3, b3, q1, q2, q3, q4, q5, q6, q7, q8, hop⟩ := he.op
  have K1 : forall i, (i < R \/ R + 68 <= i) -> y1 i = x i := fun i hi =>
    yk i (fun j hj => by rw [Nat.add_assoc]; exact hO i (63 + j) (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) 63) hi)
      (fun j hj => hO i _ (Nat.lt_trans (Found.Pnp1423.nthN_bd 63 wl j rfl hj) (Nat.le_of_ble_eq_true rfl)) hi)
  obtain ⟨N2, y2, R2, o19, o32, o20, o34, o44, o49, d13, d14, d15, o1, o2, o3, o4, o7, o8, o5, o12, o6, o9, oc, oF⟩ :=
    ownpl_run xs q (o + 25 * 8) k R a1 b1 a2 b2 a3 b3 q1 q2 q3 q4 q5 q6 q7 q8 e1 ps0 ps1 ps2 hop s W p y1
      (E 1 rfl rfl _ g1) (E 2 rfl rfl _ g2) (E 3 rfl rfl _ g3) (E 4 rfl rfl _ g4) (E 5 rfl rfl _ h5) (E 12 rfl rfl _ h12)
      (E 6 rfl rfl _ h6) (E 7 rfl rfl _ h7) (E 8 rfl rfl _ h8) (E 13 rfl rfl _ h13) (E 14 rfl rfl _ h14)
      (E 15 rfl rfl _ h15) (EB 19 rfl rfl rfl) (EB 20 rfl rfl rfl) (EB 32 rfl rfl rfl) (EB 34 rfl rfl rfl)
      (EB 44 rfl rfl rfl) (EB 49 rfl rfl rfl)
  obtain ⟨d1, d2, d3, m1, m2, n1, r1, r2, r3, s1, s2, s3, s4, t2, u1, u2, u3, v1, v2, w3, c1', c2', c3', c4', hcp⟩ := he.cp
  obtain ⟨N3, y3, R3, okc⟩ := clmpl_run xs q e1 k R d1 d2 d3 m1 m2 n1 r1 r2 r3 s1 s2 s3 s4 t2 u1 u2 u3 v1 v2 w3
      c1' c2' c3' c4' e2 Nn c0 c1 h hcp W p y2 o1 o2 o3 o4 o5 o6 o7 o8
      ((o9 9 rfl rfl).trans (E 9 rfl rfl _ h9)) ((o9 10 rfl rfl).trans (E 10 rfl rfl _ h10))
      ((o9 11 rfl rfl).trans (E 11 rfl rfl _ h11))
      ((oc 16 rfl rfl rfl rfl rfl rfl rfl).trans (EB 16 rfl rfl rfl)) ((oc 18 rfl rfl rfl rfl rfl rfl rfl).trans (EB 18 rfl rfl rfl))
      ((oc 30 rfl rfl rfl rfl rfl rfl rfl).trans (EB 30 rfl rfl rfl)) ((oc 33 rfl rfl rfl rfl rfl rfl rfl).trans (EB 33 rfl rfl rfl))
  have R12 := iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2
  unfold wTg
  cases hf0 : fixC (rdL xs k (binV (rA c0 p)) W []) with
  | none =>
    rw [hf0] at R3
    exact ⟨_, y3, iruns_seq xs q _ _ _ _ _ _ _ _ R12 R3, fun _ _ h' => nomatch h'⟩
  | some f0 =>
    cases hf1 : fixC (rdL xs k (binV (rA c1 p)) W []) with
    | none =>
      rw [hf0, hf1] at R3
      exact ⟨_, y3, iruns_seq xs q _ _ _ _ _ _ _ _ R12 R3, fun _ _ _ h' => nomatch h'⟩
    | some f1 =>
      rw [hf0, hf1] at R3
      obtain ⟨c16, c18, c30, c33, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, cc, cF⟩ := okc f0 f1 hf0 hf1
      -- registers of the window check that only the fields wrote
      have FV : forall c j, Nat.ble 12 c = true -> Nat.beq c 16 = false -> Nat.beq c 18 = false -> Nat.beq c 30 = false ->
          Nat.beq c 33 = false -> Nat.ble 16 c = true -> Nat.beq c 19 = false -> Nat.beq c 20 = false ->
          Nat.beq c 32 = false -> Nat.beq c 34 = false -> Nat.beq c 44 = false -> Nat.beq c 49 = false ->
          j < 8 -> nthN wl j = c -> y3 (R + c) = rdL xs k (binV l + j * W) W [] :=
        fun c j a b d e f g u v w z t t' hj hc => by
          rw [cc c a b d e f, oc c g u v w z t t', <- hc]
          exact yd j hj
      have Z : forall a b c, a <= c -> c < b -> Nat.ble 16 a = true -> Nat.ble b 63 = true -> rngFreeB a b wl = true ->
          rngFreeB a b [16, 18, 30, 33, 19, 20, 32, 34, 44, 49] = true -> y3 (R + c) = [] := fun a b c ha hb h16 h63 hw hT => by
        have T : forall i, i < 10 -> Nat.beq c (nthN [16, 18, 30, 33, 19, 20, 32, 34, 44, 49] i) = false :=
          fun i hi => rng_nth a b c ha hb _ i hT hi
        have c16' : Nat.ble 16 c = true := Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true h16) ha)
        have c12' : Nat.ble 12 c = true := Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 12 <= 16) (Nat.le_of_ble_eq_true c16'))
        have c63 : c < 63 := Nat.lt_of_lt_of_le hb (Nat.le_of_ble_eq_true h63)
        rw [cc c c12' (T 0 (Nat.le_of_ble_eq_true rfl)) (T 1 (Nat.le_of_ble_eq_true rfl)) (T 2 (Nat.le_of_ble_eq_true rfl))
            (T 3 (Nat.le_of_ble_eq_true rfl)),
          oc c c16' (T 4 (Nat.le_of_ble_eq_true rfl)) (T 5 (Nat.le_of_ble_eq_true rfl)) (T 6 (Nat.le_of_ble_eq_true rfl))
            (T 7 (Nat.le_of_ble_eq_true rfl)) (T 8 (Nat.le_of_ble_eq_true rfl)) (T 9 (Nat.le_of_ble_eq_true rfl)),
          F1 c c63 (fun j hj => rng_nth a b c ha hb wl j hw hj)]
        exact hB c c16' (Nat.ble_eq_true_of_le c63)
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, x1, x2, x3, x4, x5, x6, x7, x8, x9, z1, z2, z3, z4, z5, z6,
        z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, zd1, zd2, zd3, zm0, zb1, zb2, zb3, zb4, zb5, zb6, zb7, G0, G1, G2⟩ := he.wz
      obtain ⟨N4, y4, R4, wF⟩ := Found.Pnp1411.winz_run xs q e2 (R + 16) w1 w2 Y Nn w3 w4 w5 w6 w7 w8 w9 w10 w11
        x1 x2 x3 x4 x5 x6 x7 x8 x9 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 zd1 zd2 zd3 zm0 zb1 zb2 zb3 zb4 zb5 zb6 zb7 G0 G1 G2
        (rdL xs k (binV (rA c0 p)) W []) (fW xs k l W 4) (rdL xs k (binV (rA c1 p)) W []) (fW xs k l W 5)
        (rdL xs k (binV (rA ps0 p)) s []) (rdL xs k (binV (rA ps1 p)) W []) (rdL xs k (binV (rA h f0)) W [])
        (rdL xs k (binV (rA h f1)) W []) (fW xs k l W 0) (fW xs k l W 2) (fW xs k l W 1) (fW xs k l W 3)
        (fW xs k l W 6) (fW xs k l W 7) (rdL xs k (binV (rA ps2 p)) W []) y3
        c16 (FV 17 4 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl) c18
        ((cc 19 rfl rfl rfl rfl rfl).trans o19) ((cc 20 rfl rfl rfl rfl rfl).trans o20)
        (FV 21 0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl)
        c30 (FV 31 5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl)
        ((cc 32 rfl rfl rfl rfl rfl).trans o32) c33 ((cc 34 rfl rfl rfl rfl rfl).trans o34)
        (FV 35 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl)
        ((cc 44 rfl rfl rfl rfl rfl).trans o44)
        (FV 45 1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl)
        (FV 46 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl)
        (FV 47 6 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl)
        (FV 48 7 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (Nat.le_of_ble_eq_true rfl) rfl)
        ((cc 49 rfl rfl rfl rfl rfl).trans o49)
        (fun kk h6' h14' => by
          rw [Nat.add_assoc]
          exact Z 22 30 (16 + kk) (Nat.add_le_add_left (Nat.le_of_ble_eq_true h6') 16)
            (Nat.add_lt_add_left (Nat.le_of_ble_eq_true h14') 16) rfl rfl rfl rfl)
        (fun kk h6' h14' => by
          rw [Nat.add_assoc, Nat.add_assoc]
          exact Z 36 44 (16 + (14 + kk)) (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_of_ble_eq_true h6') 14) 16)
            (Nat.add_lt_add_left (Nat.add_lt_add_left (Nat.le_of_ble_eq_true h14') 14) 16) rfl rfl rfl rfl)
        (fun kk h6' h19' => by
          rw [Nat.add_assoc, Nat.add_assoc]
          exact Z 50 63 (16 + (28 + kk)) (Nat.add_le_add_left (Nat.add_le_add_left h6' 28) 16)
            (Nat.add_lt_add_left (Nat.add_lt_add_left h19' 28) 16) rfl rfl rfl rfl)
      have W16 : forall c, c < 16 -> y4 (R + c) = y3 (R + c) := fun c hc => wF _ (Or.inl (Nat.add_lt_add_left hc R))
      have WG : forall j, y4 (R + 63 + j) = y1 (R + 63 + j) := fun j => by
        have u : R + 50 <= R + 63 + j := Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 50 <= 63) R) (Nat.le_add_right _ j)
        rw [wF _ (Or.inr (Nat.le_add_right (R + 63) j)), cF _ (Or.inr u), oF _ (Or.inr u)]
      have C12 : forall c, 12 <= c -> c < 16 -> y4 (R + c) = y2 (R + c) := fun c h1 h2 => by
        rw [W16 c h2]
        exact cc c (Nat.ble_eq_true_of_le h1) (Found.Pnp1305.nb_lt _ _ h2) (Found.Pnp1305.nb_lt _ _ (Nat.lt_trans h2 (Nat.le_of_ble_eq_true rfl)))
          (Found.Pnp1305.nb_lt _ _ (Nat.lt_trans h2 (Nat.le_of_ble_eq_true rfl))) (Found.Pnp1305.nb_lt _ _ (Nat.lt_trans h2 (Nat.le_of_ble_eq_true rfl)))
      refine ⟨_, y4, iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ R12 R3) R4, fun _ _ _ _ => ?_⟩
      exact {
        lo := fun c a b d e f => by
          cases c with
          | zero => nomatch a
          | succ c => cases c with
            | zero => rw [W16 1 (Nat.le_of_ble_eq_true rfl)]; exact v1
            | succ c => cases c with
              | zero => rw [W16 2 (Nat.le_of_ble_eq_true rfl)]; exact v2
              | succ c => cases c with
                | zero => rw [W16 3 (Nat.le_of_ble_eq_true rfl)]; exact v3
                | succ c => cases c with
                  | zero => rw [W16 4 (Nat.le_of_ble_eq_true rfl)]; exact v4
                  | succ c => cases c with
                    | zero => nomatch d
                    | succ c => cases c with
                      | zero => nomatch e
                      | succ c => cases c with
                        | zero => rw [W16 7 (Nat.le_of_ble_eq_true rfl)]; exact v7
                        | succ c => cases c with
                          | zero => rw [W16 8 (Nat.le_of_ble_eq_true rfl)]; exact v8
                          | succ c => cases c with
                            | zero => rw [W16 9 (Nat.le_of_ble_eq_true rfl)]; exact v9
                            | succ c => cases c with
                              | zero => rw [W16 10 (Nat.le_of_ble_eq_true rfl)]; exact v10
                              | succ c => cases c with
                                | zero => rw [W16 11 (Nat.le_of_ble_eq_true rfl)]; exact v11
                                | succ c => cases c with
                                  | zero => nomatch f
                                  | succ c => cases c with
                                    | zero => rw [C12 13 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact d13
                                    | succ c => cases c with
                                      | zero => rw [C12 14 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact d14
                                      | succ c => cases c with
                                        | zero => rw [C12 15 (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)]; exact d15
                                        | succ c =>
                                          have hb : c + 17 <= 16 := Nat.le_of_ble_eq_true b
                                          have h17 : Nat.ble 17 16 = true := Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_add_left 17 c) hb)
                                          exact Bool.noConfusion h17
        s5 := by rw [W16 5 (Nat.le_of_ble_eq_true rfl)]; exact v5
        s6 := by rw [W16 6 (Nat.le_of_ble_eq_true rfl)]; exact v6
        s12 := by rw [C12 12 (Nat.le_refl 12) (Nat.le_of_ble_eq_true rfl)]; exact o12
        g0 := (WG 0).trans fa0
        g1 := (WG 1).trans fa1
        g2 := (WG 2).trans fa2
        g3 := by rw [WG 3]; exact fa3
        g4 := (WG 4).trans fa4
        fr := fun i hi => by rw [wF i (hO16 i hi), cF i (hO50 i hi), oF i (hO50 i hi)]; exact K1 i hi }

end Found.Pnp1424

#print axioms Found.Pnp1424.allGe_nth
#print axioms Found.Pnp1424.outR
#print axioms Found.Pnp1424.or_le
#print axioms Found.Pnp1424.rng_nth
#print axioms Found.Pnp1424.winrec_run
