/-
  T330 piece 1596. found/Pnp1596 -- the readout loop with pre-checks (route (a)-2, PNP_MAP note 91
  progress 236). The pre-check co_run (Pnp1591) runs before each readout gadget OutAtC (Pnp1361), on the
  readout field block G = R + 13 whose pointer R + 16 is oC p0 w r, with the sources R + 24 + 12
  (supply), R + 24 + 5 (width) and R + 24 + 6 (node) of the ready state. A passed pre-check leaves every
  register as it was (the block B .. B + 25 is empty before and after, the field block is restored), so
  the readout invariant OIC (Pnp1362) is untouched and the readout runs as before.
  coRd: the Boolean pre-check of readout record r. OutAllCo: for each r < T, CoE (Pnp1594) from o + D r
  to a label e, then OutAtC from e to o + D (r + 1). out_allCo: from OIC 0 the loop reaches o + D T with
  OIC T and coRd true for every r < T, or leaves to Nn.

  iruns_same, co_same, coRd, co_oic, OutAllCo, out_stepCo, out_allCo.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1594
import found.Pnp1362

namespace Found.Pnp1596

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1339 (fldA below)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt)
open Found.Pnp1341 (sep below2)
open Found.Pnp1361 (okOC OutAtC out_runC)
open Found.Pnp1362 (oC OIC e_oC)
open Found.Pnp1588 (coB)
open Found.Pnp1594 (CoE le_ex)

/-- A run whose end state agrees with its start state everywhere. -/
theorem iruns_same (xs : List (List Bool)) (q : List IIns) (n o o' : Nat) (x y : Nat -> List Bool)
    (h : IRuns xs q n o x o' y) (e : forall i, y i = x i) : IRuns xs q n o x o' x :=
  ⟨h.1, fun i => (h.2 i).trans (e i)⟩

/-- After a passed pre-check every register is as before. -/
theorem co_same (R B : Nat) (x y : Nat -> List Bool)
    (xB : forall i, B <= i -> i < B + 26 -> x i = []) (zB : forall m, m < 26 -> y (B + m) = [])
    (gG : forall j, j <= 4 -> y (R + 13 + j) = x (R + 13 + j))
    (fr : forall i, (i < B \/ B + 26 <= i) -> (forall j, j <= 4 -> Nat.beq i (R + 13 + j) = false) -> y i = x i) :
    forall i, y i = x i := by
  intro i
  have bo : (i < B \/ B + 26 <= i) -> y i = x i := fun hb => by
    cases Nat.lt_or_ge i (R + 13) with
    | inl u => exact fr i hb (fun j _ => nb_lt _ _ (Nat.lt_of_lt_of_le u (Nat.le_add_right (R + 13) j)))
    | inr u =>
      cases Nat.lt_or_ge i (R + 13 + 5) with
      | inl v =>
        obtain ⟨m, e⟩ := le_ex (R + 13) i u
        rw [e] at v
        rw [e]
        exact gG m (Nat.le_of_lt_succ (Nat.lt_of_add_lt_add_left v))
      | inr v => exact fr i hb (fun j hj => nb_gt _ _ (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) (R + 13)) v))
  cases Nat.lt_or_ge i B with
  | inl u => exact bo (Or.inl u)
  | inr u =>
    cases Nat.lt_or_ge i (B + 26) with
    | inr v => exact bo (Or.inr v)
    | inl v =>
      obtain ⟨m, e⟩ := le_ex B i u
      rw [e] at v
      rw [e, zB m (Nat.lt_of_add_lt_add_left v)]
      exact (xB (B + m) (Nat.le_add_right B m) (e ▸ v)).symm

/-- The pre-check of readout record r. -/
def coRd (xs : List (List Bool)) (k s w W p0 : Nat) (Q0 Q1 Cl : Nat -> List Bool) (jv : List Bool) (r : Nat) : Bool :=
  coB xs k s W (Q0 r) (Q1 r) (fldA xs k (oC p0 w r) w 0) (fldA xs k (oC p0 w r) w 1) jv
    (rdL xs k (binV (rA (Cl r) jv)) W [])

/-- Registers at or above R + 24 are outside the readout window and the simulated registers. -/
theorem hi_out (T R X : Nat) (hR : 3 * T + 1 <= R) (hX : R + 24 <= X) :
    (forall j, j <= 23 -> Nat.beq X (R + j) = false) /\
    (forall r', r' < T -> Nat.beq X r' = false /\ Nat.beq X (Ab T r') = false /\ Nat.beq X (Be T r') = false) :=
  ⟨fun _ hj => nb_gt _ _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) R) hX),
   fun r' hr' =>
    have b := below2 T R r' hr' hR
    have lX : R <= X := Nat.le_trans (Nat.le_add_right R 24) hX
    ⟨nb_gt _ _ (Nat.lt_of_lt_of_le b.1 lX), nb_gt _ _ (Nat.lt_of_lt_of_le b.2.1 lX),
     nb_gt _ _ (Nat.lt_of_lt_of_le b.2.2 lX)⟩⟩

/-- The pre-check of readout record r keeps the readout state. -/
theorem co_oic (xs : List (List Bool)) (q : List IIns) (o k R B T Nn e m w W p0 s : Nat)
    (psCF psF : Nat -> List Bool) (jv : List Bool) (c x0 : Nat -> List Bool) (ps0 qa1 psC : List Bool)
    (hco : CoE q o k R B Nn e ps0 qa1 psC) (hR : 3 * T + 1 <= R) (hRB : R + 92 <= B)
    (s12 : x0 (R + 24 + 12) = onesL s) (s5 : x0 (R + 24 + 5) = onesL W) (s6 : x0 (R + 24 + 6) = jv)
    (hB0 : forall i, B <= i -> i < B + 26 -> x0 i = [])
    (r : Nat) (x : Nat -> List Bool) (hI : OIC xs k R T m w W p0 psCF psF jv c x0 r x) :
    Exists fun N => Exists fun y =>
      IRuns xs q N o x (bsel (coB xs k s W ps0 qa1 (fldA xs k (oC p0 w r) w 0) (fldA xs k (oC p0 w r) w 1) jv
        (rdL xs k (binV (rA psC jv)) W [])) e Nn) y /\
      (coB xs k s W ps0 qa1 (fldA xs k (oC p0 w r) w 0) (fldA xs k (oC p0 w r) w 1) jv
        (rdL xs k (binV (rA psC jv)) W []) = true -> forall i, y i = x i) := by
  obtain ⟨_, _, _, I4, I5, I6, I7, _, I9, _, _, _, _, _, I11⟩ := hI
  obtain ⟨b1, b2, b3, e1, c1, c2, e2, a1, f1, a2, f2, a3, f3, Y', Y2, E3, d1, d2, d3, o4, e5, E4, h1, g1, h2, g2, h3,
    u1, u2, u3, mm, r1, r0, r2, r3, n1, r4, n2, r5, r6, n3, h1', g1', h2', g2', h3', u1', u2', u3', mm', ps1, ps2,
    qa0, qa2, qb0, qb2, he1, he2, he3, he4, he5, hE4⟩ := hco
  have kx : forall X, R + 24 <= X -> x X = x0 X := fun X hX =>
    I11 X (hi_out T R X hR hX).1 (hi_out T R X hR hX).2
  have l24 : forall c, R + 24 <= R + 24 + c := fun c => Nat.le_add_right (R + 24) c
  have lB : forall i, B <= i -> R + 24 <= i := fun i h =>
    Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble 24 92 = true)) R) hRB) h
  have xB : forall i, B <= i -> i < B + 26 -> x i = [] := fun i h1 h2 => (kx i (lB i h1)).trans (hB0 i h1 h2)
  have lt92 : forall X, X < R + 92 -> X < B \/ B + 26 <= X := fun X h => Or.inl (Nat.lt_of_lt_of_le h hRB)
  have w24 : forall c, Nat.ble (c + 1) 68 = true -> R + 24 + c < R + 92 := fun c hc =>
    Nat.add_lt_add_left (Nat.le_of_ble_eq_true hc) (R + 24)
  have hGB : R + 13 + 5 <= B \/ B + 26 <= R + 13 :=
    Or.inl (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true (rfl : Nat.ble 18 92 = true)) R) hRB)
  have nb := Found.Pnp1325.nb
  obtain ⟨N, y, Rr, fin⟩ := Found.Pnp1591.co_run xs q o k (R + 13) B (R + 24 + 12) (R + 24 + 5) (R + 24 + 6) Nn
    b1 b2 b3 e1 c1 c2 e2 a1 f1 a2 f2 a3 f3 Y' Y2 E3 ps0 ps1 ps2 d1 d2 d3 o4 e5 E4 h1 g1 h2 g2 h3 u1 u2 u3 mm
    qa0 qa1 qa2 r1 r0 r2 r3 n1 r4 n2 r5 r6 n3 h1' g1' h2' g2' h3' u1' u2' u3' mm' psC qb0 qb2 he1 he2 he3 he4 he5 hGB
    (lt92 _ (w24 12 rfl)) (lt92 _ (w24 5 rfl)) (lt92 _ (w24 6 rfl))
    (nb (R + 24) 5 12 rfl) (nb (R + 24) 6 12 rfl) (nb (R + 24) 6 5 rfl)
    (fun j hj => Found.Pnp1592.gb R _ j hj (Found.Pnp1592.le24 R 12))
    (fun j hj => Found.Pnp1592.gb R _ j hj (Found.Pnp1592.le24 R 5))
    (fun j hj => Found.Pnp1592.gb R _ j hj (Found.Pnp1592.le24 R 6))
    s W w (x (R + 16)) jv x I4 I5 I6 rfl I7
    ((kx _ (l24 12)).trans s12) ((kx _ (l24 5)).trans s5) ((kx _ (l24 6)).trans s6) xB
  rw [I9] at Rr fin
  rw [hE4] at Rr
  refine ⟨N, y, Rr, fun hc => ?_⟩
  obtain ⟨zB, gG, fr⟩ := fin hc
  exact co_same R B x y xB zB gG fr

/-- The readouts of all registers, each after its pre-check. -/
def OutAllCo (q : List IIns) (o D k R B T Nn : Nat) (psCF psF Q0 Q1 Cl : Nat -> List Bool) : Prop :=
  forall r, r < T -> Exists fun e => CoE q (o + D * r) k R B Nn e (Q0 r) (Q1 r) (Cl r) /\
    Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 =>
    Exists fun a6 => Exists fun a7 => Exists fun a8 => Exists fun a9 => Exists fun a10 => Exists fun a11 =>
    Exists fun a12 => Exists fun a13 => Exists fun a14 =>
    OutAtC q e k R r T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 (o + D * (r + 1)) Nn (psCF r) (psF r)

/-- One readout with its pre-check keeps the invariant. -/
theorem out_stepCo (xs : List (List Bool)) (q : List IIns) (o D k R B T Nn m w W p0 s : Nat)
    (psCF psF Q0 Q1 Cl : Nat -> List Bool) (jv : List Bool) (c x0 : Nat -> List Bool)
    (he : OutAllCo q o D k R B T Nn psCF psF Q0 Q1 Cl) (hR : 3 * T + 1 <= R) (hRB : R + 92 <= B)
    (s12 : x0 (R + 24 + 12) = onesL s) (s5 : x0 (R + 24 + 5) = onesL W) (s6 : x0 (R + 24 + 6) = jv)
    (hB0 : forall i, B <= i -> i < B + 26 -> x0 i = [])
    (r : Nat) (x : Nat -> List Bool) (hr : r < T) (hI : OIC xs k R T m w W p0 psCF psF jv c x0 r x) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N (o + D * r) x (o + D * (r + 1)) y /\ OIC xs k R T m w W p0 psCF psF jv c x0 (r + 1) y /\
          coRd xs k s w W p0 Q0 Q1 Cl jv r = true) \/
        IRuns xs q N (o + D * r) x Nn y := by
  obtain ⟨e, hco, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hout⟩ := he r hr
  obtain ⟨N1, y1, R1, S1⟩ := co_oic xs q (o + D * r) k R B T Nn e m w W p0 s psCF psF jv c x0 (Q0 r) (Q1 r) (Cl r)
    hco hR hRB s12 s5 s6 hB0 r x hI
  cases hv : coRd xs k s w W p0 Q0 Q1 Cl jv r with
  | false =>
    unfold coRd at hv
    rw [hv] at R1
    exact ⟨N1, y1, Or.inr R1⟩
  | true =>
    have hv' := hv
    unfold coRd at hv'
    rw [hv'] at R1
    have R1x : IRuns xs q N1 (o + D * r) x e x := iruns_same xs q N1 _ _ x y1 R1 (S1 hv')
    obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, J1, J2, J3, J4, J5, I11⟩ := hI
    obtain ⟨x0r, x0c⟩ := I2 r (Nat.le_refl r) hr
    obtain ⟨N, y, _, RN, okN⟩ := out_runC xs q e k R r T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
      (o + D * (r + 1)) Nn (psCF r) (psF r) hout hr hR w W m (x (R + 16)) jv (c r) x
      (I3 0 (Nat.zero_le _)) (I3 1 (Nat.le_of_ble_eq_true rfl)) (I3 2 (Nat.le_of_ble_eq_true rfl))
      (I3 3 (Nat.le_of_ble_eq_true rfl)) (I3 4 (Nat.le_of_ble_eq_true rfl)) (I3 5 (Nat.le_of_ble_eq_true rfl))
      (I3 6 (Nat.le_of_ble_eq_true rfl)) (I3 7 (Nat.le_of_ble_eq_true rfl)) (I3 8 (Nat.le_of_ble_eq_true rfl))
      (I3 9 (Nat.le_of_ble_eq_true rfl)) (I3 10 (Nat.le_of_ble_eq_true rfl)) (I3 11 (Nat.le_refl 11))
      I4 I5 I6 rfl I7 I8 J1 J2 J3 J4 J5 x0r x0c
    rw [I9] at RN okN
    cases hok : okOC xs k (oC p0 w r) w W (psCF r) (psF r) jv (c r) with
    | false =>
      rw [hok] at RN
      exact ⟨_, y, Or.inr (iruns_seq xs q _ _ _ _ _ _ _ _ R1x RN)⟩
    | true =>
      rw [hok] at RN
      obtain ⟨y11, yr, ya, yb, yp, y13, y18, y14, y15, y17, w19, w20, w21, w22, w23, kN⟩ := okN hok
      have keep : forall a, a < R -> Nat.beq a r = false -> Nat.beq a (Ab T r) = false -> Nat.beq a (Be T r) = false ->
          y a = x a := fun a h h1 h2 h3 => kN a (fun j _ => below R a j h) h1 h2 h3
      refine ⟨_, y, Or.inl ⟨iruns_seq xs q _ _ _ _ _ _ _ _ R1x RN,
        ⟨?_, ?_, y11, y13, y14, y15, y17, y18, ?_, w19, w20, w21, w22, w23, ?_⟩, rfl⟩⟩
      · intro r' hr'
        cases Nat.lt_or_ge r' r with
        | inl hlt =>
          have hT : r' < T := Nat.lt_trans hlt hr
          obtain ⟨s1, s2, s3⟩ := sep T r r' hr hT (Or.inl hlt)
          obtain ⟨rR', aR', bR'⟩ := below2 T R r' hT hR
          obtain ⟨c0, c1, c2, c3⟩ := I1 r' hlt
          refine ⟨c0, by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, ?_, ?_⟩
          · rw [keep _ aR' s2.1 s2.2.1 s2.2.2]; exact c2
          · rw [keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c3
        | inr hge =>
          have he' : r' = r := Nat.le_antisymm (Nat.le_of_lt_succ hr') hge
          rw [he']
          exact ⟨hok, yr, ya, yb⟩
      · intro r' h1 h2
        have hlt : r < r' := h1
        obtain ⟨s1, s2, s3⟩ := sep T r r' hr h2 (Or.inr hlt)
        obtain ⟨rR', aR', bR'⟩ := below2 T R r' h2 hR
        obtain ⟨c1, c2⟩ := I2 r' (Nat.le_of_lt hlt) h2
        refine ⟨by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, ?_⟩
        rw [keep _ aR' s2.1 s2.2.1 s2.2.2, keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c2
      · rw [yp, e_oC]
      · intro i hi hT
        obtain ⟨t1, t2, t3⟩ := hT r hr
        rw [kN i hi t1 t2 t3]; exact I11 i hi hT

/-- The readouts of all registers, each after its pre-check. -/
theorem out_allCo (xs : List (List Bool)) (q : List IIns) (o D k R B T Nn m w W p0 s : Nat)
    (psCF psF Q0 Q1 Cl : Nat -> List Bool) (jv : List Bool) (c x0 : Nat -> List Bool)
    (he : OutAllCo q o D k R B T Nn psCF psF Q0 Q1 Cl) (hR : 3 * T + 1 <= R) (hRB : R + 92 <= B)
    (s12 : x0 (R + 24 + 12) = onesL s) (s5 : x0 (R + 24 + 5) = onesL W) (s6 : x0 (R + 24 + 6) = jv)
    (hB0 : forall i, B <= i -> i < B + 26 -> x0 i = [])
    (x : Nat -> List Bool) (h0 : OIC xs k R T m w W p0 psCF psF jv c x0 0 x) :
    forall n, n <= T -> Exists fun N => Exists fun y =>
      (IRuns xs q N o x (o + D * n) y /\ OIC xs k R T m w W p0 psCF psF jv c x0 n y /\
          forall r, r < n -> coRd xs k s w W p0 Q0 Q1 Cl jv r = true) \/
        IRuns xs q N o x Nn y
  | 0, _ => ⟨0, x, Or.inl ⟨⟨rfl, fun _ => rfl⟩, h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | n + 1, hn => by
    obtain ⟨N1, y1, H⟩ := out_allCo xs q o D k R B T Nn m w W p0 s psCF psF Q0 Q1 Cl jv c x0 he hR hRB s12 s5 s6 hB0
      x h0 n (Nat.le_of_succ_le hn)
    cases H with
    | inr h => exact ⟨N1, y1, Or.inr h⟩
    | inl h =>
      obtain ⟨R1, I1, C1⟩ := h
      obtain ⟨N2, y2, H2⟩ := out_stepCo xs q o D k R B T Nn m w W p0 s psCF psF Q0 Q1 Cl jv c x0 he hR hRB
        s12 s5 s6 hB0 n y1 hn I1
      cases H2 with
      | inr h2 => exact ⟨_, y2, Or.inr (iruns_seq xs q _ _ _ _ _ _ _ _ R1 h2)⟩
      | inl h2 =>
        obtain ⟨R2, I2, c2⟩ := h2
        refine ⟨_, y2, Or.inl ⟨iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, I2, fun r hr => ?_⟩⟩
        cases Nat.lt_or_ge r n with
        | inl u => exact C1 r u
        | inr u =>
          have e : r = n := Nat.le_antisymm (Nat.le_of_lt_succ hr) u
          rw [e]; exact c2

end Found.Pnp1596

#print axioms Found.Pnp1596.iruns_same
#print axioms Found.Pnp1596.co_same
#print axioms Found.Pnp1596.hi_out
#print axioms Found.Pnp1596.co_oic
#print axioms Found.Pnp1596.out_stepCo
#print axioms Found.Pnp1596.out_allCo
