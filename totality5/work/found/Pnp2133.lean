/-
  T330 piece 2133. found/Pnp2133 -- the loop of the J test (route (a)-2, concrete checker H10 step (v),
  part (E6) F5 (b)). The cone test asks whether a number v is one of the nJ node fields of width W written
  in string k from position P (jAny, Pnp1466). JLoopAt pops a counter, reads the next field into D
  (FldAtS, Pnp1337, pointer in G + 3), compares D with X both ways (LtCpAt, Pnp2123, scratch G + 1, G + 4,
  G + 2), and either goes to the hit exit (equal) or clears D and repeats. jloop_run: from field i on with
  c fields left, the run ends at hit when one of these fields equals v (anyR) and at F0 otherwise, keeping
  every register outside the G group, D and the counter. jany_split: jAny (i + c) = jAny i || anyR i c.

  anyR, jany_split, ne_of_ltB, eq_of_ltB, JLoopAt, JDis, jloop_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2132
import found.Pnp2125

namespace Found.Pnp2133

set_option autoImplicit false

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp779 (onesL)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1289 (hcd' rdL)
open Found.Pnp1337 (FldAtS fldS_run)
open Found.Pnp1466 (jAny)
open Found.Pnp2098 (ltB ltB_t ltB_of)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2125 (lt_id)
open Found.Pnp2121 (gg)

/-- Some field among i, ..., i + c - 1 equals v. -/
def anyR (xs : List (List Bool)) (k P W v : Nat) : Nat -> Nat -> Bool
  | _, 0 => false
  | i, c + 1 => Nat.beq (binV (rdL xs k (P + i * W) W [])) v || anyR xs k P W v (i + 1) c

theorem jany_split (xs : List (List Bool)) (k P W v : Nat) : forall (c i : Nat),
    jAny xs k P W (i + c) v = (jAny xs k P W i v || anyR xs k P W v i c)
  | 0, i => (Bool.or_false _).symm
  | c + 1, i => by
    have e : i + (c + 1) = i + 1 + c := by rw [Nat.add_assoc, Nat.add_comm 1 c]
    rw [e, jany_split xs k P W v c (i + 1)]
    show ((jAny xs k P W i v || Nat.beq (binV (Found.Pnp1446.jE xs k P W i)) v) || anyR xs k P W v (i + 1) c) =
      (jAny xs k P W i v || (Nat.beq (binV (rdL xs k (P + i * W) W [])) v || anyR xs k P W v (i + 1) c))
    rw [Bool.or_assoc]
    rfl

theorem ne_of_ltB {a b : Nat} (h : ltB a b = true) : Nat.beq a b = false := by
  cases c : Nat.beq a b with
  | false => rfl
  | true =>
    have e := Nat.eq_of_beq_eq_true c
    rw [e] at h
    exact absurd (ltB_t h) (Nat.lt_irrefl b)

theorem ne_of_ltB' {a b : Nat} (h : ltB b a = true) : Nat.beq a b = false := by
  cases c : Nat.beq a b with
  | false => rfl
  | true =>
    have e := Nat.eq_of_beq_eq_true c
    rw [e] at h
    exact absurd (ltB_t h) (Nat.lt_irrefl b)

theorem eq_of_ltB {a b : Nat} (h1 : ltB a b = false) (h2 : ltB b a = false) : Nat.beq a b = true := by
  cases Found.Pnp2092.lt_or_ge' a b with
  | inl h => rw [ltB_of h] at h1; cases h1
  | inr h =>
    cases Found.Pnp2092.lt_or_ge' b a with
    | inl h' => rw [ltB_of h'] at h2; cases h2
    | inr h' =>
      rw [Nat.le_antisymm h' h]
      exact Found.Pnp2106.beq_self b

structure JLoopAt (q : List IIns) (L k Sw G D X Cc nx a2 hit F0 : Nat) : Prop where
  pc : inthI q L = some (.base (.pop Cc F0 (L + 1) (L + 1)))
  fl : FldAtS q (L + 1) k Sw G D
  c1 : LtCpAt q (L + 26) D X (G + 1) (G + 4) (G + 2) nx a2
  c2 : LtCpAt q a2 X D (G + 1) (G + 4) (G + 2) nx hit
  cl : ClrAt q nx D L

structure JDis (G Sw D X Cc : Nat) : Prop where
  gD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false
  gX : forall j, 1 <= j -> j <= 4 -> Nat.beq X (G + j) = false
  gC : forall j, 1 <= j -> j <= 4 -> Nat.beq Cc (G + j) = false
  gS : forall j, 1 <= j -> j <= 4 -> Nat.beq Sw (G + j) = false
  DX : Nat.beq D X = false
  DC : Nat.beq D Cc = false
  DS : Nat.beq D Sw = false
  XC : Nat.beq X Cc = false
  XS : Nat.beq X Sw = false
  CS : Nat.beq Cc Sw = false

/-- The steps of one round. -/
def rB (W Lp B : Nat) : Nat := 1 + (21 * W + 3 + 6 * Lp) + (9 * (W + B) + 6) + (9 * (B + W) + 6) + (W + 1)

section
variable (xs : List (List Bool)) (q : List IIns) (L k Sw G D X Cc nx a2 hit F0 : Nat)
  (he : JLoopAt q L k Sw G D X Cc nx a2 hit F0) (d : JDis G Sw D X Cc) (P W v Lp B : Nat)
include he d

theorem jloop_run : forall (c i : Nat) (x : Nat -> List Bool) (l : List Bool),
    x Cc = onesL c -> x (G + 3) = l -> binV l = P + i * W -> l.length + c * W <= Lp -> x D = [] ->
    x (G + 1) = [] -> x (G + 2) = [] -> x (G + 4) = [] -> x Sw = onesL W -> binV (x X) = v -> (x X).length <= B ->
    Exists fun N => Exists fun y => IRuns xs q N L x (tB (anyR xs k P W v i c) hit F0) y /\
      (forall i', (forall j, 1 <= j -> j <= 4 -> Nat.beq i' (G + j) = false) -> Nat.beq i' D = false -> Nat.beq i' Cc = false ->
        y i' = x i') /\
      (y D).length <= W /\ (y Cc).length <= c /\ (y (G + 3)).length <= Lp /\ y (G + 1) = [] /\ y (G + 2) = [] /\
      y (G + 4) = [] /\ N <= c * rB W Lp B + 1
  | 0, i, x, l, hC, h3, _, hL, hD, _, _, _, _, _, _ =>
    ⟨1, x, irun1_pop_nil xs q L Cc F0 (L + 1) (L + 1) he.pc x hC, fun _ _ _ _ => rfl,
      by rw [hD]; exact Nat.zero_le _, by rw [hC]; exact Nat.le_refl 0,
      by rw [h3]; exact Nat.le_trans (Nat.le_add_right _ _) hL, by assumption, by assumption, by assumption,
      Nat.le_add_left 1 _⟩
  | c + 1, i, x, l, hC, h3, hv, hL, hD, h1, h2, h4, hS, hX, hXB => by
    have l1 : 1 <= 1 := Nat.le_refl 1
    have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
    have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
    have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
    have u1 : 1 <= 4 := l4
    have u2 : 2 <= 4 := Nat.le_of_ble_eq_true rfl
    have u3 : 3 <= 4 := Nat.le_of_ble_eq_true rfl
    have u4 : 4 <= 4 := Nat.le_refl 4
    have g12 : Nat.beq (G + 1) (G + 4) = false := hcd' _ _ (gg G 4 1 (Nat.le_of_ble_eq_true rfl))
    have g1t : Nat.beq (G + 1) (G + 2) = false := hcd' _ _ (gg G 2 1 (Nat.le_of_ble_eq_true rfl))
    have g2t : Nat.beq (G + 4) (G + 2) = false := gg G 4 2 (Nat.le_of_ble_eq_true rfl)
    have R1 : IRuns xs q 1 L x (L + 1) (upd x Cc (onesL c)) := irun1_pop_cons xs q L Cc F0 (L + 1) (L + 1) he.pc x true (onesL c) hC
    have x1 : forall r, Nat.beq r Cc = false -> upd x Cc (onesL c) r = x r := fun r h => upd_other x Cc r _ h
    have cG : forall j, 1 <= j -> j <= 4 -> Nat.beq (G + j) Cc = false := fun j a b => hcd' _ _ (d.gC j a b)
    obtain ⟨N2, y2, b2, R2, s2, z1, z2, p2, z4, dv, k2, len2⟩ := fldS_run xs q (L + 1) k Sw G D he.fl d.gD (hcd' _ _ d.DS) d.gS W l []
      (upd x Cc (onesL c)) (by rw [x1 Sw (hcd' _ _ d.CS)]; exact hS) (by rw [x1 _ (cG 1 l1 u1)]; exact h1)
      (by rw [x1 _ (cG 2 l2 u2)]; exact h2) (by rw [x1 _ (cG 3 l3 u3)]; exact h3) (by rw [x1 _ (cG 4 l4 u4)]; exact h4)
      (by rw [x1 D d.DC]; exact hD)
    rw [hv] at dv
    have y2X : y2 X = x X := by rw [k2 X d.gX (hcd' _ _ d.DX) d.XS, x1 X d.XC]
    have y2C : y2 Cc = onesL c := by rw [k2 Cc d.gC (hcd' _ _ d.DC) d.CS]; exact upd_same x Cc (onesL c)
    have f2 : forall i', (forall j, 1 <= j -> j <= 4 -> Nat.beq i' (G + j) = false) -> Nat.beq i' D = false ->
        Nat.beq i' Cc = false -> y2 i' = x i' := fun i' hG a b => by
      cases cs : Nat.beq i' Sw with
      | true => rw [Nat.eq_of_beq_eq_true cs, s2, hS]
      | false => rw [k2 i' hG a cs, x1 i' b]
    have dl : (y2 D).length = W := by rw [dv]; exact Found.Pnp1339.len_rdL xs k _ W
    have ob : N2 <= 21 * W + 3 + 6 * Lp :=
      Nat.le_trans (Nat.le_trans (Nat.le_add_right N2 _) b2) (Nat.add_le_add_left (Nat.mul_le_mul_left 6
        (Nat.le_trans (Found.Pnp1343.ones_le_len l) (Nat.le_trans (Nat.le_add_right _ _) hL))) _)
    obtain ⟨N3, y3, b3, R3, e3⟩ := lt_id xs q (L + 26) D X (G + 1) (G + 4) (G + 2) nx a2 he.c1 d.DX (d.gD 1 l1 u1) (d.gD 4 l4 u4)
      (d.gD 2 l2 u2) (d.gX 1 l1 u1) (d.gX 4 l4 u4) (d.gX 2 l2 u2) g12 g1t g2t y2 z1 z4 z2
    rw [dl, y2X] at b3
    rw [y2X, hX, dv] at R3
    have hB3 : N3 <= 9 * (W + B) + 6 := Nat.le_trans b3 (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.add_le_add_left hXB W)) 6)
    have f3 : forall i', y3 i' = y2 i' := e3
    have base : 1 + N2 + N3 <= 1 + (21 * W + 3 + 6 * Lp) + (9 * (W + B) + 6) := Nat.add_le_add (Nat.add_le_add_left ob 1) hB3
    have R123 := iruns_seq xs q (1 + N2) N3 _ _ _ _ _ _ (iruns_seq xs q 1 N2 _ _ _ _ _ _ R1 R2) R3
    have next : forall (N0 : Nat) (y : Nat -> List Bool), IRuns xs q N0 L x nx y -> (forall i', y i' = y2 i') ->
        N0 <= 1 + (21 * W + 3 + 6 * Lp) + (9 * (W + B) + 6) + (9 * (B + W) + 6) ->
        Exists fun N => Exists fun y' => IRuns xs q N L x (tB (anyR xs k P W v (i + 1) c) hit F0) y' /\
          (forall i', (forall j, 1 <= j -> j <= 4 -> Nat.beq i' (G + j) = false) -> Nat.beq i' D = false -> Nat.beq i' Cc = false ->
            y' i' = x i') /\
          (y' D).length <= W /\ (y' Cc).length <= c + 1 /\ (y' (G + 3)).length <= Lp /\ y' (G + 1) = [] /\ y' (G + 2) = [] /\
          y' (G + 4) = [] /\ N <= (c + 1) * rB W Lp B + 1 := by
      intro N0 y R0 ey b0
      obtain ⟨y4, R4, y4D, k4⟩ := clr_run xs q nx D L he.cl (y2 D) y (ey D)
      have e4 : forall i', Nat.beq i' D = false -> y4 i' = y2 i' := fun i' h => by rw [k4 i' h, ey i']
      have l' : binV (y4 (G + 3)) = P + (i + 1) * W := by
        rw [e4 _ (hcd' _ _ (d.gD 3 l3 u3)), p2, hv, Nat.succ_mul, Nat.add_assoc]
      have lL : (y4 (G + 3)).length + c * W <= Lp := by
        rw [e4 _ (hcd' _ _ (d.gD 3 l3 u3))]
        refine Nat.le_trans (Nat.add_le_add_right len2 _) ?_
        rw [Nat.add_assoc, Nat.add_comm W (c * W), <- Nat.succ_mul]
        exact hL
      obtain ⟨N5, y5, R5, f5, d5, c5, p5, z51, z52, z54, b5⟩ := jloop_run c (i + 1) y4 (y4 (G + 3))
        (by rw [e4 Cc (hcd' _ _ d.DC)]; exact y2C) rfl l' lL y4D
        (by rw [e4 _ (hcd' _ _ (d.gD 1 l1 u1))]; exact z1) (by rw [e4 _ (hcd' _ _ (d.gD 2 l2 u2))]; exact z2)
        (by rw [e4 _ (hcd' _ _ (d.gD 4 l4 u4))]; exact z4) (by rw [e4 Sw (hcd' _ _ d.DS)]; exact s2)
        (by rw [e4 X (hcd' _ _ d.DX), y2X]; exact hX) (by rw [e4 X (hcd' _ _ d.DX), y2X]; exact hXB)
      refine ⟨N0 + ((y2 D).length + 1) + N5, y5, iruns_seq xs q _ N5 _ _ _ _ _ _ (iruns_seq xs q N0 _ _ _ _ _ _ _ R0 R4) R5,
        fun i' hG a b => by rw [f5 i' hG a b, e4 i' a]; exact f2 i' hG a b, d5, Nat.le_trans c5 (Nat.le_succ c), p5, z51, z52, z54, ?_⟩
      rw [dl]
      exact Found.Pnp2132.fin_le _ _ _ _ (Nat.add_le_add b0 (Nat.le_refl _)) b5
    cases c1 : ltB (binV (rdL xs k (P + i * W) W [])) v with
    | true =>
      rw [c1] at R123
      have v : anyR xs k P W v i (c + 1) = anyR xs k P W v (i + 1) c := by
        show (Nat.beq _ v || _) = _
        rw [ne_of_ltB c1]; rfl
      rw [v]
      exact next _ y3 R123 f3 (Nat.le_trans base (Nat.le_add_right _ _))
    | false =>
      rw [c1] at R123
      obtain ⟨N4, y4, b4, R4, e4⟩ := lt_id xs q a2 X D (G + 1) (G + 4) (G + 2) nx hit he.c2 (hcd' _ _ d.DX) (d.gX 1 l1 u1)
        (d.gX 4 l4 u4) (d.gX 2 l2 u2) (d.gD 1 l1 u1) (d.gD 4 l4 u4) (d.gD 2 l2 u2) g12 g1t g2t y3
        (by rw [f3]; exact z1) (by rw [f3]; exact z4) (by rw [f3]; exact z2)
      rw [f3 X, f3 D, dl, y2X] at b4
      rw [f3 X, f3 D, y2X, hX, dv] at R4
      have hB4 : N4 <= 9 * (B + W) + 6 := Nat.le_trans b4 (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (Nat.add_le_add_right hXB W)) 6)
      have R1234 := iruns_seq xs q _ N4 _ _ _ _ _ _ R123 R4
      have f4 : forall i', y4 i' = y2 i' := fun i' => by rw [e4 i', f3 i']
      cases c2 : ltB v (binV (rdL xs k (P + i * W) W [])) with
      | true =>
        rw [c2] at R1234
        have v : anyR xs k P W v i (c + 1) = anyR xs k P W v (i + 1) c := by
          show (Nat.beq _ v || _) = _
          rw [ne_of_ltB' c2]; rfl
        rw [v]
        exact next _ y4 R1234 f4 (Nat.add_le_add base hB4)
      | false =>
        rw [c2] at R1234
        have v : anyR xs k P W v i (c + 1) = true := by
          show (Nat.beq _ v || _) = true
          rw [eq_of_ltB c1 c2]; rfl
        rw [v]
        refine ⟨1 + N2 + N3 + N4, y4, R1234, fun i' hG a b => by rw [f4 i']; exact f2 i' hG a b,
          by rw [f4, dl]; exact Nat.le_refl W, by rw [f4, y2C, Found.Pnp1295.len_ones]; exact Nat.le_succ c,
          by rw [f4]; exact Nat.le_trans len2 (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left W (c * W)) _)
            (by rw [<- Nat.succ_mul]; exact hL)),
          by rw [f4]; exact z1, by rw [f4]; exact z2, by rw [f4]; exact z4, ?_⟩
        have r1 : 1 + N2 + N3 + N4 <= rB W Lp B := Nat.le_trans (Nat.add_le_add base hB4) (Nat.le_add_right _ _)
        refine Nat.le_trans r1 (Nat.le_trans ?_ (Nat.le_add_right _ 1))
        rw [Nat.succ_mul]
        exact Nat.le_add_left _ _

end

end Found.Pnp2133

#print axioms Found.Pnp2133.jany_split
#print axioms Found.Pnp2133.ne_of_ltB
#print axioms Found.Pnp2133.ne_of_ltB'
#print axioms Found.Pnp2133.eq_of_ltB
#print axioms Found.Pnp2133.jloop_run
