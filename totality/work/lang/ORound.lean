/-
  lang/ORound — T51 / G4 (b1) at all n, tool (sw2a): **rounding in O = ℤ[θ] by a rational integer A ≥ 1:
  for every b ∈ O there is λ ∈ O with 8 N(b − Aλ) ≤ 7 A²** (the covering radius of O is 9/11 < 7/8 < 8/9; 7/8 is
  what the Hermitian reduction needs for a < 3n).
  With 4 N(x + yθ) = (2x + y)² + 11 y²: round y = b₂ − Aλ₂ to |y| = s ≤ A/2, then 2x + y = U to |U| = u ≤ A;
  if 2u ≤ A or 50 s ≤ 23 A this λ works, otherwise the neighbour λ₂ ± 1 (|y| = A − s, |2x + y| = A − u) does.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.Euc11
import lang.ResP
import lang.GaussEuclid

namespace ORound

open Euc11 (en)

/-- signed rounding: z = m q ± r with 2 r ≤ m (m = e + 1). -/
theorem round (e : Nat) (z : Int) :
    ∃ q : Int, ∃ r : Nat, 2 * r ≤ e + 1 ∧ (z = ((e + 1 : Nat) : Int) * q + (r : Int) ∨ z = ((e + 1 : Nat) : Int) * q - (r : Int)) := by
  have hs := ResP.rs_spec e z
  have hr := ResP.rs_le e z
  generalize ResP.rs e z = r at hs hr
  generalize ResP.qt e z = q at hs
  match Nat.decLe (2 * r) (e + 1) with
  | isTrue h => exact ⟨q, r, h, Or.inl (hs.trans (by lib_int))⟩
  | isFalse h =>
    match Nat.le.dest hr with
    | ⟨k, hk⟩ =>
      have h2 : e + 1 + 1 ≤ 2 * r := Nat.gt_of_not_le h
      have h3 : r + (k + 2) ≤ r + r := by
        have l : r + (k + 2) = r + k + 1 + 1 := by lib_nat
        have l2 : r + r = 2 * r := by lib_nat
        rw [l, hk, l2]; exact h2
      have h4 : k + 2 ≤ r := GaussEuclid.le_cancel (k + 2) r r (Nat.le_trans (Nat.le_of_eq (show k + 2 + r = r + (k + 2) by lib_nat)) h3)
      have h5 : 2 * (k + 1) ≤ e + 1 := by
        have l : 2 * (k + 1) = k + 2 + k := by lib_nat
        have l2 : e + 1 = r + k + 1 := (congrArg (fun t => t + 1) hk).symm
        rw [l, l2]
        exact Nat.le_succ_of_le (Nat.add_le_add_right h4 k)
      have hE : ((e + 1 : Nat) : Int) = (r : Int) + ((k + 1 : Nat) : Int) :=
        (congrArg (fun n : Nat => (n : Int)) ((congrArg (fun t => t + 1) hk).symm : e + 1 = r + (k + 1))).trans rfl
      refine ⟨q + 1, k + 1, h5, Or.inr ?_⟩
      rw [hs, hE]; lib_int

/-- 4 N(x + yθ) = (2x + y)² + 11 y². -/
theorem four_en (x y : Int) : 4 * en (x, y) = (2 * x + y) * (2 * x + y) + 11 * (y * y) := by
  show 4 * (x * x + x * y + 3 * (y * y)) = (2 * x + y) * (2 * x + y) + 11 * (y * y)
  lib_int

theorem sq_pm (U : Int) (u : Nat) (h : U = (u : Int) ∨ U = -(u : Int)) : U * U = ((u * u : Nat) : Int) :=
  match h with
  | Or.inl h => (congrArg (fun t => t * t) h).trans rfl
  | Or.inr h => (congrArg (fun t => t * t) h).trans ((show -(u : Int) * -(u : Int) = (u : Int) * (u : Int) by lib_int).trans rfl)

/-- the norm as a natural number from the two signed residues. -/
theorem fin (x y : Int) (u s : Nat) (hU : 2 * x + y = (u : Int) ∨ 2 * x + y = -(u : Int))
    (hS : y = (s : Int) ∨ y = -(s : Int)) : ∃ v : Nat, en (x, y) = (v : Int) ∧ 4 * v = u * u + 11 * (s * s) :=
  match Euc11.en_rep (x, y) with
  | ⟨c, hc⟩ => by
    refine ⟨c, hc, ?_⟩
    have h := four_en x y
    rw [sq_pm _ u hU, sq_pm _ s hS, hc] at h
    exact Int.ofNat.inj (show Int.ofNat (4 * c) = Int.ofNat (u * u + 11 * (s * s)) from h)

/-- bound when 2u ≤ A, 2s ≤ A. -/
theorem bA1 (A u s v : Nat) (h4 : 4 * v = u * u + 11 * (s * s)) (hu : 2 * u ≤ A) (hs : 2 * s ≤ A) :
    8 * v ≤ 7 * (A * A) := by
  have q1 : (2 * u) * (2 * u) ≤ A * A := Nat.mul_le_mul hu hu
  have q2 : (2 * s) * (2 * s) ≤ A * A := Nat.mul_le_mul hs hs
  have q3 : 2 * ((2 * u) * (2 * u)) + 22 * ((2 * s) * (2 * s)) ≤ 2 * (A * A) + 22 * (A * A) :=
    Nat.add_le_add (Nat.mul_le_mul_left 2 q1) (Nat.mul_le_mul_left 22 q2)
  have q4 : 4 * (8 * v) = 2 * ((2 * u) * (2 * u)) + 22 * ((2 * s) * (2 * s)) := by
    have : 4 * (8 * v) = 8 * (4 * v) := by lib_nat
    rw [this, h4]; lib_nat
  have q5 : 2 * (A * A) + 22 * (A * A) ≤ 4 * (7 * (A * A)) := by
    have : 4 * (7 * (A * A)) = 2 * (A * A) + 22 * (A * A) + 4 * (A * A) := by lib_nat
    rw [this]; exact Nat.le_add_right _ _
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq q4) (Nat.le_trans q3 q5)) (Nat.zero_lt_succ 3)

/-- (c s)² = c² s². -/
theorem sq_sc (c s : Nat) : (c * s) * (c * s) = (c * c) * (s * s) := by lib_nat

/-- generic bound with atom coefficients: 4v = U + 11X, U ≤ Q, aX ≤ bQ, 2a + 22b ≤ 7a ⇒ 8v ≤ 7Q. -/
theorem gen_bound (a b U X Q v : Nat) (h4 : 4 * v = U + 11 * X) (q1 : U ≤ Q) (q2 : a * X ≤ b * Q)
    (hab : 2 * a + 22 * b ≤ 7 * a) (ha : 0 < a) : 8 * v ≤ 7 * Q := by
  have e : a * (8 * v) = 2 * (a * U) + 22 * (a * X) := by
    have t : a * (8 * v) = 2 * (a * (4 * v)) := by lib_nat
    rw [t, h4]
    lib_nat
  have i1 : 2 * (a * U) + 22 * (a * X) ≤ 2 * (a * Q) + 22 * (b * Q) :=
    Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left a q1)) (Nat.mul_le_mul_left 22 q2)
  have e2 : 2 * (a * Q) + 22 * (b * Q) = (2 * a + 22 * b) * Q := by lib_nat
  have i2 : (2 * a + 22 * b) * Q ≤ (7 * a) * Q := Nat.mul_le_mul hab (Nat.le_refl Q)
  have e3 : (7 * a) * Q = a * (7 * Q) := by lib_nat
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq e) (Nat.le_trans i1
    (Nat.le_trans (Nat.le_of_eq e2) (Nat.le_trans i2 (Nat.le_of_eq e3))))) ha

/-- generic bound, second shape: 4v = U + 11X, 4U ≤ Q, aX ≤ bQ, a + 44b ≤ 14a ⇒ 8v ≤ 7Q. -/
theorem gen_bound4 (a b U X Q v : Nat) (h4 : 4 * v = U + 11 * X) (q1 : 4 * U ≤ Q) (q2 : a * X ≤ b * Q)
    (hab : a + 44 * b ≤ 14 * a) (ha : 0 < 2 * a) : 8 * v ≤ 7 * Q := by
  have e : (2 * a) * (8 * v) = a * (4 * U) + 44 * (a * X) := by
    have t : (2 * a) * (8 * v) = 4 * (a * (4 * v)) := by lib_nat
    rw [t, h4]
    lib_nat
  have i1 : a * (4 * U) + 44 * (a * X) ≤ a * Q + 44 * (b * Q) :=
    Nat.add_le_add (Nat.mul_le_mul_left a q1) (Nat.mul_le_mul_left 44 q2)
  have e2 : a * Q + 44 * (b * Q) = (a + 44 * b) * Q := by lib_nat
  have i2 : (a + 44 * b) * Q ≤ (14 * a) * Q := Nat.mul_le_mul hab (Nat.le_refl Q)
  have e3 : (14 * a) * Q = (2 * a) * (7 * Q) := by lib_nat
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq e) (Nat.le_trans i1
    (Nat.le_trans (Nat.le_of_eq e2) (Nat.le_trans i2 (Nat.le_of_eq e3))))) ha

/-- bound when u ≤ A, 50 s ≤ 23 A. -/
theorem bA2 (A u s v : Nat) (h4 : 4 * v = u * u + 11 * (s * s)) (hu : u ≤ A) (hs : 50 * s ≤ 23 * A) :
    8 * v ≤ 7 * (A * A) := by
  have q1 : u * u ≤ A * A := Nat.mul_le_mul hu hu
  have q2 : (50 * 50) * (s * s) ≤ (23 * 23) * (A * A) :=
    Nat.le_trans (Nat.le_of_eq (sq_sc 50 s).symm) (Nat.le_trans (Nat.mul_le_mul hs hs) (Nat.le_of_eq (sq_sc 23 A)))
  exact gen_bound (50 * 50) (23 * 23) (u * u) (s * s) (A * A) v h4 q1 q2 (Nat.le.intro (k := 862) rfl)
    (Nat.zero_lt_succ 2499)

/-- bound when 2u ≤ A, 50 s ≤ 27 A (the neighbour). -/
theorem bB (A u s v : Nat) (h4 : 4 * v = u * u + 11 * (s * s)) (hu : 2 * u ≤ A) (hs : 50 * s ≤ 27 * A) :
    8 * v ≤ 7 * (A * A) := by
  have q0 : (2 * 2) * (u * u) ≤ A * A :=
    Nat.le_trans (Nat.le_of_eq (sq_sc 2 u).symm) (Nat.mul_le_mul hu hu)
  have q2 : (50 * 50) * (s * s) ≤ (27 * 27) * (A * A) :=
    Nat.le_trans (Nat.le_of_eq (sq_sc 50 s).symm) (Nat.le_trans (Nat.mul_le_mul hs hs) (Nat.le_of_eq (sq_sc 27 A)))
  exact gen_bound4 (50 * 50) (27 * 27) (u * u) (s * s) (A * A) v h4 q0 q2 (Nat.le.intro (k := 424) rfl)
    (Nat.zero_lt_succ 4999)

/-- **8 N(b − Aλ) ≤ 7 A² for some λ ∈ O.** -/
theorem oround (a0 : Nat) (b1 b2 : Int) : ∃ l1 l2 : Int, ∃ v : Nat,
    en (b1 - ((a0 + 1 : Nat) : Int) * l1, b2 - ((a0 + 1 : Nat) : Int) * l2) = (v : Int) ∧ 8 * v ≤ 7 * ((a0 + 1) * (a0 + 1)) := by
  match round a0 b2 with
  | ⟨q2, s, hs, hS2⟩ =>
    have hy : b2 - ((a0 + 1 : Nat) : Int) * q2 = (s : Int) ∨ b2 - ((a0 + 1 : Nat) : Int) * q2 = -(s : Int) :=
      match hS2 with
      | Or.inl h => Or.inl (by rw [h]; lib_int)
      | Or.inr h => Or.inr (by rw [h]; lib_int)
    have e2 : ((2 * a0 + 1 + 1 : Nat) : Int) = 2 * ((a0 + 1 : Nat) : Int) :=
      (congrArg (fun n : Nat => (n : Int)) (show 2 * a0 + 1 + 1 = 2 * (a0 + 1) by lib_nat)).trans rfl
    match round (2 * a0 + 1) (2 * b1 + (b2 - ((a0 + 1 : Nat) : Int) * q2)) with
    | ⟨q1, u, hu2, hU⟩ =>
      rw [e2] at hU
      have hu : u ≤ a0 + 1 := Nat.le_of_mul_le_mul_left
        (Nat.le_trans hu2 (Nat.le_of_eq (show 2 * a0 + 1 + 1 = 2 * (a0 + 1) by lib_nat))) (Nat.zero_lt_succ 1)
      have hx : 2 * (b1 - ((a0 + 1 : Nat) : Int) * q1) + (b2 - ((a0 + 1 : Nat) : Int) * q2) = (u : Int) ∨
          2 * (b1 - ((a0 + 1 : Nat) : Int) * q1) + (b2 - ((a0 + 1 : Nat) : Int) * q2) = -(u : Int) :=
        match hU with
        | Or.inl h => Or.inl (by
            have h' : 2 * (b1 - ((a0 + 1 : Nat) : Int) * q1) + (b2 - ((a0 + 1 : Nat) : Int) * q2) =
                (2 * b1 + (b2 - ((a0 + 1 : Nat) : Int) * q2)) - 2 * ((a0 + 1 : Nat) : Int) * q1 := by lib_int
            rw [h', h]; lib_int)
        | Or.inr h => Or.inr (by
            have h' : 2 * (b1 - ((a0 + 1 : Nat) : Int) * q1) + (b2 - ((a0 + 1 : Nat) : Int) * q2) =
                (2 * b1 + (b2 - ((a0 + 1 : Nat) : Int) * q2)) - 2 * ((a0 + 1 : Nat) : Int) * q1 := by lib_int
            rw [h', h]; lib_int)
      match fin _ _ u s hx hy with
      | ⟨v, hv, h4⟩ =>
        match Nat.decLe (2 * u) (a0 + 1), Nat.decLe (50 * s) (23 * (a0 + 1)) with
        | isTrue hu1, _ => exact ⟨q1, q2, v, hv, bA1 _ u s v h4 hu1 hs⟩
        | isFalse _, isTrue hs1 => exact ⟨q1, q2, v, hv, bA2 _ u s v h4 hu hs1⟩
        | isFalse hu1, isFalse hs1 =>
          match Nat.le.dest hu, Nat.le.dest (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (by lib_nat : s = 1 * s)) (Nat.mul_le_mul_right s (Nat.le_succ 1))) hs) with
          | ⟨u', hu'⟩, ⟨s', hs'⟩ =>
            have hA : ((a0 + 1 : Nat) : Int) = (u : Int) + (u' : Int) :=
              (congrArg (fun n : Nat => (n : Int)) hu'.symm).trans rfl
            have hAs : ((a0 + 1 : Nat) : Int) = (s : Int) + (s' : Int) :=
              (congrArg (fun n : Nat => (n : Int)) hs'.symm).trans rfl
            have bu : 2 * u' ≤ a0 + 1 := by
              have g : a0 + 1 + 1 ≤ 2 * u := Nat.gt_of_not_le hu1
              have g2 : 2 * u' + (a0 + 1 + 1) ≤ 2 * u' + 2 * u := Nat.add_le_add_left g _
              have g3 : 2 * u' + 2 * u = (a0 + 1) + (a0 + 1) := by rw [← hu']; lib_nat
              have g4 : 2 * u' + 1 + (a0 + 1) ≤ (a0 + 1) + (a0 + 1) := by
                rw [← g3]; exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) g2
              exact Nat.le_of_succ_le (GaussEuclid.le_cancel _ _ _ g4)
            have bs : 50 * s' ≤ 27 * (a0 + 1) := by
              have g : 23 * (a0 + 1) + 1 ≤ 50 * s := Nat.gt_of_not_le hs1
              have g2 : 50 * s' + (23 * (a0 + 1) + 1) ≤ 50 * s' + 50 * s := Nat.add_le_add_left g _
              have g3 : 50 * s' + 50 * s = 27 * (a0 + 1) + 23 * (a0 + 1) := by rw [← hs']; lib_nat
              have g4 : 50 * s' + 1 + 23 * (a0 + 1) ≤ 27 * (a0 + 1) + 23 * (a0 + 1) := by
                rw [← g3]; exact Nat.le_trans (Nat.le_of_eq (by lib_nat)) g2
              exact Nat.le_of_succ_le (GaussEuclid.le_cancel _ _ _ g4)
            have key : ∃ l1 l2 : Int,
                (2 * (b1 - ((a0 + 1 : Nat) : Int) * l1) + (b2 - ((a0 + 1 : Nat) : Int) * l2) = (u' : Int) ∨
                  2 * (b1 - ((a0 + 1 : Nat) : Int) * l1) + (b2 - ((a0 + 1 : Nat) : Int) * l2) = -(u' : Int)) ∧
                (b2 - ((a0 + 1 : Nat) : Int) * l2 = (s' : Int) ∨ b2 - ((a0 + 1 : Nat) : Int) * l2 = -(s' : Int)) := by
              generalize hY : b2 - ((a0 + 1 : Nat) : Int) * q2 = Y at hx hy
              have hb2 : b2 = Y + ((a0 + 1 : Nat) : Int) * q2 := by rw [← hY]; lib_int
              generalize hX : 2 * (b1 - ((a0 + 1 : Nat) : Int) * q1) + Y = W at hx
              have hb1 : 2 * b1 = W - Y + 2 * ((a0 + 1 : Nat) : Int) * q1 := by rw [← hX]; lib_int
              match hy, hx with
              | Or.inl yS, Or.inl xU =>
                refine ⟨q1, q2 + 1, Or.inr ?_, Or.inr ?_⟩
                · have t : 2 * (b1 - ((a0 + 1 : Nat) : Int) * q1) + (b2 - ((a0 + 1 : Nat) : Int) * (q2 + 1)) =
                      2 * b1 + b2 - 2 * ((a0 + 1 : Nat) : Int) * q1 - ((a0 + 1 : Nat) : Int) * (q2 + 1) := by lib_int
                  rw [t, hb1, hb2, xU, yS, hA]; lib_int
                · rw [hb2, yS, hAs]; lib_int
              | Or.inl yS, Or.inr xU =>
                refine ⟨q1 - 1, q2 + 1, Or.inl ?_, Or.inr ?_⟩
                · have t : 2 * (b1 - ((a0 + 1 : Nat) : Int) * (q1 - 1)) + (b2 - ((a0 + 1 : Nat) : Int) * (q2 + 1)) =
                      2 * b1 + b2 - 2 * ((a0 + 1 : Nat) : Int) * q1 + ((a0 + 1 : Nat) : Int) - ((a0 + 1 : Nat) : Int) * q2 := by lib_int
                  rw [t, hb1, hb2, xU, yS, hA]; lib_int
                · rw [hb2, yS, hAs]; lib_int
              | Or.inr yS, Or.inr xU =>
                refine ⟨q1, q2 - 1, Or.inl ?_, Or.inl ?_⟩
                · have t : 2 * (b1 - ((a0 + 1 : Nat) : Int) * q1) + (b2 - ((a0 + 1 : Nat) : Int) * (q2 - 1)) =
                      2 * b1 + b2 - 2 * ((a0 + 1 : Nat) : Int) * q1 - ((a0 + 1 : Nat) : Int) * (q2 - 1) := by lib_int
                  rw [t, hb1, hb2, xU, yS, hA]; lib_int
                · rw [hb2, yS, hAs]; lib_int
              | Or.inr yS, Or.inl xU =>
                refine ⟨q1 + 1, q2 - 1, Or.inr ?_, Or.inl ?_⟩
                · have t : 2 * (b1 - ((a0 + 1 : Nat) : Int) * (q1 + 1)) + (b2 - ((a0 + 1 : Nat) : Int) * (q2 - 1)) =
                      2 * b1 + b2 - 2 * ((a0 + 1 : Nat) : Int) * q1 - ((a0 + 1 : Nat) : Int) - ((a0 + 1 : Nat) : Int) * q2 := by lib_int
                  rw [t, hb1, hb2, xU, yS, hA]; lib_int
                · rw [hb2, yS, hAs]; lib_int
            match key with
            | ⟨l1, l2, kx, ky⟩ =>
              match fin _ _ u' s' kx ky with
              | ⟨v', hv', h4'⟩ => exact ⟨l1, l2, v', hv', bB _ u' s' v' h4' bu bs⟩

end ORound

#print axioms ORound.round
#print axioms ORound.four_en
#print axioms ORound.sq_pm
#print axioms ORound.fin
#print axioms ORound.bA1
#print axioms ORound.sq_sc
#print axioms ORound.gen_bound
#print axioms ORound.gen_bound4
#print axioms ORound.bA2
#print axioms ORound.bB
#print axioms ORound.oround
