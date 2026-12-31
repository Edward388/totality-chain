/-
  lib/TwoSqUniq.lean — T46 shared library (G1515d2, Jacobi's two-square formula): uniqueness of p = u² + v².

    addc        n + i = n + j ⇒ i = j
    amgm2       2AB ≤ A² + B²
    sq_eq2      A² + B² = 2AB ⇒ A = B
    two_sq_uniq p prime, u² + v² = p = x² + y²  ⇒  (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  Proof: (ux+vy)(uy+vx) = p(uv+xy), so p divides one factor; it is ≤ p by
  p² + 2(uy)(vx) = (ux+vy)² + (uy)² + (vx)², hence equal to p, which forces uy = vx and then u = x, v = y.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRel

namespace LibTwoSqUniq

theorem addc : ∀ n i j : Nat, n + i = n + j → i = j
  | 0, i, j, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | n + 1, i, j, h => addc n i j (Nat.succ.inj (by rw [Nat.succ_add, Nat.succ_add] at h; exact h))

theorem zero_of_sq (u : Nat) (h : u * u = 0) : u = 0 := by
  cases u with
  | zero => rfl
  | succ u' => exact Nat.noConfusion (show Nat.succ ((u' + 1) * u' + u') = 0 from h)

theorem amgm2_le (B d : Nat) : 2 * (B + d) * B ≤ (B + d) * (B + d) + B * B := by
  rw [show (B + d) * (B + d) + B * B = 2 * (B + d) * B + d * d by lib_nat]
  exact Nat.le_add_right _ _

theorem amgm2 (A B : Nat) : 2 * A * B ≤ A * A + B * B := by
  cases Nat.lt_or_ge A B with
  | inl h =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add (Nat.le_of_lt h)
    subst hd
    have := amgm2_le A d
    rw [show 2 * A * (d + A) = 2 * (A + d) * A by lib_nat, show A * A + (d + A) * (d + A) = (A + d) * (A + d) + A * A by lib_nat]
    exact this
  | inr h =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add h
    subst hd
    rw [show 2 * (d + B) * B = 2 * (B + d) * B by lib_nat, show (d + B) * (d + B) + B * B = (B + d) * (B + d) + B * B by lib_nat]
    exact amgm2_le B d

theorem sq_eq2_aux (B d : Nat) (h : (B + d) * (B + d) + B * B = 2 * (B + d) * B) : d = 0 := by
  rw [show (B + d) * (B + d) + B * B = 2 * (B + d) * B + d * d by lib_nat,
    show 2 * (B + d) * B = 2 * (B + d) * B + 0 from rfl] at h
  exact zero_of_sq d (addc _ _ _ h)

theorem sq_eq2 {A B : Nat} (h : A * A + B * B = 2 * A * B) : A = B := by
  cases Nat.lt_or_ge A B with
  | inl hl =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hl)
    subst hd
    have := sq_eq2_aux A d (by
      rw [show (A + d) * (A + d) + A * A = A * A + (d + A) * (d + A) by lib_nat, h]; lib_nat)
    subst this; exact (Nat.zero_add A).symm
  | inr hg =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add hg
    subst hd
    have := sq_eq2_aux B d (by
      rw [show (B + d) * (B + d) + B * B = (d + B) * (d + B) + B * B by lib_nat, h]; lib_nat)
    subst this; exact Nat.zero_add B

theorem le_of_sq_le {s p : Nat} (h : s * s ≤ p * p) : s ≤ p := by
  cases Nat.lt_or_ge p s with
  | inl hl =>
    exfalso
    have h1 : (p + 1) * (p + 1) ≤ s * s := Nat.mul_le_mul hl hl
    have h2 : p * p < (p + 1) * (p + 1) := by
      rw [show (p + 1) * (p + 1) = p * p + (2 * p + 1) by lib_nat]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2 (Nat.le_trans h1 h))
  | inr hg => exact hg

/-- a positive multiple of p that is ≤ p equals p -/
theorem eq_of_dvd_le {s p : Nat} (hd : p ∣ s) (hs : 0 < s) (hle : s ≤ p) : s = p := by
  obtain ⟨k, hk⟩ := hd
  subst hk
  cases k with
  | zero => exact absurd hs (by rw [Nat.mul_zero]; exact Nat.lt_irrefl 0)
  | succ k' =>
    cases k' with
    | zero => exact Nat.mul_one p
    | succ k'' =>
      exfalso
      have hp : 0 < p := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at hs; exact Nat.lt_irrefl 0 hs)
      rw [show p * (k'' + 1 + 1) = p + p * (k'' + 1) by lib_nat] at hle
      exact Nat.lt_irrefl p (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos hp (Nat.zero_lt_succ k''))) hle)

theorem pos_of_prime_sq {u v p : Nat} (hp : LibPrimePow.Prime p) (h : u * u + v * v = p) : 0 < u := by
  cases u with
  | succ u' => exact Nat.zero_lt_succ u'
  | zero =>
    exfalso
    rw [show 0 * 0 + v * v = v * v by lib_nat] at h
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
    cases hp.2 v ⟨v, h.symm⟩ with
    | inl e => subst e; rw [← h] at hp; exact Nat.lt_irrefl 1 hp.1
    | inr e =>
      subst e
      have : v * v = v * 1 := by rw [Nat.mul_one]; exact h
      have e1 := Nat.eq_of_mul_eq_mul_left hp0 this
      subst e1; exact Nat.lt_irrefl 1 hp.1

/-- s² + C = p² + D with D ≤ C gives s ≤ p. -/
theorem le_of_balance {s p C D : Nat} (h : s * s + C = p * p + D) (hDC : D ≤ C) : s ≤ p := by
  obtain ⟨e, he⟩ := LibHeckeRel.ex_add hDC
  subst he
  have h2 : D + (s * s + e) = D + p * p := by
    rw [show D + (s * s + e) = s * s + (e + D) by lib_nat, h]; lib_nat
  have h3 := addc _ _ _ h2
  exact le_of_sq_le (by rw [← h3]; exact Nat.le_add_right _ _)

theorem case_s {u v x y p : Nat} (hp0 : 0 < p) (hu : u * u + v * v = p) (hx : x * x + y * y = p)
    (hs : u * x + v * y = p) : u = x ∧ v = y := by
  have id : (u * u + v * v) * (x * x + y * y) + 2 * (u * y) * (v * x)
      = (u * x + v * y) * (u * x + v * y) + ((u * y) * (u * y) + (v * x) * (v * x)) := by lib_nat
  rw [hu, hx, hs] at id
  have hA : u * y = v * x := sq_eq2 (addc _ _ _ id).symm
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hp0
    have e1 : p * u = u * (u * x + v * y) := by rw [hs]; lib_nat
    rw [e1, show u * (u * x + v * y) = u * u * x + v * (u * y) by lib_nat, hA, ← hu]
    lib_nat
  · apply Nat.eq_of_mul_eq_mul_left hp0
    have e1 : p * v = v * (u * x + v * y) := by rw [hs]; lib_nat
    rw [e1, show v * (u * x + v * y) = u * (v * x) + v * v * y by lib_nat, ← hA, ← hu]
    lib_nat

theorem two_sq_uniq {u v x y p : Nat} (hp : LibPrimePow.Prime p) (hu : u * u + v * v = p) (hx : x * x + y * y = p) :
    (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  have u0 := pos_of_prime_sq hp hu
  have x0 := pos_of_prime_sq hp hx
  have y0 := pos_of_prime_sq hp (show y * y + x * x = p by rw [← hx]; lib_nat)
  have hprod : (u * x + v * y) * (u * y + v * x) = p * (u * v + x * y) := by
    rw [show (u * x + v * y) * (u * y + v * x) = u * v * (x * x + y * y) + x * y * (u * u + v * v) by lib_nat, hx, hu]
    lib_nat
  cases LibGcd.euclid_prime hp.2 (show p ∣ (u * x + v * y) * (u * y + v * x) from ⟨_, hprod⟩) with
  | inl hd =>
    refine Or.inl (case_s hp0 hu hx (eq_of_dvd_le hd (Nat.lt_of_lt_of_le (Nat.mul_pos u0 x0) (Nat.le_add_right _ _)) ?_))
    have id : (u * x + v * y) * (u * x + v * y) + ((u * y) * (u * y) + (v * x) * (v * x))
        = (u * u + v * v) * (x * x + y * y) + 2 * (u * y) * (v * x) := by lib_nat
    rw [hu, hx] at id
    exact le_of_balance id (amgm2 _ _)
  | inr hd =>
    have hx' : y * y + x * x = p := by rw [← hx]; lib_nat
    have ht : u * y + v * x = p := eq_of_dvd_le hd (Nat.lt_of_lt_of_le (Nat.mul_pos u0 y0) (Nat.le_add_right _ _)) (by
      have id : (u * y + v * x) * (u * y + v * x) + ((u * x) * (u * x) + (v * y) * (v * y))
          = (u * u + v * v) * (y * y + x * x) + 2 * (u * x) * (v * y) := by lib_nat
      rw [hu, hx'] at id
      exact le_of_balance id (amgm2 _ _))
    exact Or.inr (case_s hp0 hu hx' ht)

end LibTwoSqUniq

#print axioms LibTwoSqUniq.addc
#print axioms LibTwoSqUniq.amgm2
#print axioms LibTwoSqUniq.sq_eq2
#print axioms LibTwoSqUniq.le_of_sq_le
#print axioms LibTwoSqUniq.eq_of_dvd_le
#print axioms LibTwoSqUniq.pos_of_prime_sq
#print axioms LibTwoSqUniq.le_of_balance
#print axioms LibTwoSqUniq.case_s
#print axioms LibTwoSqUniq.two_sq_uniq

#print axioms LibTwoSqUniq.zero_of_sq
#print axioms LibTwoSqUniq.amgm2_le
#print axioms LibTwoSqUniq.sq_eq2_aux
