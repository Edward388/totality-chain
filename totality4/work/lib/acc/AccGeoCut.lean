import lib.acc.AccHashAvg
/-
  lib/acc/AccGeoCut.lean — T46 shared library, P vs NP cell 5' (round 373, wall W60: geometric cutoff over scales).
  Weighted scale sums wsum s J = sum over j < J of 2^(J - j) s_j, written by the recursion wsum (J+1) = 2 wsum J + 2 s_J
  (no subtraction). If every s_j ≤ A and s_j ≤ B 4^j and A B ≤ D^2, then wsum s J ≤ 4 D 2^J (geo) — the square-root
  free form of "sum over scales of min(A 2^-j, B 2^j) ≤ 4 sqrt(AB)". Proof: lower part (lo_part), upper part
  (up_part), the first scale where A ≤ D 2^j (first_or), and the cross bound (cross).
    wsum_one, lo_part, up_part, first_or, cross, geo
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccGeoCut

def wsum (s : Nat → Nat) : Nat → Nat
  | 0 => 0
  | J + 1 => 2 * wsum s J + 2 * s J

theorem wsum_mono (s t : Nat → Nat) (h : ∀ j, s j ≤ t j) : ∀ J, wsum s J ≤ wsum t J
  | 0 => Nat.le_refl 0
  | J + 1 => Nat.add_le_add (Nat.mul_le_mul_left 2 (wsum_mono s t h J)) (Nat.mul_le_mul_left 2 (h J))

theorem wsum_one : ∀ J, wsum (fun _ => 1) J + 2 ≤ 2 * 2 ^ J
  | 0 => Nat.le_refl 2
  | J + 1 => by
    show 2 * wsum (fun _ => 1) J + 2 * 1 + 2 ≤ 2 * (2 ^ J * 2)
    have ih := wsum_one J
    have h2 := Nat.mul_le_mul_left 2 ih
    rw [show 2 * (2 ^ J * 2) = 2 * (2 * 2 ^ J) by rw [Nat.mul_comm (2 ^ J) 2]]
    rw [show 2 * wsum (fun _ => 1) J + 2 * 1 + 2 = 2 * (wsum (fun _ => 1) J + 2) by lib_nat]
    exact h2

theorem lo_part (s : Nat → Nat) (B : Nat) (hB : ∀ j, s j ≤ B * (2 ^ j * 2 ^ j)) : ∀ J, wsum s J ≤ B * (2 ^ J * 2 ^ J)
  | 0 => Nat.zero_le _
  | J + 1 => by
    show 2 * wsum s J + 2 * s J ≤ B * (2 ^ J * 2 * (2 ^ J * 2))
    have h := Nat.add_le_add (Nat.mul_le_mul_left 2 (lo_part s B hB J)) (Nat.mul_le_mul_left 2 (hB J))
    refine Nat.le_trans h (Nat.le_of_eq ?_)
    generalize 2 ^ J = p
    lib_nat

theorem up_part (s : Nat → Nat) (A : Nat) (hA : ∀ j, s j ≤ A) (J' : Nat) : ∀ r,
    wsum s (J' + r) + 2 * A ≤ 2 ^ r * (wsum s J' + 2 * A)
  | 0 => by rw [Nat.pow_zero, Nat.one_mul]; exact Nat.le_refl _
  | r + 1 => by
    show 2 * wsum s (J' + r) + 2 * s (J' + r) + 2 * A ≤ 2 ^ r * 2 * (wsum s J' + 2 * A)
    have ih := up_part s A hA J' r
    have h1 : 2 * wsum s (J' + r) + 2 * s (J' + r) + 2 * A ≤ 2 * (wsum s (J' + r) + 2 * A) := by
      rw [show 2 * (wsum s (J' + r) + 2 * A) = 2 * wsum s (J' + r) + 2 * A + 2 * A by lib_nat]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hA _)) _) _
    refine Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 2 ih) (Nat.le_of_eq ?_))
    generalize 2 ^ r = p
    lib_nat

theorem first_or (A D : Nat) : ∀ J, (∃ J', J' ≤ J ∧ A ≤ D * 2 ^ J' ∧ ∀ j, j < J' → D * 2 ^ j < A) ∨
    (∀ j, j ≤ J → D * 2 ^ j < A)
  | 0 => by
    match Nat.lt_or_ge (D * 2 ^ 0) A with
    | .inl l =>
      exact .inr (fun j hj => by
        have e : j = 0 := Nat.le_antisymm hj (Nat.zero_le j)
        rw [e]; exact l)
    | .inr g => exact .inl ⟨0, Nat.le_refl 0, g, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | J + 1 => by
    match first_or A D J with
    | .inl ⟨J', h1, h2, h3⟩ => exact .inl ⟨J', Nat.le_trans h1 (Nat.le_succ J), h2, h3⟩
    | .inr hall =>
      match Nat.lt_or_ge (D * 2 ^ (J + 1)) A with
      | .inl l =>
        exact .inr (fun j hj => by
          match Nat.lt_or_ge j (J + 1) with
          | .inl lj => exact hall j (Nat.le_of_lt_succ lj)
          | .inr gj =>
            have e : j = J + 1 := Nat.le_antisymm hj gj
            rw [e]; exact l)
      | .inr g => exact .inl ⟨J + 1, Nat.le_refl _, g, fun j hj => hall j (Nat.le_of_lt_succ hj)⟩

/-- **Cross bound:** A B ≤ D^2 and D 2^j < A give B 2^j ≤ D. -/
theorem cross (A B D j : Nat) (hD : A * B ≤ D * D) (hj : D * 2 ^ j < A) : B * 2 ^ j ≤ D := by
  match Nat.lt_or_ge D (B * 2 ^ j) with
  | .inr g => exact g
  | .inl l =>
    have m := Nat.mul_le_mul hj l
    have m2 : A * (B * 2 ^ j) ≤ D * D * 2 ^ j := by
      rw [show A * (B * 2 ^ j) = A * B * 2 ^ j by lib_nat]
      exact Nat.mul_le_mul_right _ hD
    have m3 := Nat.le_trans m m2
    generalize 2 ^ j = p at m3
    rw [show (D * p + 1) * (D + 1) = D * D * p + (D * p + D + 1) by lib_nat] at m3
    exact absurd (Nat.le_trans (Nat.le_add_right (D * D * p + 1) (D * p + D)) (Nat.le_trans
      (Nat.le_of_eq (by lib_nat)) m3)) (Nat.not_succ_le_self _)

theorem pow2_add (a : Nat) : ∀ r, 2 ^ (a + r) = 2 ^ a * 2 ^ r
  | 0 => by rw [Nat.pow_zero, Nat.mul_one]; rfl
  | r + 1 => by
    show 2 ^ (a + r) * 2 = 2 ^ a * (2 ^ r * 2)
    rw [pow2_add a r]
    generalize 2 ^ a = p
    generalize 2 ^ r = t
    lib_nat

/-- **Geometric cutoff.** -/
theorem geo (s : Nat → Nat) (A B D J : Nat) (hA : ∀ j, s j ≤ A) (hB : ∀ j, s j ≤ B * (2 ^ j * 2 ^ j))
    (hD : A * B ≤ D * D) : wsum s J ≤ 4 * D * 2 ^ J := by
  match first_or A D J with
  | .inr hall =>
    have c := cross A B D J hD (hall J (Nat.le_refl J))
    refine Nat.le_trans (lo_part s B hB J) ?_
    rw [show B * (2 ^ J * 2 ^ J) = B * 2 ^ J * 2 ^ J by lib_nat]
    refine Nat.le_trans (Nat.mul_le_mul_right _ c) ?_
    rw [show 4 * D * 2 ^ J = D * 2 ^ J + 3 * D * 2 ^ J by lib_nat]
    exact Nat.le_add_right _ _
  | .inl ⟨J', h1, h2, h3⟩ =>
    match Nat.le.dest h1 with
    | ⟨r, hr⟩ =>
      rw [← hr]
      have u := up_part s A hA J' r
      have w := Nat.le_trans (Nat.le_add_right (wsum s (J' + r)) (2 * A)) u
      refine Nat.le_trans w ?_
      have bnd : wsum s J' + 2 * A ≤ 4 * D * 2 ^ J' := by
        cases J' with
        | zero =>
          show 0 + 2 * A ≤ 4 * D * 2 ^ 0
          rw [Nat.zero_add, Nat.pow_zero, Nat.mul_one]
          have h2' : A ≤ D := by have t := h2; rw [Nat.pow_zero, Nat.mul_one] at t; exact t
          rw [show 4 * D = 2 * D + 2 * D by lib_nat]
          exact Nat.le_trans (Nat.mul_le_mul_left 2 h2') (Nat.le_add_right _ _)
        | succ q =>
          have c := cross A B D q hD (h3 q (Nat.lt_succ_self q))
          have lo := lo_part s B hB (q + 1)
          have lo' : wsum s (q + 1) ≤ 2 * D * 2 ^ (q + 1) := by
            refine Nat.le_trans lo ?_
            show B * (2 ^ q * 2 * (2 ^ q * 2)) ≤ 2 * D * (2 ^ q * 2)
            rw [show B * (2 ^ q * 2 * (2 ^ q * 2)) = 2 * (B * 2 ^ q) * (2 ^ q * 2) by lib_nat]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 c)
          have a2 : 2 * A ≤ 2 * D * 2 ^ (q + 1) := by
            rw [show 2 * D * 2 ^ (q + 1) = 2 * (D * 2 ^ (q + 1)) by lib_nat]
            exact Nat.mul_le_mul_left 2 h2
          refine Nat.le_trans (Nat.add_le_add lo' a2) (Nat.le_of_eq ?_)
          generalize 2 ^ (q + 1) = p
          lib_nat
      refine Nat.le_trans (Nat.mul_le_mul_left _ bnd) (Nat.le_of_eq ?_)
      rw [pow2_add J' r]
      generalize 2 ^ J' = p
      generalize 2 ^ r = t
      lib_nat

end LibAccGeoCut

#print axioms LibAccGeoCut.wsum_mono
#print axioms LibAccGeoCut.wsum_one
#print axioms LibAccGeoCut.lo_part
#print axioms LibAccGeoCut.up_part
#print axioms LibAccGeoCut.first_or
#print axioms LibAccGeoCut.cross
#print axioms LibAccGeoCut.pow2_add
#print axioms LibAccGeoCut.geo
