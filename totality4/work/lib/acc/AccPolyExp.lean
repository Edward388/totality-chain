/-
  lib/acc/AccPolyExp.lean — T46 shared library, P vs NP cell 5' (round 970, W66deg D2a). **Polynomial against
  exponential.** divmod: every N is k q + r with r < k (k >= 1), by induction, without division. succ_le_pw:
  q + 1 <= 2^q. poly_exp: (N + 1)^k <= k^k 2^N for k >= 1 (N + 1 <= k 2^q, raise to the k-th power: mul_pw,
  pw_pw, pw_mono_base). Used to absorb polynomial factors in N3 by the 2^N3 survival saving.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi
namespace LibAccPolyExp
set_option autoImplicit false

theorem pw_mono_base (k : Nat) : ∀ (a b : Nat), a ≤ b → a ^ k ≤ b ^ k := by
  intro a b h
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => exact Nat.mul_le_mul ih h

theorem mul_pw : ∀ (k a b : Nat), (a * b) ^ k = a ^ k * b ^ k
  | 0, _, _ => rfl
  | k + 1, a, b => by
    show (a * b) ^ k * (a * b) = a ^ k * a * (b ^ k * b)
    rw [mul_pw k a b]
    generalize a ^ k = p; generalize b ^ k = q; lib_nat

theorem pw_add2 (q : Nat) : ∀ r, 2 ^ q * 2 ^ r = 2 ^ (q + r)
  | 0 => Nat.mul_one _
  | r + 1 => by
    show 2 ^ q * (2 ^ r * 2) = 2 ^ (q + r) * 2
    rw [← pw_add2 q r]
    generalize 2 ^ q = p; generalize 2 ^ r = s; lib_nat

theorem pw_pw (q : Nat) : ∀ k, (2 ^ q) ^ k = 2 ^ (k * q)
  | 0 => by rw [Nat.zero_mul]; rfl
  | k + 1 => by
    show (2 ^ q) ^ k * 2 ^ q = 2 ^ ((k + 1) * q)
    rw [pw_pw q k, pw_add2, Nat.succ_mul]

theorem succ_le_pw : ∀ q, q + 1 ≤ 2 ^ q
  | 0 => Nat.le_refl 1
  | q + 1 => by
    show q + 1 + 1 ≤ 2 ^ q * 2
    have h := succ_le_pw q
    have : q + 1 + 1 ≤ (q + 1) + (q + 1) := Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le q)) (q + 1)
    refine Nat.le_trans this (Nat.le_trans (Nat.add_le_add h h) (Nat.le_of_eq ?_))
    generalize 2 ^ q = p; lib_nat

theorem pw_le_add (a r : Nat) : 2 ^ a ≤ 2 ^ (a + r) := by
  rw [← pw_add2]
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_refl 1) (succ_le_pw r |> fun h => Nat.le_trans (Nat.succ_le_succ (Nat.zero_le r)) h)))

/-- every N is k q + r with r < k (k >= 1), without division. -/
theorem divmod (k : Nat) (hk : 0 < k) : ∀ N, ∃ q r, r < k ∧ N = k * q + r
  | 0 => ⟨0, 0, hk, by rw [Nat.mul_zero]⟩
  | N + 1 => by
    obtain ⟨q, r, hr, e⟩ := divmod k hk N
    match Nat.lt_or_ge (r + 1) k with
    | .inl h => exact ⟨q, r + 1, h, by rw [e]; rfl⟩
    | .inr h =>
      have er : r + 1 = k := Nat.le_antisymm (Nat.succ_le_of_lt hr) h
      refine ⟨q + 1, 0, hk, ?_⟩
      rw [e, Nat.add_assoc, er, Nat.mul_succ, Nat.add_zero]

/-- **Polynomial against exponential: (N + 1)^k <= k^k 2^N for k >= 1.** -/
theorem poly_exp (k : Nat) (hk : 0 < k) (N : Nat) : (N + 1) ^ k ≤ k ^ k * 2 ^ N := by
  obtain ⟨q, r, hr, e⟩ := divmod k hk N
  have h1 : N + 1 ≤ k * 2 ^ q := by
    rw [e]
    have a : k * q + r + 1 ≤ k * q + k := Nat.add_le_add_left (Nat.succ_le_of_lt hr) (k * q)
    have b : k * q + k = k * (q + 1) := (Nat.mul_succ k q).symm
    exact Nat.le_trans a (Nat.le_trans (Nat.le_of_eq b) (Nat.mul_le_mul_left k (succ_le_pw q)))
  refine Nat.le_trans (pw_mono_base k _ _ h1) ?_
  rw [mul_pw, pw_pw]
  refine Nat.mul_le_mul_left _ ?_
  rw [e]
  exact pw_le_add (k * q) r

end LibAccPolyExp

#print axioms LibAccPolyExp.pw_mono_base
#print axioms LibAccPolyExp.mul_pw
#print axioms LibAccPolyExp.pw_add2
#print axioms LibAccPolyExp.pw_pw
#print axioms LibAccPolyExp.succ_le_pw
#print axioms LibAccPolyExp.pw_le_add
#print axioms LibAccPolyExp.divmod
#print axioms LibAccPolyExp.poly_exp
