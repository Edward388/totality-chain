/-
  lib/acc/AccEwParam.lean — T46 shared library, P vs NP cell 4 (A3-EW): the parameter step of the algorithmic method
  (Williams; Murray–Williams) as Nat inequalities, with the savings exponent ε = p/q written as integer powers. The
  ACC0 SAT algorithm applies to a check circuit of size S on ℓ inputs when log S ≤ ℓ^ε, i.e. (log S)^q ≤ ℓ^p. With
  a = log n:
    nqp_ok      NQP: ℓ = a^c, log S = K·a; if p·c ≥ q + 1 and a ≥ K^q then (K·a)^q ≤ (a^c)^p — the algorithm applies
    np_fails    NP: ℓ = c·a, log S ≥ a; if p < q and a > c^p then (c·a)^p < (log S)^q — it never applies
    loss_wall   the k ↦ k^4 loss of the witness / Eval-Gate step: k ≥ 2 ⇒ k + 1 < k^4 (survey 4.3)
  These are the conditions read off A3EW_SURVEY 2.2, 2.3 and 4.1 (Murray–Williams SICOMP 2020, §6).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwSplit

namespace LibAccEwParam

theorem pow_add' (a : Nat) : ∀ m n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | m, 0 => (Nat.mul_one _).symm
  | m, n + 1 => by
    show a ^ (m + n) * a = a ^ m * (a ^ n * a)
    rw [pow_add' a m n]
    generalize a ^ m = A
    generalize a ^ n = B
    lib_nat

theorem mul_pow' (x y : Nat) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n
  | 0 => rfl
  | n + 1 => by
    show (x * y) ^ n * (x * y) = x ^ n * x * (y ^ n * y)
    rw [mul_pow' x y n]
    generalize x ^ n = A
    generalize y ^ n = B
    show A * B * (x * y) = A * x * (B * y)
    lib_nat

theorem pow_mul' (a : Nat) (m : Nat) : ∀ n : Nat, (a ^ m) ^ n = a ^ (m * n)
  | 0 => by rw [Nat.mul_zero]; rfl
  | n + 1 => by
    show (a ^ m) ^ n * a ^ m = a ^ (m * (n + 1))
    rw [pow_mul' a m n, ← pow_add' a (m * n) m, Nat.mul_succ]

theorem pow_le_base {x y : Nat} (h : x ≤ y) : ∀ n : Nat, x ^ n ≤ y ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (pow_le_base h n) h

theorem one_le_pow (a : Nat) (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (Nat.le_of_eq rfl : 1 ≤ 1 * 1) (Nat.mul_le_mul (one_le_pow a ha n) ha)

theorem pow_le_exp {a : Nat} (ha : 1 ≤ a) : ∀ {m n : Nat}, m ≤ n → a ^ m ≤ a ^ n := by
  intro m n h
  have ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, pow_add' a m d]
  have h1 : 1 ≤ a ^ d := one_le_pow a ha d
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ h1)

/-- **NQP: the algorithm applies.** -/
theorem nqp_ok (K a c p q : Nat) (ha : 1 ≤ a) (hc : q + 1 ≤ p * c) (hK : K ^ q ≤ a) : (K * a) ^ q ≤ (a ^ c) ^ p := by
  rw [mul_pow', pow_mul']
  have h1 : K ^ q * a ^ q ≤ a * a ^ q := Nat.mul_le_mul_right _ hK
  have h2 : a * a ^ q = a ^ (q + 1) := by
    show a * a ^ q = a ^ q * a
    exact Nat.mul_comm _ _
  have h3 : a ^ (q + 1) ≤ a ^ (c * p) := pow_le_exp ha (Nat.le_trans hc (Nat.le_of_eq (Nat.mul_comm p c)))
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) h3)

/-- **NP: the algorithm never applies once a > c^p.** -/
theorem np_fails (L a c p q : Nat) (hpq : p < q) (ha : c ^ p < a) (hL : a ≤ L) : (c * a) ^ p < L ^ q := by
  rw [mul_pow']
  have ⟨d, hd⟩ := Nat.le.dest hpq
  have h0 : 1 ≤ a := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  -- (c·a)^p = c^p a^p < a · a^p = a^(p+1) ≤ a^q ≤ L^q
  have h1 : c ^ p * a ^ p < a * a ^ p := Nat.mul_lt_mul_of_pos_right ha (one_le_pow a h0 p)
  have h2 : a * a ^ p = a ^ (p + 1) := by
    show a * a ^ p = a ^ p * a
    exact Nat.mul_comm _ _
  have h3 : a ^ (p + 1) ≤ a ^ q := pow_le_exp h0 (by rw [← hd]; exact Nat.le_add_right _ _)
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_of_eq h2) (Nat.le_trans h3 (pow_le_base hL q)))

/-- **The k ↦ k^4 loss wall.** -/
theorem loss_wall (k : Nat) (hk : 2 ≤ k) : k + 1 < k ^ 4 := by
  have h2 : k + 1 < k * k := by
    have ⟨d, hd⟩ := Nat.le.dest hk
    rw [← hd]
    show 2 + d + 1 < (2 + d) * (2 + d)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
      show 2 + d + 2 ≤ (2 + d) * (2 + d)
      rw [show (2 + d) * (2 + d) = 2 + d + 2 + (d + d * d + d + d) by lib_nat]
      exact Nat.le_add_right _ _)
  have h0 : 1 ≤ k := Nat.le_trans (Nat.le_succ 1) hk
  have h3 : k * k ≤ k ^ 4 := by
    show k * k ≤ k ^ 2 * k * k
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_eq (Nat.one_mul k).symm) (Nat.mul_le_mul_right _ (one_le_pow k h0 2)))
  exact Nat.lt_of_lt_of_le h2 h3

end LibAccEwParam

#print axioms LibAccEwParam.pow_add'
#print axioms LibAccEwParam.mul_pow'
#print axioms LibAccEwParam.pow_mul'
#print axioms LibAccEwParam.pow_le_base
#print axioms LibAccEwParam.one_le_pow
#print axioms LibAccEwParam.pow_le_exp
#print axioms LibAccEwParam.nqp_ok
#print axioms LibAccEwParam.np_fails
#print axioms LibAccEwParam.loss_wall
