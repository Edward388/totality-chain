/-
  lib/MultUnique.lean — T46 shared library, cycle 774 (G693–G695): uniqueness of multiplicative functions and the global Euler product L(A ⊕ B) = L(A)L(B).

    split_one     n ≥ 2 ⇒ n = q^(e+1)·n₀, q prime, q ∤ n₀, 0 < n₀ < n
    mult_unique   multiplicative f, g agreeing on all prime powers agree for all n > 0
    euler_dsum    matrices A_p, B_p for each prime: if the prime-power values of multiplicative a_A, a_B, a_{A⊕B} are the inverse coefficients of the local factors, then
                  a_{A⊕B} = a_A ⋆ a_B  (all n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirLocal
import lib.PhiFact

namespace LibMultUnique
open DetChain LibRing LibTPoly LibTPInv LibTPDirichlet LibPrimePow

variable {R : Type} (K : CRing R)

theorem lt_mul_left {a b : Nat} (ha : 2 ≤ a) (hb : 0 < b) : b < a * b :=
  Nat.lt_of_lt_of_le (show b < 2 * b by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hb) (Nat.mul_le_mul_right b ha)

theorem split_one {n : Nat} (hn : 2 ≤ n) : ∃ q e n0, Prime q ∧ n = q ^ (e + 1) * n0 ∧ ¬ q ∣ n0 ∧ 0 < n0 ∧ n0 < n := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  obtain ⟨q, hq, hqd⟩ := exists_prime_dvd n n (Nat.le_refl n) hn
  obtain ⟨e, m, he, hm⟩ := split_q hq n n (Nat.le_refl n) hn0
  have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
  cases e with
  | zero =>
    exact absurd (show q ∣ m by rw [he] at hqd; rw [show q ^ 0 * m = m from Nat.one_mul m] at hqd; exact hqd) hm
  | succ e =>
    have hm0 : 0 < m := by
      cases m with
      | zero => rw [he] at hn0; exact absurd hn0 (Nat.lt_irrefl 0)
      | succ m => exact Nat.zero_lt_succ m
    have hpow : 2 ≤ q ^ (e + 1) := by
      show 2 ≤ q ^ e * q
      exact Nat.le_trans hq.1 (by
        have h1 : 1 ≤ q ^ e := LibMobiusPow.pw_pos hq0 e
        have := Nat.mul_le_mul_right q h1
        rw [Nat.one_mul] at this; exact this)
    exact ⟨q, e, m, hq, he, hm, hm0, by rw [he]; exact lt_mul_left hpow hm0⟩

theorem prime2 : Prime 2 := LibPhiFact.prime_of_isPrimeB (by decide)

/-- **A multiplicative function is determined by its prime-power values.** -/
theorem mult_unique (f g : Nat → R) (hf : LibDirConv.Mult K f) (hg : LibDirConv.Mult K g)
    (hpp : ∀ p k, Prime p → f (p ^ k) = g (p ^ k)) : ∀ N n, n ≤ N → 0 < n → f n = g n
  | 0, n, hN, hn => absurd (Nat.lt_of_lt_of_le hn hN) (Nat.lt_irrefl 0)
  | N + 1, n, hN, hn => by
    cases Nat.lt_or_ge n 2 with
    | inl h2 =>
      have h1 : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ h2) hn
      subst h1; exact hpp 2 0 prime2
    | inr h2 =>
      obtain ⟨q, e, m, hq, he, hm, hm0, hlt⟩ := split_one h2
      have hc : LibCRTList.cop (q ^ (e + 1)) m := cop_pow hq hm (e + 1)
      have hq0 : 0 < q := Nat.lt_trans (Nat.lt_succ_self 0) hq.1
      rw [he, hf _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc, hg _ _ (LibMobiusPow.pw_pos hq0 _) hm0 hc, hpp q (e + 1) hq,
        mult_unique f g hf hg hpp N m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hm0]

/-- **Global Euler product: a_{A⊕B} = a_A ⋆ a_B.** -/
theorem euler_dsum (n m : Nat) (Ap Bp : Nat → Nat → Nat → R) (f g h : Nat → R)
    (hf : LibDirConv.Mult K f) (hg : LibDirConv.Mult K g) (hh : LibDirConv.Mult K h)
    (hfl : ∀ p j N, Prime p → j ≤ N → f (p ^ j) = coeff K N (tinv K N (Dm K N n (Ap p))) j)
    (hgl : ∀ p j N, Prime p → j ≤ N → g (p ^ j) = coeff K N (tinv K N (Dm K N m (Bp p))) j)
    (hhl : ∀ p k, Prime p → h (p ^ k) = coeff K k (tinv K k (Dm K k (n + m) (LibEulerSum.dsum K (Ap p) (Bp p) n))) k) :
    ∀ x, 0 < x → h x = LibDirConv.dconv K f g x := fun x hx =>
  mult_unique K h (LibDirConv.dconv K f g) hh (LibDirConv.dconv_mult K f g hf hg)
    (fun p k hp => (hhl p k hp).trans (LibDirLocal.dconv_local_dsum K hp k n m k (Nat.le_refl k) (Ap p) (Bp p) f g
      (fun j hj => hfl p j k hp hj) (fun j hj => hgl p j k hp hj)).symm) x x (Nat.le_refl x) hx

end LibMultUnique

#print axioms LibMultUnique.split_one
#print axioms LibMultUnique.mult_unique
#print axioms LibMultUnique.euler_dsum

#print axioms LibMultUnique.lt_mul_left
#print axioms LibMultUnique.prime2
