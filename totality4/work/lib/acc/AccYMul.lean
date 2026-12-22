import lib.acc.AccYExp
/-
  lib/acc/AccYMul.lean — T46 shared library, P vs NP cell 5' (round 438, Smolensky lemma part 2: monomial products).
  Since y(b)^2 ≡ 1 mod 3, the product of two ±1 monomials is the monomial of the symmetric difference (ymon_mul),
  a monomial squared is 1 (ymon_sq), and the full monomial times ymon s is the monomial of the complement of s
  (ymon_compl).
    fac_mul, ymon_congr, ymon_mul, ymon_none, ymon_sq, ymon_compl
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccYMul
open LibMod
open LibAccYExp (yv ymon)

theorem fac_mul (s t c : Bool) : md 3 (cond s (yv c) 1 * cond t (yv c) 1) = md 3 (cond (xor s t) (yv c) 1) := by
  cases s <;> cases t <;> cases c <;> rfl

theorem ymon_congr (s t x : Nat → Bool) : ∀ n, (∀ i, i < n → s i = t i) → ymon s x n = ymon t x n
  | 0, _ => rfl
  | n + 1, h => by
    show ymon s x n * cond (s n) (yv (x n)) 1 = ymon t x n * cond (t n) (yv (x n)) 1
    rw [ymon_congr s t x n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- **The product of two ±1 monomials is the monomial of the symmetric difference.** -/
theorem ymon_mul (s t x : Nat → Bool) : ∀ n,
    md 3 (ymon s x n * ymon t x n) = md 3 (ymon (fun i => xor (s i) (t i)) x n)
  | 0 => rfl
  | n + 1 => by
    show md 3 (ymon s x n * cond (s n) (yv (x n)) 1 * (ymon t x n * cond (t n) (yv (x n)) 1))
      = md 3 (ymon (fun i => xor (s i) (t i)) x n * cond (xor (s n) (t n)) (yv (x n)) 1)
    have e : ymon s x n * cond (s n) (yv (x n)) 1 * (ymon t x n * cond (t n) (yv (x n)) 1)
        = (ymon s x n * ymon t x n) * (cond (s n) (yv (x n)) 1 * cond (t n) (yv (x n)) 1) := by
      generalize ymon s x n = a
      generalize ymon t x n = b
      generalize cond (s n) (yv (x n)) 1 = c
      generalize cond (t n) (yv (x n)) 1 = d
      lib_nat
    rw [e, md_mul (by decide : 0 < 3), ymon_mul s t x n, fac_mul, ← md_mul (by decide : 0 < 3)]

theorem ymon_none (x : Nat → Bool) : ∀ n, ymon (fun _ => false) x n = 1
  | 0 => rfl
  | n + 1 => by
    show ymon (fun _ => false) x n * 1 = 1
    rw [Nat.mul_one, ymon_none x n]

/-- **A ±1 monomial squared is 1 mod 3.** -/
theorem ymon_sq (s x : Nat → Bool) (n : Nat) : md 3 (ymon s x n * ymon s x n) = 1 := by
  rw [ymon_mul, ymon_congr _ (fun _ => false) x n (fun i _ => by cases s i <;> rfl), ymon_none]
  rfl

/-- **The full monomial times ymon s is the monomial of the complement.** -/
theorem ymon_compl (s x : Nat → Bool) (n : Nat) :
    md 3 (ymon (fun _ => true) x n * ymon s x n) = md 3 (ymon (fun i => !s i) x n) := by
  rw [ymon_mul, ymon_congr _ (fun i => !s i) x n (fun i _ => by cases s i <;> rfl)]

end LibAccYMul

#print axioms LibAccYMul.fac_mul
#print axioms LibAccYMul.ymon_congr
#print axioms LibAccYMul.ymon_mul
#print axioms LibAccYMul.ymon_none
#print axioms LibAccYMul.ymon_sq
#print axioms LibAccYMul.ymon_compl
