/-
  lib/acc/AccKrwIter.lean — T46 shared library, P vs NP cell 5' (round 75): the iteration arithmetic of the
  KRW-type route. If each composition level multiplies the formula cost by at least A (krw_acc for the outer
  function f, A ≈ L(f)^{1−ε}), then after k levels the cost is at least A^k times the base (krw_iter). With A ≥ t^m
  (f on t inputs hard enough) and n = t^k inputs, the cost is at least n^m (krw_poly): for every m a large enough t
  gives cost above n^m, which is the superpolynomial bound the S5 conclusion needs (via the Sig3Lang projection).
    pw, krw_iter, pw_mul, pw_pw, krw_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Semi

namespace LibAccKrwIter

def pw (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pw a k * a

/-- **Iteration.** Multiplying by at least A at every level gives at least A^k times the base. -/
theorem krw_iter (A : Nat) (L : Nat → Nat) (h : ∀ k, A * L k ≤ L (k + 1)) : ∀ k, pw A k * L 0 ≤ L k
  | 0 => Nat.le_of_eq (Nat.one_mul _)
  | k + 1 => by
    have ih := krw_iter A L h k
    have e : pw A (k + 1) * L 0 = A * (pw A k * L 0) := by
      show pw A k * A * L 0 = A * (pw A k * L 0)
      generalize pw A k = p
      lib_nat
    rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left A ih) (h k)

theorem pw_le (a b : Nat) (hab : a ≤ b) : ∀ k, pw a k ≤ pw b k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pw_le a b hab k) hab

theorem pw_mul (a b : Nat) : ∀ k, pw (a * b) k = pw a k * pw b k
  | 0 => rfl
  | k + 1 => by
    show pw (a * b) k * (a * b) = pw a k * a * (pw b k * b)
    rw [pw_mul a b k]
    generalize pw a k = p
    generalize pw b k = q
    lib_nat

theorem pw_pw (t : Nat) : ∀ m k, pw (pw t m) k = pw (pw t k) m
  | 0, k => by
    show pw 1 k = 1
    induction k with
    | zero => rfl
    | succ k ih => show pw 1 k * 1 = 1; rw [ih]
  | m + 1, k => by
    show pw (pw t m * t) k = pw (pw t k) m * pw t k
    rw [pw_mul, pw_pw t m k]

/-- **Polynomial bound from per-level gain t^m.** With A ≥ t^m and n = t^k inputs, the cost after k levels is at
    least n^m times the base. -/
theorem krw_poly (t m A : Nat) (hA : pw t m ≤ A) (L : Nat → Nat) (h : ∀ k, A * L k ≤ L (k + 1)) (k : Nat) :
    pw (pw t k) m * L 0 ≤ L k := by
  rw [← pw_pw t m k]
  exact Nat.le_trans (Nat.mul_le_mul_right (L 0) (pw_le _ _ hA k)) (krw_iter A L h k)

end LibAccKrwIter

#print axioms LibAccKrwIter.krw_iter
#print axioms LibAccKrwIter.pw_le
#print axioms LibAccKrwIter.pw_mul
#print axioms LibAccKrwIter.pw_pw
#print axioms LibAccKrwIter.krw_poly
