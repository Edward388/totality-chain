/-
  lib/SumTwoSqFp.lean — T46 shared library: sums of two squares in F_p
  (R = F_p: every element fixed by the Frobenius, no zero divisors, 1 ≠ 0; p = k + 1 = 2m + 1):
    sum_two_sq     ∀ c, ∃ a b, a² + b² = c
    neg_one_sum    ∃ x y, x² + y² + 1 = 0
    mat_sq_neg     M = [[x, y], [y, −x]] with x² + y² = −1 satisfies M² = −I (entrywise)
    ternary_zero   x² + y² + z² has a zero with z = 1 ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SqMeet

namespace LibSumTwoSqFp
open DetChain LibRing

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Every element of F_p is a sum of two squares.** -/
theorem sum_two_sq (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) (c : R) : ∃ a b : R, K.add (K.mul a a) (K.mul b b) = c :=
  match LibSqMeet.meet K k hp hc hK h10 m hk hall (fun x => K.mul x x)
      (fun x => K.add c (K.mul (K.neg K.one) (K.mul x x)))
      (fun i j hij hj => LibSqList.sq_inj K k hp hc hK h10 m hk i j hij hj)
      (fun i j hij hj => LibSqMeet.sq_shift K k hp hc hK h10 m hk c (K.neg K.one) (Or.inr rfl) i j hij hj) with
  | ⟨i, j, _, _, e⟩ => ⟨castN K i, castN K j, by
      have e' : K.mul (castN K i) (castN K i) = K.add c (K.mul (K.neg K.one) (K.mul (castN K j) (castN K j))) := e
      rw [e']; generalize K.mul (castN K j) (castN K j) = u; lib_ring⟩

include hp hc in
theorem neg_one_sum (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) : ∃ x y : R, K.add (K.add (K.mul x x) (K.mul y y)) K.one = K.zero :=
  match sum_two_sq K k hp hc hK h10 m hk hall (K.neg K.one) with
  | ⟨x, y, h⟩ => ⟨x, y, by rw [h]; lib_ring⟩

omit [DecidableEq R] in
theorem mat_sq_neg (x y : R) (h : K.add (K.add (K.mul x x) (K.mul y y)) K.one = K.zero) :
    K.add (K.mul x x) (K.mul y y) = K.neg K.one ∧ K.add (K.mul x y) (K.mul y (K.neg x)) = K.zero ∧
    K.add (K.mul y x) (K.mul (K.neg x) y) = K.zero ∧ K.add (K.mul y y) (K.mul (K.neg x) (K.neg x)) = K.neg K.one := by
  have h1 : K.add (K.mul x x) (K.mul y y) = K.neg K.one :=
    calc K.add (K.mul x x) (K.mul y y) = K.add (K.add (K.add (K.mul x x) (K.mul y y)) K.one) (K.neg K.one) := by lib_ring
      _ = K.neg K.one := by rw [h]; lib_ring
  refine ⟨h1, by lib_ring, by lib_ring, ?_⟩
  rw [← h1]; lib_ring

include hp hc in
theorem ternary_zero (hK : NoZD K) (h10 : K.one ≠ K.zero) (m : Nat) (hk : k = 2 * m)
    (hall : ∀ x : R, pw K x (k + 1) = x) :
    ∃ x y z : R, z ≠ K.zero ∧ K.add (K.add (K.mul x x) (K.mul y y)) (K.mul z z) = K.zero :=
  match neg_one_sum K k hp hc hK h10 m hk hall with
  | ⟨x, y, h⟩ => ⟨x, y, K.one, h10, by rw [← h]; lib_ring⟩

end LibSumTwoSqFp

#print axioms LibSumTwoSqFp.sum_two_sq
#print axioms LibSumTwoSqFp.neg_one_sum
#print axioms LibSumTwoSqFp.mat_sq_neg
#print axioms LibSumTwoSqFp.ternary_zero
