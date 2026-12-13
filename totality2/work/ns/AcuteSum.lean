/-
  ns/AcuteSum.lean — T37 goal NS-CN1c-5 (summing the coordinates): sums over i < n of rationals, termwise comparison,
  a sum of nonnegative terms is at least any one term, and the product bound |a| ≤ L, |b| ≤ ρ ⇒ 2ab ≤ 2Lρ. With
  ns/ClampFix every coordinate of an approximate fixed point has 2(s_i − y_i)s_i ≤ 2Lρ, so 2(λP(s), s) ≤ 2nLρ, and a
  cut coordinate gives |s|² ≥ (ρ − L)²: the inputs of ns/AcuteBox.acute_contra.
    sumQ, sum_nn, sum_le, sum_ge_one, prod_bound, sum_double
  Lean 4 core plus lib/RatField. Proofs by hand.
-/
import lib.RatField

namespace AcuteSum
open LibRat LibRing

/-- Σ_{i<n} f i. -/
def sumQ (f : Nat → Q) : Nat → Q
  | 0 => ratR.zero
  | k + 1 => ratR.add (sumQ f k) (f k)

theorem sum_nn (f : Nat → Q) : ∀ n, (∀ i, i < n → ratPos.nn (f i)) → ratPos.nn (sumQ f n)
  | 0, _ => ratPos.nn_zero
  | k + 1, h => ratPos.nn_add _ _ (sum_nn f k (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- **Termwise comparison of sums.** -/
theorem sum_le (f g : Nat → Q) : ∀ n, (∀ i, i < n → ratPos.nn (ratR.add (f i) (ratR.neg (g i)))) →
    ratPos.nn (ratR.add (sumQ f n) (ratR.neg (sumQ g n)))
  | 0, _ => by
    show ratPos.nn (ratR.add ratR.zero (ratR.neg ratR.zero))
    have e : ratR.add ratR.zero (ratR.neg ratR.zero) = ratR.zero := by lib_ring
    rw [e]
    exact ratPos.nn_zero
  | k + 1, h => by
    show ratPos.nn (ratR.add (ratR.add (sumQ f k) (f k)) (ratR.neg (ratR.add (sumQ g k) (g k))))
    have e : ratR.add (ratR.add (sumQ f k) (f k)) (ratR.neg (ratR.add (sumQ g k) (g k)))
        = ratR.add (ratR.add (sumQ f k) (ratR.neg (sumQ g k))) (ratR.add (f k) (ratR.neg (g k))) := by lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (sum_le f g k (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- **A sum of nonnegative terms is at least each term's excess over R.** -/
theorem sum_ge_one (f : Nat → Q) (R : Q) : ∀ n, (∀ i, i < n → ratPos.nn (f i)) → ∀ j, j < n →
    ratPos.nn (ratR.add (f j) (ratR.neg R)) → ratPos.nn (ratR.add (sumQ f n) (ratR.neg R))
  | 0, _, _, hj, _ => absurd hj (Nat.not_succ_le_zero _)
  | k + 1, h, j, hj, hR => by
    show ratPos.nn (ratR.add (ratR.add (sumQ f k) (f k)) (ratR.neg R))
    cases Nat.lt_or_ge j k with
    | inl hlt =>
      have ih := sum_ge_one f R k (fun i hi => h i (Nat.lt_succ_of_lt hi)) j hlt hR
      have e : ratR.add (ratR.add (sumQ f k) (f k)) (ratR.neg R)
          = ratR.add (ratR.add (sumQ f k) (ratR.neg R)) (f k) := by lib_ring
      rw [e]
      exact ratPos.nn_add _ _ ih (h k (Nat.lt_succ_self k))
    | inr hge =>
      have ejk : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) hge
      rw [ejk] at hR
      have e : ratR.add (ratR.add (sumQ f k) (f k)) (ratR.neg R)
          = ratR.add (sumQ f k) (ratR.add (f k) (ratR.neg R)) := by lib_ring
      rw [e]
      exact ratPos.nn_add _ _ (sum_nn f k (fun i hi => h i (Nat.lt_succ_of_lt hi))) hR

/-- **|a| ≤ L and |b| ≤ ρ give 2ab ≤ 2Lρ.** -/
theorem prod_bound (L ρ a b : Q)
    (ha1 : ratPos.nn (ratR.add L (ratR.neg a))) (ha2 : ratPos.nn (ratR.add L a))
    (hb1 : ratPos.nn (ratR.add ρ (ratR.neg b))) (hb2 : ratPos.nn (ratR.add ρ b)) :
    ratPos.nn (ratR.add (ratR.add (ratR.mul L ρ) (ratR.mul L ρ)) (ratR.neg (ratR.add (ratR.mul a b) (ratR.mul a b)))) := by
  have e : ratR.add (ratR.add (ratR.mul L ρ) (ratR.mul L ρ)) (ratR.neg (ratR.add (ratR.mul a b) (ratR.mul a b)))
      = ratR.add (ratR.mul (ratR.add L (ratR.neg a)) (ratR.add ρ b)) (ratR.mul (ratR.add L a) (ratR.add ρ (ratR.neg b))) := by
    lib_ring
  rw [e]
  exact ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha1 hb2) (ratPos.nn_mul _ _ ha2 hb1)

theorem sum_double (f : Nat → Q) : ∀ n, sumQ (fun i => ratR.add (f i) (f i)) n = ratR.add (sumQ f n) (sumQ f n)
  | 0 => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | k + 1 => by
    show ratR.add (sumQ (fun i => ratR.add (f i) (f i)) k) (ratR.add (f k) (f k))
      = ratR.add (ratR.add (sumQ f k) (f k)) (ratR.add (sumQ f k) (f k))
    rw [sum_double f k]
    lib_ring

end AcuteSum

#print axioms AcuteSum.sumQ
#print axioms AcuteSum.sum_nn
#print axioms AcuteSum.sum_le
#print axioms AcuteSum.sum_ge_one
#print axioms AcuteSum.prod_bound
#print axioms AcuteSum.sum_double
