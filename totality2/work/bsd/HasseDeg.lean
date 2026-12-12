/-
  bsd/HasseDeg.lean — T39 cycle 2: Hasse's bound from the positivity of the degree.

  Lean 4 core plus NSChain (CRing, Cone). If the quadratic form
      deg(m − nφ) = m² − a m n + p n²
  is nonnegative for all m, n (it is the degree of the isogeny m − nφ, φ = Frobenius with
  φ² − aφ + p = 0), then 4p − a² ≥ 0, i.e. a² ≤ 4p (Hasse). Every ordered commutative ring.
  Remaining for Hasse at every p (OPEN_LEMMAS_BSD): hasse_H1 (general point count),
  hasse_H2 (φ² − aφ + p = 0, checked in Zeta2 for small p), and deg ≥ 0 on Z[φ].
-/
import NSChain

namespace HasseDeg
open DetChain NSChain

section Ring
variable {R : Type} (K : CRing R)

def two : R := K.add K.one K.one

theorem mul_two (x : R) : K.mul x (two K) = K.add x x := by
  unfold two
  rw [K.distrib, K.mul_comm x K.one, K.one_mul]

theorem neg_add2 (x y : R) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  apply (neg_unique K _ _ _).symm
  rw [add_mid4 K, add_neg' K, add_neg' K, K.zero_add]

/-- The form at (m, n) = (a, 2) equals 4p − a² (with 4 = 2·2). -/
theorem form_at_a_two (a p : R) :
    K.add (K.add (K.mul a a) (K.neg (K.mul (K.mul a a) (two K)))) (K.mul p (K.mul (two K) (two K)))
      = K.add (K.mul (K.mul (two K) (two K)) p) (K.neg (K.mul a a)) := by
  rw [mul_two K (K.mul a a), neg_add2 K, ← K.add_assoc, K.add_neg, K.zero_add, K.add_comm,
    K.mul_comm p]

/-- **Hasse from the degree.** If m² − a m n + p n² ≥ 0 for all m, n, then 4p − a² ≥ 0. -/
theorem hasse_from_deg (P : Cone K) (a p : R)
    (hdeg : ∀ m n, P.nn (K.add (K.add (K.mul m m) (K.neg (K.mul (K.mul a m) n))) (K.mul p (K.mul n n)))) :
    P.nn (K.add (K.mul (K.mul (two K) (two K)) p) (K.neg (K.mul a a))) := by
  have h := hdeg a (two K)
  rw [form_at_a_two K a p] at h
  exact h

end Ring

end HasseDeg

#print axioms HasseDeg.mul_two
#print axioms HasseDeg.neg_add2
#print axioms HasseDeg.form_at_a_two
#print axioms HasseDeg.hasse_from_deg
