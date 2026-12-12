/-
  bsd/HasseConverse.lean — T39 cycle 157: the converse of HasseDeg, every ordered commutative ring.

  Lean 4 core plus bsd/HasseDeg (two, hasse_from_deg), lib/RingTac. With Q(m, n) = m² − a m n + p n²:
      4·Q(m, n) = (2m − a n)² + (4p − a²) n²
  so 4p − a² ≥ 0 ⇒ 4Q(m, n) ≥ 0 for all m, n (with hasse_from_deg: the two conditions are equivalent up to 4).
  Reading: the Hasse bound is exactly the nonnegativity of the degree form on Z[φ] (up to the factor 4).
-/
import bsd.HasseDeg
import lib.RingTac

namespace HasseConverse
open DetChain NSChain LibRing HasseDeg

variable {R : Type} (K : CRing R)

def form (a p m n : R) : R := K.add (K.add (K.mul m m) (K.neg (K.mul (K.mul a m) n))) (K.mul p (K.mul n n))

theorem four_form (a p m n : R) :
    K.mul (K.mul (two K) (two K)) (form K a p m n)
      = K.add (K.mul (K.add (K.mul (two K) m) (K.neg (K.mul a n))) (K.add (K.mul (two K) m) (K.neg (K.mul a n))))
              (K.mul (K.add (K.mul (K.mul (two K) (two K)) p) (K.neg (K.mul a a))) (K.mul n n)) := by
  unfold form two; lib_ring

/-- **Converse of Hasse from the degree.** -/
theorem deg_from_hasse (P : Cone K) (a p : R)
    (h : P.nn (K.add (K.mul (K.mul (two K) (two K)) p) (K.neg (K.mul a a)))) (m n : R) :
    P.nn (K.mul (K.mul (two K) (two K)) (form K a p m n)) := by
  rw [four_form K a p m n]
  exact P.nn_add _ _ (P.nn_sq _) (P.nn_mul _ _ h (P.nn_sq n))

end HasseConverse

#print axioms HasseConverse.four_form
#print axioms HasseConverse.deg_from_hasse
