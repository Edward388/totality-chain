/-
  bsd/GaussNorm.lean — T39 goal BB-1q-4a (toward the primary factorization in Z[i]): the norm N(a) = a1^2 + a2^2
  is multiplicative, divisors have norms dividing the norm, and the elements of norm 1 are units:
      N(a b) = N(a) N(b)                                   (norm_mul)
      d | a   gives   N(a) = N(d) N(c) for some c          (dvd_norm)
      d u = 1 gives   N(d) N(u) = 1                         (unit_norm)
      N(d) = 1 gives  d conj(d) = 1                         (unit_of_norm1)
    conj, conj_mul, norm_mul, dvd_norm, unit_norm, unit_of_norm1
  Lean 4 core plus bsd/GaussEuclid. Proofs by hand.
-/
import bsd.GaussEuclid

namespace GaussNorm
open LibInt EulerMatch GaussEuclid

/-- The conjugate. -/
def conj (u : Int × Int) : Int × Int := (u.1, -u.2)

/-- **u conj(u) = (N(u), 0).** -/
theorem conj_mul (u : Int × Int) : gmul u (conj u) = (gnormI u, 0) := by
  show (u.1 * u.1 - u.2 * -u.2, u.1 * -u.2 + u.2 * u.1) = (u.1 * u.1 + u.2 * u.2, 0)
  exact pe _ _ _ _ (by lib_int) (by lib_int)

/-- **The norm is multiplicative.** -/
theorem norm_mul (a b : Int × Int) : gnormI (gmul a b) = gnormI a * gnormI b := by
  show (a.1 * b.1 - a.2 * b.2) * (a.1 * b.1 - a.2 * b.2) + (a.1 * b.2 + a.2 * b.1) * (a.1 * b.2 + a.2 * b.1)
    = (a.1 * a.1 + a.2 * a.2) * (b.1 * b.1 + b.2 * b.2)
  lib_int

/-- **The norm of a divisor divides the norm.** -/
theorem dvd_norm (d a : Int × Int) (h : GDvd d a) : ∃ c : Int × Int, gnormI a = gnormI d * gnormI c := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [hc]; exact norm_mul d c⟩

/-- **A unit has norm product 1.** -/
theorem unit_norm (d u : Int × Int) (h : gmul d u = (1, 0)) : gnormI d * gnormI u = 1 := by
  rw [← norm_mul d u, h]
  rfl

/-- **An element of norm 1 is a unit, with inverse its conjugate.** -/
theorem unit_of_norm1 (d : Int × Int) (h : gnormI d = 1) : gmul d (conj d) = (1, 0) := by
  rw [conj_mul d, h]

end GaussNorm

#print axioms GaussNorm.conj
#print axioms GaussNorm.conj_mul
#print axioms GaussNorm.norm_mul
#print axioms GaussNorm.dvd_norm
#print axioms GaussNorm.unit_norm
#print axioms GaussNorm.unit_of_norm1
