/-
  bsd/DblLow.lean — T39 goal G906a4-2 (part a): the doubling numerator dominates the square of the naive height.
  For R = (u/e, v/d³) on E_n (e = d²), x(2R) = N/(2vd)² with N = u² + n²e² (bsd/DblInt). Over any commutative ring with
  a positive cone, when 1 ≤ n²:
      u² ≤ N,    e² ≤ N,
  so N ≥ H(R)² for H(R) = max(|u|, e). With the common factor of N and (2vd)² bounded in terms of n (bsd/GcdDbl),
  this gives H(R)² ≤ C(n)·H(2R) (part b).
    u_le, e_le
  Lean 4 core plus NSChain (Cone, Le), ns/DyadicLarge, lib/RingTac.
-/
import ns.DyadicLarge
import lib.RingTac

namespace DblLow
open DetChain NSChain LibRing DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

/-- u² ≤ u² + n²e². -/
theorem u_le (n u e : R) : Le K P (K.mul u u) (K.add (K.mul u u) (K.mul (K.mul n n) (K.mul e e))) := by
  refine ⟨K.mul (K.mul n e) (K.mul n e), P.nn_sq _, ?_⟩
  lib_ring

/-- e² ≤ u² + n²e² when 1 ≤ n². -/
theorem e_le (n u e : R) (hn : Le K P K.one (K.mul n n)) :
    Le K P (K.mul e e) (K.add (K.mul u u) (K.mul (K.mul n n) (K.mul e e))) := by
  cases hn with
  | intro c hc =>
    refine ⟨K.add (K.mul u u) (K.mul c (K.mul e e)), P.nn_add _ _ (P.nn_sq u) (P.nn_mul _ _ hc.1 (P.nn_sq e)), ?_⟩
    rw [← hc.2]
    lib_ring

end Gen
end DblLow

#print axioms DblLow.u_le
#print axioms DblLow.e_le
