/-
  ns/SqRoot.lean — T37 cycle 853 (goal G562): square bounds give value bounds, over any ordered ring without zero
  divisors (ℚ included):  A ≥ 0, a² ≤ A²  ⇒  a ≤ A.
  Used to turn the energy bound a_n² ≤ 2E_0 ≤ A² into the mode bound a_{n+1} ≤ A required by rate_bound (uniform
  remainder ρ in the CFL-version weighted bound).

  Lean 4 core plus ns/YoungM (pos_cancel), ns/GoodModesQ, lib/RingTac.
    le_of_sq_le   the statement
-/
import ns.YoungM

namespace SqRoot
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge YoungM

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem le_of_sq_le (a A : R) (hA : O.nn A) (h : Le K O.toCone (K.mul a a) (K.mul A A)) : Le K O.toCone a A := by
  cases O.total a A with
  | inl l => exact l
  | inr l =>
    -- A ≤ a: write a = A + d, d ≥ 0; then a² = A² + d(2A + d) ≤ A² forces d(2A + d) ≤ 0, so d(2A + d) = 0
    cases l with
    | intro d hd =>
      have ha : a = K.add A d := hd.2.symm
      cases h with
      | intro e he =>
        -- (A + d)² + e = A²  ⇒  d(2A + d) + e = 0
        have z : K.add (K.mul d (K.add (K.add A A) d)) e = K.zero := by
          have t : K.add (K.mul d (K.add (K.add A A) d)) e
              = K.add (K.add (K.mul a a) e) (K.neg (K.mul A A)) := by rw [ha]; lib_ring
          rw [t, he.2]; lib_ring
        have nn1 : O.nn (K.mul d (K.add (K.add A A) d)) := O.nn_mul _ _ hd.1 (O.nn_add _ _ (O.nn_add _ _ hA hA) hd.1)
        have z1 : K.mul d (K.add (K.add A A) d) = K.zero := nn_sum_zero K O _ _ nn1 he.1 z
        -- d = 0 or 2A + d = 0; in the second case d = 0 too (both ≥ 0)
        have d0 : d = K.zero := by
          cases O.noZD _ _ z1 with
          | inl q => exact q
          | inr q =>
            have : K.add (K.add A A) d = K.zero := q
            exact (nn_sum_zero K O _ _ hd.1 (O.nn_add _ _ hA hA) (by rw [K.add_comm]; exact this))
        rw [ha, d0]; exact ⟨K.zero, O.nn_zero, by lib_ring⟩

end Gen

end SqRoot

#print axioms SqRoot.le_of_sq_le
