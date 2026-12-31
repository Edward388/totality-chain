/-
  lib/LegJacobi.lean — T46 shared library, cycle 52: (−1/p) and the Legendre Jacobi sum.

  p = 2m + 3 prime, (a/p) = LibLeg.leg m a (integer-valued):
    leg_neg_one_even    m + 1 even (p ≡ 1 mod 4) ⇒ (−1/p) = 1
    leg_neg_one_odd     m + 1 odd (p ≡ 3 mod 4) ⇒ (−1/p) = −1
    jacobi_leg          J(χ, χ) = Σ_x (x/p) ((1 − x)/p) = −(−1/p)
  (built on Euler's criterion leg_euler, multiplicativity, QuadSum.pair_sum.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuadSum
import lib.Wilson

namespace LibLegJac
open DetChain LibRing LibSum LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum

variable (m : Nat) (hp : Prime1 (k m))
include hp

omit hp in
theorem neg_one_ne_zero : (znR (k m)).neg (znR (k m)).one ≠ (znR (k m)).zero := by
  intro e
  have : (znR (k m)).one = (znR (k m)).zero := by
    rw [show (znR (k m)).one = (znR (k m)).neg ((znR (k m)).neg (znR (k m)).one) by lib_ring, e]; lib_ring
  have hv := congrArg Subtype.val this
  have e1 : ((znR (k m)).one).val = 1 := val_mk m 1 (one_lt m)
  rw [e1] at hv; exact Nat.noConfusion hv

omit hp in
theorem pw_neg_one_odd (j : Nat) : pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * j + 1) = (znR (k m)).neg (znR (k m)).one := by
  show (znR (k m)).mul (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) (2 * j)) ((znR (k m)).neg (znR (k m)).one) = _
  rw [LibWilson.pw_neg_one_even]; lib_ring

omit hp in
/-- p ≡ 1 (mod 4): (−1/p) = 1. -/
theorem leg_neg_one_even (j : Nat) (hj : m + 1 = 2 * j) : leg m ((znR (k m)).neg (znR (k m)).one) = 1 := by
  apply leg_one m (neg_one_ne_zero m)
  rw [hj]; exact LibWilson.pw_neg_one_even _ j

omit hp in
/-- p ≡ 3 (mod 4): (−1/p) = −1. -/
theorem leg_neg_one_odd (j : Nat) (hj : m + 1 = 2 * j + 1) : leg m ((znR (k m)).neg (znR (k m)).one) = -1 := by
  apply leg_neg m (neg_one_ne_zero m)
  rw [hj]; exact pw_neg_one_odd m j

/-- **Jacobi sum.** Σ_x (x/p)((1 − x)/p) = −(−1/p). -/
theorem jacobi_leg :
    sum ZK (fun x => leg m x * leg m (sub (znR (k m)) (znR (k m)).one x)) (allZN m)
      = - leg m ((znR (k m)).neg (znR (k m)).one) := by
  let F := znR (k m)
  -- (x/p)((1−x)/p) = (x(1−x)/p) = (−1/p)(x(x−1)/p) = (−1/p)(x(x + (−1))/p)
  have e : ∀ x, leg m x * leg m (sub F F.one x) = leg m (F.neg F.one) * leg m (F.mul x (F.add x (F.neg F.one))) := by
    intro x
    rw [← leg_mul m hp, ← leg_mul m hp]
    congr 1
    lib_ring
  rw [sum_ext ZK _ _ e]
  show sum ZK (fun x => ZK.mul (leg m (F.neg F.one)) (leg m (F.mul x (F.add x (F.neg F.one))))) (allZN m) = _
  rw [← mul_sum, pair_sum m hp (F.neg F.one) (neg_one_ne_zero m)]
  show leg m (F.neg F.one) * -1 = -leg m (F.neg F.one)
  lib_int

end LibLegJac

#print axioms LibLegJac.leg_neg_one_even
#print axioms LibLegJac.leg_neg_one_odd
#print axioms LibLegJac.jacobi_leg

#print axioms LibLegJac.neg_one_ne_zero
#print axioms LibLegJac.pw_neg_one_odd
