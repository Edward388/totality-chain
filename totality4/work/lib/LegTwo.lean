/-
  lib/LegTwo.lean — T46 shared library, cycle 237: the values λ = 2, 1/2 of the Legendre family.

  Finite-field data (LibFFSum), q − 1 = 2h:
    hasse_two_even   h = 2j:     Hv(2) = (−1)^j C(2j, j)
    hasse_two_odd    h = 2j + 1: Hv(2) = 0
    hasse_half_val   h = 2j, 2μ = 1: Hv(μ) = μ^h (−1)^j C(2j, j)
  (y² = x(x−1)(x−2) ≅ the form x³ − x: LegSymm.hasse_refl (1 − 2 = −1) + LegHasseCM, LegInv.hasse_inv.)
  Lean 4 core only, no axioms.
-/
import lib.LegInv

namespace LibLegTwo
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibLegSymm

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
theorem hasse_two_even (j : Nat) (hn : n + 1 = 2 * (2 * j)) :
    Hv K (2 * j) (castN K 2) = K.mul (pw K (K.neg K.one) j) (castN K (C (2 * j) j)) := by
  rw [hasse_refl K hK h10 els hd hall n hlen hfer hq (2 * j) hn, show sub K K.one (castN K 2) = K.neg K.one by unfold sub; lib_ring,
    LibWilson.pw_neg_one_even]
  unfold Hv; rw [LibLegHasseCM.hasse_even]; lib_ring

include hK h10 hd hall hlen hfer hq in
theorem hasse_two_odd (j : Nat) (hn : n + 1 = 2 * (2 * j + 1)) : Hv K (2 * j + 1) (castN K 2) = K.zero := by
  rw [hasse_refl K hK h10 els hd hall n hlen hfer hq (2 * j + 1) hn, show sub K K.one (castN K 2) = K.neg K.one by unfold sub; lib_ring]
  unfold Hv; rw [LibLegHasseCM.hasse_odd]; lib_ring

include hK h10 hd hall hlen hfer hq in
theorem hasse_half_val (j : Nat) (hn : n + 1 = 2 * (2 * j)) (mu : R) (hm : K.mul (castN K 2) mu = K.one) :
    Hv K (2 * j) mu = K.mul (pw K mu (2 * j)) (K.mul (pw K (K.neg K.one) j) (castN K (C (2 * j) j))) := by
  rw [LibLegInv.hasse_inv K (2 * j) mu (castN K 2) (by rw [K.mul_comm]; exact hm),
    hasse_two_even K hK h10 els hd hall n hlen hfer hq j hn]

end LibLegTwo

#print axioms LibLegTwo.hasse_two_even
#print axioms LibLegTwo.hasse_two_odd
#print axioms LibLegTwo.hasse_half_val
