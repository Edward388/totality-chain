/-
  bsd/ApGauss32.lean — T39 goal BB-1e (Gauss's congruence for E32 at the split primes): for E32 : y^2 = x^3 - x and
  every prime p = 2m + 3 with m + 1 = 2j (that is p = 4j + 1),
      a_p(E32) = (-1)^j C(2j, j)   in Z/p                                                     (ap_gauss)
  from bsd/ApHasse32.ap_hasse (a_p = (-1)^h H_p(-1), h = 2j) and the value of the Hasse sum at lambda = -1,
  lib/LegHasseCM.hasse_even (H(-1) = (-1)^j C(2j, j)), with (-1)^(2j) = 1 (lib/Wilson).
    ApGauss32    the statement
    ap_gauss     the statement
  With the Hasse bound |a_p| <= 2 sqrt p (cell P3') this fixes a_p at the split primes (a_p is the integer of
  absolute value < p/2 in this class for p > 16).
  Lean 4 core plus bsd/ApHasse32, lib/LegHasseCM. Proofs by hand.
-/
import bsd.ApHasse32
import lib.LegHasseCM

namespace ApGauss32
open Open.BSDF DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibBinom BB1Stmt ApHasse32

/-- a_p(E32) = (-1)^j C(2j, j) in Z/p at every prime p = 4j + 1. -/
def ApGauss32 : Prop :=
  ∀ m j : Nat, Prime1 (k m) → m + 1 = 2 * j →
    castZ (znR (k m)) (ap e32 (k m + 1))
      = (znR (k m)).mul (pw (znR (k m)) ((znR (k m)).neg (znR (k m)).one) j) (castN (znR (k m)) (C (2 * j) j))

/-- **Gauss's congruence for E32.** -/
theorem ap_gauss : ApGauss32 := fun m j hp hm => by
  have e := ap_hasse m hp
  rw [hm] at e
  rw [e, LibLegHasseCM.hasse_even (znR (k m)) j, LibWilson.pw_neg_one_even (znR (k m)) j]
  lib_ring

end ApGauss32

#print axioms ApGauss32.ApGauss32
#print axioms ApGauss32.ap_gauss
