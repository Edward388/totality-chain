/-
  lib/LegDemo.lean — T46 shared library, cycle 124: quadratic-residue theorems obtained by computation alone (end-to-end test).

    two_nqr_1000003     2 is not a square mod 1000003
    three_nqr_1000003   neither is 3
    six_qr_1000003      6 is a square (so there is b with 6 = b²)
  Primality (LibPrimeTest), the Euler-criterion value (LibFPM.pm) and the decision (LibLegC) all by decide — prime p = 2m + 3 with m = 500000.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PrimeTest

namespace LibLegDemo
open LibMod LibEulerCrit LibLegC LibPrimeTest

set_option maxRecDepth 20000 in
theorem hp : LibZp.Prime1 (k 500000) := prime1_of (by decide)

theorem ne0 (a : Nat) (h1 : 0 < a) (h2 : a < 1000003) : mk (k 500000) a ≠ (znR (k 500000)).zero :=
  mk_ne_zero 500000 a h1 h2

theorem two_nqr_1000003 : ¬ ∃ b, (znR (k 500000)).mul b b = mk (k 500000) 2 :=
  nqr_of_pm 500000 hp 2 (ne0 2 (by decide) (by decide)) (by decide)

theorem three_nqr_1000003 : ¬ ∃ b, (znR (k 500000)).mul b b = mk (k 500000) 3 :=
  nqr_of_pm 500000 hp 3 (ne0 3 (by decide) (by decide)) (by decide)

theorem six_qr_1000003 : ∃ b, (znR (k 500000)).mul b b = mk (k 500000) 6 :=
  qr_of_pm 500000 hp 6 (ne0 6 (by decide) (by decide)) (by decide)

end LibLegDemo

#print axioms LibLegDemo.two_nqr_1000003
#print axioms LibLegDemo.six_qr_1000003

#print axioms LibLegDemo.hp
#print axioms LibLegDemo.ne0
#print axioms LibLegDemo.three_nqr_1000003
