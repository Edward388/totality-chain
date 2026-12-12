/-
  lib/FermatTest.lean — T46 shared library, cycle 137: proving compositeness by the Fermat test.

    not_prime_of_pm     md (k+1) a ≠ 0, pm a k (k+1) ≠ 1 ⇒ ¬ Prime1 k   (k + 1 is not prime)
    test: 1000001 (= 101 · 9901) with a single computation at a = 2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Pratt
import lib.Fermat

namespace LibFermatTest
open LibMod LibFPM LibPrattC

theorem not_prime_of_pm {k a : Nat} (hk : 1 ≤ k) (ha : md (k + 1) a ≠ 0) (h : pm a k (k + 1) ≠ 1) :
    ¬ LibZp.Prime1 k := by
  intro hp
  have hx : mk k a ≠ (znR k).zero := fun e => ha (congrArg Subtype.val e)
  exact h (of_pw hk (LibFermat.fermat_unit k hp (mk k a) hx))

example : ¬ LibZp.Prime1 1000000 := not_prime_of_pm (a := 2) (by decide) (by decide) (by decide)

end LibFermatTest

#print axioms LibFermatTest.not_prime_of_pm
