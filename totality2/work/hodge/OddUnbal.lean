/-
  hodge/OddUnbal.lean — T41 cycle 1371 (goal G809 — done): no balanced character of odd length in odd degree.
  For odd m ≥ 3 and any list c of odd length,
    odd_unbal   bal m c = false,
  since at the unit t = 1 the balance equation 2·tsum = |c|·m equates an even and an odd number. Geometrically: the
  odd-dimensional Fermat varieties of odd degree carry no Hodge classes in the middle (odd) degree from these
  characters; together with Len2Pair, PairPeel and the Pairs certificates this leaves only even lengths.

  Lean 4 core plus hodge/FamIndec3 (bal_unit), hodge/APPairIrrGen (gcd_one), bsd/TorsionImage (odd_ne_even).
-/
import hodge.FamIndec3
import hodge.APPairIrrGen
import bsd.TorsionImage

namespace OddUnbal
open Indecomp

theorem odd_unbal (k j : Nat) (c : List Nat) (hc : c.length = 2 * k + 1) : bal (2 * j + 3) c = false := by
  cases e : bal (2 * j + 3) c with
  | false => rfl
  | true =>
    have hu := FamIndec3.bal_unit (2 * j + 3) 1 c e (by show 2 ≤ 2 * j + 3; exact Nat.le_add_left 2 (2 * j + 1)) (APPairIrrGen.gcd_one _)
    rw [hc] at hu
    have h1 : (2 * k + 1) * (2 * j + 3) = 2 * (k * (2 * j + 3) + j + 1) + 1 := by lib_nat
    have h2 : tsum (2 * j + 3) 1 c + tsum (2 * j + 3) 1 c = 2 * tsum (2 * j + 3) 1 c := by lib_nat
    rw [h1, h2] at hu
    exact absurd hu.symm (TorsionImage.odd_ne_even _ _)

end OddUnbal

#print axioms OddUnbal.odd_unbal
