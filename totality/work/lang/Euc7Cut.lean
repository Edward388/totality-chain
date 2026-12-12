/-
  lang/Euc7Cut — T49 (ℓ = 7, Euclid step 3): **cutting seven points at the largest gap** (certificate from
  data/t49/euc7_lp.py, exact simplex). Seven sorted points 0, d1, d1 + d2, …, with inner gaps d_k and outer gap g
  (d_k ≤ g): the sum of squared pairwise differences is a nonnegative combination short of 6·(Σd + g)².
    cut_ident   6(Σd + g)² − Σ_(i<j)(y_j − y_i)² = Σ c·(products of d_i, g, g − d_j), coefficients 2 … 12
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lib.IntRing

namespace Euc7Cut

theorem cut_ident (d1 d2 d3 d4 d5 d6 g : Int) :
    6 * ((d1 + d2 + d3 + d4 + d5 + d6 + g) * (d1 + d2 + d3 + d4 + d5 + d6 + g)) - (
      (d1 - 0) * (d1 - 0) +
      ((d1 + d2) - 0) * ((d1 + d2) - 0) +
      ((d1 + d2 + d3) - 0) * ((d1 + d2 + d3) - 0) +
      ((d1 + d2 + d3 + d4) - 0) * ((d1 + d2 + d3 + d4) - 0) +
      ((d1 + d2 + d3 + d4 + d5) - 0) * ((d1 + d2 + d3 + d4 + d5) - 0) +
      ((d1 + d2 + d3 + d4 + d5 + d6) - 0) * ((d1 + d2 + d3 + d4 + d5 + d6) - 0) +
      ((d1 + d2) - d1) * ((d1 + d2) - d1) +
      ((d1 + d2 + d3) - d1) * ((d1 + d2 + d3) - d1) +
      ((d1 + d2 + d3 + d4) - d1) * ((d1 + d2 + d3 + d4) - d1) +
      ((d1 + d2 + d3 + d4 + d5) - d1) * ((d1 + d2 + d3 + d4 + d5) - d1) +
      ((d1 + d2 + d3 + d4 + d5 + d6) - d1) * ((d1 + d2 + d3 + d4 + d5 + d6) - d1) +
      ((d1 + d2 + d3) - (d1 + d2)) * ((d1 + d2 + d3) - (d1 + d2)) +
      ((d1 + d2 + d3 + d4) - (d1 + d2)) * ((d1 + d2 + d3 + d4) - (d1 + d2)) +
      ((d1 + d2 + d3 + d4 + d5) - (d1 + d2)) * ((d1 + d2 + d3 + d4 + d5) - (d1 + d2)) +
      ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2)) * ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2)) +
      ((d1 + d2 + d3 + d4) - (d1 + d2 + d3)) * ((d1 + d2 + d3 + d4) - (d1 + d2 + d3)) +
      ((d1 + d2 + d3 + d4 + d5) - (d1 + d2 + d3)) * ((d1 + d2 + d3 + d4 + d5) - (d1 + d2 + d3)) +
      ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2 + d3)) * ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2 + d3)) +
      ((d1 + d2 + d3 + d4 + d5) - (d1 + d2 + d3 + d4)) * ((d1 + d2 + d3 + d4 + d5) - (d1 + d2 + d3 + d4)) +
      ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2 + d3 + d4)) * ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2 + d3 + d4)) +
      ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2 + d3 + d4 + d5)) * ((d1 + d2 + d3 + d4 + d5 + d6) - (d1 + d2 + d3 + d4 + d5)))
    = 2 * (d1 * d2) +
      4 * (d1 * d3) +
      6 * (d1 * d4) +
      8 * (d1 * d5) +
      10 * (d1 * d6) +
      12 * (d1 * g) +
      4 * (d2 * (g - d2)) +
      4 * (d2 * (g - d3)) +
      4 * (d2 * d5) +
      8 * (d2 * d6) +
      4 * (d2 * g) +
      6 * (d3 * (g - d3)) +
      6 * (d3 * (g - d4)) +
      6 * (d3 * d6) +
      6 * (d4 * (g - d4)) +
      4 * (d4 * (g - d5)) +
      4 * (d4 * d6) +
      2 * (d4 * g) +
      4 * (d5 * (g - d5)) +
      2 * (d5 * d6) +
      8 * (d5 * g) +
      12 * (d6 * g) +
      6 * (g * g) := by
  lib_int

end Euc7Cut

#print axioms Euc7Cut.cut_ident
