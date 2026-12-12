/-
  lib/AOddLower6.lean — T46 shared library (an odd perfect number exceeds 3.8 · 10⁹):
    odd_perfect_ge   odd perfect (increasing odd primes, exponents ≥ 1)  ⇒  15015² · 17 ≤ n
                     (Gradstein ω ≥ 6 from AOmega5 + Euler's form + AOddLower.six_lb)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega5
import lib.AOddLower

namespace LibAOddLower6
open LibAOddPerfectList LibAOddEuler LibANoSets LibAOddPerfectNo3 LibABoxCheck

/-- **An odd perfect number is at least 15015² · 17 = 3832653825.** -/
theorem odd_perfect_ge (L : List (Nat × Nat)) (hp : primesP L) (hc : chainP L) (ho : oddsP L) (hpos : posE L)
    (h : Perf L) : 15015 * 15015 * 17 ≤ nval L := by
  have h6 := LibAOmega5.omega_ge6 L hp hc ho hpos h
  have he := euler_form L hp (chain_distinct L hc) ho h
  cases L with
  | nil => exact absurd (show 6 ≤ 0 from h6) (by decide)
  | cons x1 L =>
  cases L with
  | nil => exact absurd (show 6 ≤ 1 from h6) (by decide)
  | cons x2 L =>
  cases L with
  | nil => exact absurd (show 6 ≤ 2 from h6) (by decide)
  | cons x3 L =>
  cases L with
  | nil => exact absurd (show 6 ≤ 3 from h6) (by decide)
  | cons x4 L =>
  cases L with
  | nil => exact absurd (show 6 ≤ 4 from h6) (by decide)
  | cons x5 L =>
  cases L with
  | nil => exact absurd (show 6 ≤ 5 from h6) (by decide)
  | cons x6 L => exact LibAOddLower.six_lb x1 x2 x3 x4 x5 x6 L hp hc ho hpos he

end LibAOddLower6

#print axioms LibAOddLower6.odd_perfect_ge
