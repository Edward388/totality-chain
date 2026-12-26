/-
  lib/acc/AccReachDNlogn.lean — T46 shared library, P vs NP cell 5' (round 1053, n log n total reach at any depth).
  AccScaleD.scaleD with K0 = 80 ((n-1)! + 1) (AccDep2Wire.scale_ok, fin_alg with C = 10): a MOD_6 circuit of any
  depth computing OR_n on n inputs has total reach size W >= n (2 J - 1) / 80 whenever 80 2^J <= n (reachD_nlogn),
  where total reach size is the sum over all gates of the number of inputs each gate reaches.
    reachD_nlogn
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccScaleD
namespace LibAccReachDNlogn
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashSum (fact fact_pos)
open LibAccHashAvg (cX)
open LibAccDep2Wire (scale_ok fin_alg)
open LibAccScaleD (Gall cntL GN scaleD)

/-- **n log n reach at any depth (OR).** A MOD_6 circuit of any depth computing OR_n on n = m + 1 inputs: the total
    reach size W (sum over all gates of the number of inputs each reaches) satisfies 2 n J <= 80 W + n whenever
    80 2^J <= n. -/
theorem reachD_nlogn (m r J : Nat) (ab hb : Nat → Nat → Nat) (L : List Lay) (T : Nat → Bool)
    (hJ : 8 * 10 * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (up L (fun t => bv (m + 1) ab hb t x)) r)) = LibAccDavCover.anyT x (m + 1)) :
    2 * (m + 1) * J ≤ 8 * 10 * gsum (fun k => cX (Gall r ab L k) (m + 1)) (cntL r L + GN r L) + (m + 1) := by
  have main := scaleD (m + 1) r (8 * 10 * (fact m + 1)) J ab hb L T (scale_ok 10 m (fact m) J (fact_pos m) hJ) hc
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  have z : cX (fun _ => false) (m + 1) = 0 := LibAccHashAvg.gsum_zero (m + 1)
  rw [e, z, Nat.zero_mul, Nat.zero_mul, Nat.add_zero] at main
  refine fin_alg 10 m (fact m) _ J (by decide) (Nat.le_trans main (Nat.le_of_eq ?_))
  show 4 * 10 * (8 * 10 * (fact m + 1)) * _ + 2 * (0 + 2) * 10 * (fact m * (m + 1) + 1) = _
  lib_nat

end LibAccReachDNlogn

#print axioms LibAccReachDNlogn.reachD_nlogn
