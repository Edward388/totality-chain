/-
  lib/acc/AccDep3Band.lean — T46 shared library, P vs NP cell 5' (round 1041, wall W60d3or: one degree band).
  AccDep3Scale with the scales fixed: K0 = 40 (|Big| + 2)((n-1)! + 1), so the fixed separating part costs at most
  n/2. A depth-3 MOD_6 circuit computing OR_n, n = m + 1, with degree thresholds Dlo, Dhi and any J with
  40 (|Big| + 2) 2^J <= n satisfies 2 n J <= 80 (W_b + Dlo W_m) + n + 2 E_band J (dep3_band); fin3 is the algebra.
    fin3, dep3_band
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep3Scale
namespace LibAccDep3Band
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT)
open LibAccHashSum (fact fact_pos)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns scale_ok)
open LibAccDep3Fail (dg Big Sm Band Ein Ng)

theorem fin3 (C m f W E J : Nat) (Cp : 0 < C)
    (main : (m + 1) * (8 * C * (f + 1)) * J ≤ 40 * (8 * C * (f + 1)) * W + 4 * C * (f * (m + 1) + 1) +
      E * (8 * C * (f + 1)) * J) :
    2 * (m + 1) * J ≤ 80 * W + (m + 1) + 2 * E * J := by
  have K0pos : 0 < 8 * C * (f + 1) := Nat.mul_pos (Nat.mul_pos (by decide) Cp) (Nat.succ_pos f)
  have big : 4 * C * (f * (m + 1) + 1) * 2 ≤ (m + 1) * (8 * C * (f + 1)) := by
    rw [show (m + 1) * (8 * C * (f + 1)) = 4 * C * (f * (m + 1) + 1) * 2 + 8 * C * m by lib_nat]
    exact Nat.le_add_right _ _
  have m2 := Nat.mul_le_mul_right 2 main
  have m3 : (2 * (m + 1) * J) * (8 * C * (f + 1)) ≤ (80 * W + (m + 1) + 2 * E * J) * (8 * C * (f + 1)) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans m2 ?_)
    · lib_nat
    · rw [show (40 * (8 * C * (f + 1)) * W + 4 * C * (f * (m + 1) + 1) + E * (8 * C * (f + 1)) * J) * 2
          = 4 * C * (f * (m + 1) + 1) * 2 + (40 * (8 * C * (f + 1)) * W * 2 + E * (8 * C * (f + 1)) * J * 2) by lib_nat]
      refine Nat.le_trans (Nat.add_le_add_right big _) (Nat.le_of_eq ?_)
      lib_nat
  exact Nat.le_of_mul_le_mul_right m3 K0pos

/-- **One band.** A depth-3 MOD_6 circuit computing OR_n on n = m + 1 inputs, for degree thresholds Dlo <= Dhi and
    any J with 40 (|Big| + 2) 2^J <= n: 2 n J <= 80 (W_b + Dlo W_m) + n + 2 E_band J, where W_b is the number of bottom
    wires, W_m of middle wires, E_band the wires of bottom gates of degree in (Dlo, Dhi]. -/
theorem dep3_band (m R r Dlo Dhi J : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool)
    (hJ : 8 * (5 * (cntS (Big (m + 1) Dhi ab) R + 2)) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv (m + 1) ab hb t x) = LibAccDavCover.anyT x (m + 1)) :
    2 * (m + 1) * J ≤ 80 * (gsum (fun t => dg (m + 1) ab t) R + Dlo * gsum (fun i => cX (Ns w i) R) r) + (m + 1) +
      2 * gsum (fun t => cond (Band (m + 1) Dlo Dhi ab t) (dg (m + 1) ab t) 0) R * J := by
  let C := 5 * (cntS (Big (m + 1) Dhi ab) R + 2)
  have main := LibAccDep3Scale.dep3_scale (m + 1) R r Dlo Dhi (8 * C * (fact m + 1)) J ab hb w h T
    (scale_ok C m (fact m) J (fact_pos m) hJ) hc
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  have w1 := LibAccDep3Scale.ng_wires (m + 1) R r Dlo ab w
  have w2 := LibAccDep3Scale.ein_cnt (m + 1) R Dlo Dhi ab
  have main2 : (m + 1) * (8 * C * (fact m + 1)) * J ≤
      40 * (8 * C * (fact m + 1)) * (gsum (fun t => dg (m + 1) ab t) R + Dlo * gsum (fun i => cX (Ns w i) R) r) +
      4 * C * (fact m * (m + 1) + 1) +
      gsum (fun t => cond (Band (m + 1) Dlo Dhi ab t) (dg (m + 1) ab t) 0) R * (8 * C * (fact m + 1)) * J := by
    refine Nat.le_trans main ?_
    refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_of_eq ?_)) ?_
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (40 * (8 * C * (fact m + 1))) w1)
      lib_nat
    · show 2 * (cntS (Big (m + 1) Dhi ab) R + 2) * 10 * (fact m * (m + 1) + 1) =
        4 * (5 * (cntS (Big (m + 1) Dhi ab) R + 2)) * (fact m * (m + 1) + 1)
      lib_nat
    · exact Nat.mul_le_mul_right J (Nat.mul_le_mul_right _ w2)
  exact fin3 C m (fact m) _ _ J (Nat.mul_pos (by decide) (Nat.succ_pos _)) main2

end LibAccDep3Band

#print axioms LibAccDep3Band.fin3
#print axioms LibAccDep3Band.dep3_band
