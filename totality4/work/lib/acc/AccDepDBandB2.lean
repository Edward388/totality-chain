/-
  lib/acc/AccDepDBandB2.lean — T46 shared library, P vs NP cell 5' (round 1394, one band per layer at any depth, b2).
  AccDepDBand.depd_band for the second count bit: AccScaleDTB2.scaleDT_b2 with K0 = 8 C ((n-1)! + 1),
  C = 250 (NBig + 2), and AccDep3Band.fin3 with the reach term scaled by 50: a MOD_6 circuit of any depth computing b2
  on n inputs with thresholds per layer satisfies 2 n J <= 4000 (W_0 + WS) + n + 2 (E_0 + ES) J whenever
  2000 (NBig + 2) 2^J <= n (depd_band_b2). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDepDBand
import lib.acc.AccScaleDTB2
namespace LibAccDepDBandB2
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum)
open LibAccDep3Red (bv)
open LibAccDepGen (up)
open LibAccHashSum (fact fact_pos)
open LibAccHashAvg (cX)
open LibAccDep2Wire (Ns scale_ok)
open LibAccFailDT (TLay tl tc Z0 Q1)
open LibAccScaleDT (NBig)
open LibAccLayerSums (WS ES)
open LibAccDepDBand (gall_sum et_sum)
open LibAccSepLB2 (b2v)

theorem id1 (K W : Nat) : 4 * 500 * K * W = 40 * K * (50 * W) := by lib_nat

theorem id2 (B F : Nat) : 2 * (B + 2) * 500 * F = 4 * (250 * (B + 2)) * F := by
  rw [show (500 : Nat) = 2 * 250 from rfl]
  generalize (250 : Nat) = c
  lib_nat

/-- **One band per layer, any depth, second count bit.** -/
theorem depd_band_b2 (m r lo0 hi0 J : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay) (T : Nat → Bool)
    (hJ : 8 * (250 * (NBig (m + 1) r lo0 hi0 ab L + 2)) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (up (tl L) (fun t => bv (m + 1) ab hb t x)) r)) = b2v x (m + 1)) :
    2 * (m + 1) * J ≤ 80 * (50 * (gsum (fun t => cX (Ns ab t) (m + 1)) (tc r L) + WS r lo0 L)) + (m + 1) +
      2 * (gsum (fun t => cond (Z0 (m + 1) (tc r L) lo0 hi0 ab t) (cX (Ns ab t) (m + 1)) 0) (tc r L) +
        ES (m + 1) r L (Q1 (m + 1) (tc r L) lo0 hi0 ab)) * J := by
  let C := 250 * (NBig (m + 1) r lo0 hi0 ab L + 2)
  have main := LibAccScaleDTB2.scaleDT_b2 (m + 1) r lo0 hi0 (8 * C * (fact m + 1)) J ab hb L T
    (scale_ok C m (fact m) J (fact_pos m) hJ) hc
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  have w1 := gall_sum (m + 1) r lo0 hi0 ab L
  have w2 := et_sum (m + 1) r lo0 hi0 ab L
  have main2 : (m + 1) * (8 * C * (fact m + 1)) * J ≤
      40 * (8 * C * (fact m + 1)) * (50 * (gsum (fun t => cX (Ns ab t) (m + 1)) (tc r L) + WS r lo0 L)) +
      4 * C * (fact m * (m + 1) + 1) +
      (gsum (fun t => cond (Z0 (m + 1) (tc r L) lo0 hi0 ab t) (cX (Ns ab t) (m + 1)) 0) (tc r L) +
        ES (m + 1) r L (Q1 (m + 1) (tc r L) lo0 hi0 ab)) * (8 * C * (fact m + 1)) * J := by
    refine Nat.le_trans main ?_
    refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_of_eq ?_)) ?_
    · exact Nat.le_trans (Nat.le_of_eq (id1 _ _)) (Nat.mul_le_mul_left (40 * (8 * C * (fact m + 1))) (Nat.mul_le_mul_left 50 w1))
    · exact id2 _ _
    · exact Nat.mul_le_mul_right J (Nat.mul_le_mul_right _ w2)
  exact LibAccDep3Band.fin3 C m (fact m) _ _ J (Nat.mul_pos (by decide) (Nat.succ_pos _)) main2

end LibAccDepDBandB2

#print axioms LibAccDepDBandB2.depd_band_b2
#print axioms LibAccDepDBandB2.id1
#print axioms LibAccDepDBandB2.id2
