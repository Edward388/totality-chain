/-
  lib/acc/AccDepDBand.lean — T46 shared library, P vs NP cell 5' (round 1060, one band per layer at any depth).
  AccScaleDT.scaleDT with K0 = 40 (NBig + 2)((n-1)! + 1) and AccDep3Band.fin3, with the scale terms split by layer
  (AccLayerSums; gall_sum: total reach <= W_0 + WS, et_sum: band inputs <= E_0 + ES): a MOD_6 circuit of any depth
  computing OR_n with thresholds per layer satisfies 2 n J <= 80 (W_0 + WS) + n + 2 (E_0 + ES) J whenever
  40 (NBig + 2) 2^J <= n (depd_band). This is AccDep3Band.dep3_band at any depth.
    gall_sum, et_sum, depd_band
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayerSums
import lib.acc.AccDep3Band
namespace LibAccDepDBand
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up)
open LibAccHashSum (fact fact_pos)
open LibAccHashAvg (cX gsum_le)
open LibAccDep2Wire (Ns scale_ok)
open LibAccDep3Fail (orR gsum_split)
open LibAccFailDT (TLay tl tc bigT bandT EZ B0 Z0 Q1 Et)
open LibAccScaleDT (GNT GFT GallT NBig scaleDT)
open LibAccLayerSums (fR fR_le WS ES reach_sum e_sum cX_or band_reach)
open LibAccPreSize (prop_small)

theorem gall_sum (n r lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (L : List TLay) :
    gsum (fun k => cX (GallT n r lo0 hi0 ab L k) n) (tc r L + GNT r L) ≤
      gsum (fun t => cX (Ns ab t) n) (tc r L) + WS r lo0 L := by
  rw [gsum_split]
  refine Nat.add_le_add (Nat.le_of_eq (gsum_congr _ _ _ (fun k hk => by
    show cX (cond (Nat.blt k (tc r L)) _ _) n = _
    rw [LibAccSignQ.blt_lt hk]; rfl))) ?_
  refine Nat.le_trans (Nat.le_of_eq (gsum_congr _ (fun k => cX (GFT n r L (Q1 n (tc r L) lo0 hi0 ab) k) n) _
    (fun i _ => by
      show cX (cond (Nat.blt (tc r L + i) (tc r L)) _ (GFT n r L _ (tc r L + i - tc r L))) n = _
      rw [LibAccSignQ.blt_ge, LibAccSep3.add_sub_l]; rfl))) ?_
  exact reach_sum n r L _ lo0 (fun t ht => prop_small n (tc r L) lo0 hi0 (Ns ab) t (Nat.lt_of_lt_of_le ht (fR_le r L)))

theorem et_sum (n r lo0 hi0 : Nat) (ab : Nat → Nat → Nat) (L : List TLay) :
    cX (Et n r lo0 hi0 ab L) n ≤
      gsum (fun t => cond (Z0 n (tc r L) lo0 hi0 ab t) (cX (Ns ab t) n) 0) (tc r L) +
        ES n r L (Q1 n (tc r L) lo0 hi0 ab) :=
  Nat.le_trans (cX_or _ _ n) (Nat.add_le_add (band_reach n (tc r L) lo0 hi0 (Ns ab)) (e_sum n r L _))

/-- **One band per layer, any depth (OR).** A MOD_6 circuit (bottom (ab, hb), upper layers L with thresholds, top
    over r values) computing OR_n on n = m + 1 inputs: whenever 40 (NBig + 2) 2^J <= n,
    2 n J <= 80 (W_0 + WS) + n + 2 (E_0 + ES) J, where W_0 = bottom wires, WS = sum over layers of (lower small-reach
    bound) x (layer wires), E_0 + ES = band reach of all layers. -/
theorem depd_band (m r lo0 hi0 J : Nat) (ab hb : Nat → Nat → Nat) (L : List TLay) (T : Nat → Bool)
    (hJ : 8 * (5 * (NBig (m + 1) r lo0 hi0 ab L + 2)) * 2 ^ J ≤ m + 1)
    (hc : ∀ x, T (md 6 (gsum (up (tl L) (fun t => bv (m + 1) ab hb t x)) r)) = LibAccDavCover.anyT x (m + 1)) :
    2 * (m + 1) * J ≤ 80 * (gsum (fun t => cX (Ns ab t) (m + 1)) (tc r L) + WS r lo0 L) + (m + 1) +
      2 * (gsum (fun t => cond (Z0 (m + 1) (tc r L) lo0 hi0 ab t) (cX (Ns ab t) (m + 1)) 0) (tc r L) +
        ES (m + 1) r L (Q1 (m + 1) (tc r L) lo0 hi0 ab)) * J := by
  let C := 5 * (NBig (m + 1) r lo0 hi0 ab L + 2)
  have main := scaleDT (m + 1) r lo0 hi0 (8 * C * (fact m + 1)) J ab hb L T (scale_ok C m (fact m) J (fact_pos m) hJ) hc
  have e : fact (m + 1) = fact m * (m + 1) := rfl
  rw [e] at main
  have w1 := gall_sum (m + 1) r lo0 hi0 ab L
  have w2 := et_sum (m + 1) r lo0 hi0 ab L
  have main2 : (m + 1) * (8 * C * (fact m + 1)) * J ≤
      40 * (8 * C * (fact m + 1)) * (gsum (fun t => cX (Ns ab t) (m + 1)) (tc r L) + WS r lo0 L) +
      4 * C * (fact m * (m + 1) + 1) +
      (gsum (fun t => cond (Z0 (m + 1) (tc r L) lo0 hi0 ab t) (cX (Ns ab t) (m + 1)) 0) (tc r L) +
        ES (m + 1) r L (Q1 (m + 1) (tc r L) lo0 hi0 ab)) * (8 * C * (fact m + 1)) * J := by
    refine Nat.le_trans main ?_
    refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_of_eq ?_)) ?_
    · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_left (40 * (8 * C * (fact m + 1))) w1)
      lib_nat
    · show 2 * (NBig (m + 1) r lo0 hi0 ab L + 2) * 10 * (fact m * (m + 1) + 1) =
        4 * (5 * (NBig (m + 1) r lo0 hi0 ab L + 2)) * (fact m * (m + 1) + 1)
      lib_nat
    · exact Nat.mul_le_mul_right J (Nat.mul_le_mul_right _ w2)
  exact LibAccDep3Band.fin3 C m (fact m) _ _ J (Nat.mul_pos (by decide) (Nat.succ_pos _)) main2

end LibAccDepDBand

#print axioms LibAccDepDBand.gall_sum
#print axioms LibAccDepDBand.et_sum
#print axioms LibAccDepDBand.depd_band
