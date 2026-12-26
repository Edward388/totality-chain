/-
  lib/acc/AccDep3Scale.lean — T46 shared library, P vs NP cell 5' (round 1040, wall W60d3or).
  AccDep3Fail.dep3_fail at every hash member and every scale, through AccScaleSumRm.all_failR: a depth-3 MOD_6
  circuit computing OR_n satisfies n K0 J <= 40 K0 W'' + 20 (|Big| + 2) M + |Ein| K0 J (dep3_scale), with
  W'' <= W_b + Dlo W_m (ng_wires; W_b bottom wires, W_m middle wires), |Big| (Dhi + 1) <= W_b (big_cnt) and
  |Ein| <= wires of band gates (ein_cnt).
    dep3_scale, ind_or, cX_le, cX_orR, cX_cond, ng_wires, big_cnt, ein_cnt
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep3Fail
namespace LibAccDep3Scale
set_option autoImplicit false
open LibMod
open LibAccDep2Sep (gsum gsum_congr cntS)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT)
open LibAccHashSum (fact gsum_add)
open LibAccHashCnt (ind)
open LibAccHashAvg (cX inX gsum_le gsum_mul)
open LibAccScaleSum (bad Sc)
open LibAccDep2Wire (Ns cntS_eq)
open LibAccDep3Fail (orR dg Big Sm Band Ein Ng gsum_split)

/-- **All scales for depth 3 and OR_n.** -/
theorem dep3_scale (n R r Dlo Dhi K0 J : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool)
    (hK : ∀ j, j < J → K0 * 2 ^ j ≤ fact n + 1)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = LibAccDavCover.anyT x n) :
    n * K0 * J ≤ 4 * 10 * K0 * gsum (fun k => cX (Ng n R Dlo ab w k) n) (R + r) +
      2 * (cntS (Big n Dhi ab) R + 2) * 10 * (fact n + 1) + cX (Ein n R Dlo Dhi ab) n * K0 * J :=
  LibAccScaleSumRm.all_failR (Ng n R Dlo ab w) (Ein n R Dlo Dhi ab) (R + r) n K0 J 10 (cntS (Big n Dhi ab) R) hK
    (fun j _ a b _ _ => LibAccDep3Fail.dep3_fail n R r Dlo Dhi ab hb w h T (inX (fact n) (K0 * 2 ^ j) a b) hc)

theorem ind_or (a b : Bool) : ind (a || b) ≤ ind a + ind b := by cases a <;> cases b <;> decide

theorem cX_le (Q Q' : Nat → Bool) (n : Nat) (h : ∀ j, j < n → Q j = true → Q' j = true) : cX Q n ≤ cX Q' n :=
  gsum_le _ _ n (fun j hj => by
    cases e : Q j with
    | false => exact Nat.zero_le _
    | true => show 1 ≤ ind (Q' j); rw [h j hj e]; exact Nat.le_refl 1)

/-- union bound for orR. -/
theorem cX_orR (g : Nat → Nat → Bool) (n : Nat) : ∀ R, cX (fun j => orR (fun t => g t j) R) n ≤ gsum (fun t => cX (g t) n) R
  | 0 => by
    show gsum (fun j => ind false) n ≤ 0
    exact Nat.le_of_eq (LibAccHashAvg.gsum_zero n)
  | R + 1 => by
    have ih := cX_orR g n R
    refine Nat.le_trans (gsum_le _ (fun j => ind (orR (fun t => g t j) R) + ind (g R j)) n
      (fun j _ => ind_or _ _)) ?_
    rw [gsum_add]
    exact Nat.add_le_add_right ih _

theorem cX_cond (b : Bool) (Q : Nat → Bool) (n : Nat) : cX (fun j => b && Q j) n = cond b (cX Q n) 0 := by
  cases b
  · show gsum (fun j => ind false) n = 0
    exact LibAccHashAvg.gsum_zero n
  · rfl

/-- **Merged wires:** W'' <= W_b + Dlo W_m. -/
theorem ng_wires (n R r Dlo : Nat) (ab w : Nat → Nat → Nat) :
    gsum (fun k => cX (Ng n R Dlo ab w k) n) (R + r) ≤
      gsum (fun t => dg n ab t) R + Dlo * gsum (fun i => cX (Ns w i) R) r := by
  rw [gsum_split]
  refine Nat.add_le_add ?_ ?_
  · refine gsum_le _ _ R (fun t ht => cX_le _ _ n (fun j _ q => ?_))
    have q' : cond (Nat.blt t R) (Sm n Dlo ab t && Ns ab t j) _ = true := q
    rw [LibAccSignQ.blt_lt ht] at q'
    cases e : Sm n Dlo ab t <;> rw [e] at q'
    · exact absurd q' (fun z => Bool.noConfusion z)
    · exact q'
  · rw [← gsum_mul]
    refine gsum_le _ _ r (fun i _ => ?_)
    have e1 : cX (Ng n R Dlo ab w (R + i)) n =
        cX (fun j => orR (fun t => (Sm n Dlo ab t && Ns w i t) && Ns ab t j) R) n := by
      apply gsum_congr
      intro j _
      show ind (cond (Nat.blt (R + i) R) _ (orR (fun t => Sm n Dlo ab t && Ns w (R + i - R) t && Ns ab t j) R)) = _
      rw [LibAccSignQ.blt_ge R i, LibAccSep3.add_sub_l]; rfl
    rw [e1]
    refine Nat.le_trans (cX_orR (fun t j => (Sm n Dlo ab t && Ns w i t) && Ns ab t j) n R) ?_
    show gsum (fun t => cX (fun j => (Sm n Dlo ab t && Ns w i t) && Ns ab t j) n) R ≤ Dlo * gsum (fun t => ind (Ns w i t)) R
    rw [← gsum_mul]
    refine gsum_le _ _ R (fun t _ => ?_)
    rw [cX_cond]
    cases es : Sm n Dlo ab t <;> cases ew : Ns w i t
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · show dg n ab t ≤ Dlo * 1
      rw [Nat.mul_one]
      exact Nat.le_of_ble_eq_true es

/-- **Big gates:** |Big| (Dhi + 1) <= W_b. -/
theorem big_cnt (n R Dhi : Nat) (ab : Nat → Nat → Nat) :
    cntS (Big n Dhi ab) R * (Dhi + 1) ≤ gsum (fun t => dg n ab t) R := by
  rw [cntS_eq, Nat.mul_comm, ← gsum_mul]
  refine gsum_le _ _ R (fun t _ => ?_)
  cases e : Big n Dhi ab t
  · exact Nat.zero_le _
  · show (Dhi + 1) * 1 ≤ dg n ab t
    rw [Nat.mul_one]
    exact Nat.le_of_ble_eq_true e

/-- **Band inputs:** |Ein| <= wires of band gates. -/
theorem ein_cnt (n R Dlo Dhi : Nat) (ab : Nat → Nat → Nat) :
    cX (Ein n R Dlo Dhi ab) n ≤ gsum (fun t => cond (Band n Dlo Dhi ab t) (dg n ab t) 0) R := by
  refine Nat.le_trans (cX_orR (fun t j => Band n Dlo Dhi ab t && Ns ab t j) n R) ?_
  refine gsum_le _ _ R (fun t _ => Nat.le_of_eq ?_)
  exact cX_cond _ _ n

end LibAccDep3Scale

#print axioms LibAccDep3Scale.dep3_scale
#print axioms LibAccDep3Scale.ind_or
#print axioms LibAccDep3Scale.cX_le
#print axioms LibAccDep3Scale.cX_orR
#print axioms LibAccDep3Scale.cX_cond
#print axioms LibAccDep3Scale.ng_wires
#print axioms LibAccDep3Scale.big_cnt
#print axioms LibAccDep3Scale.ein_cnt
