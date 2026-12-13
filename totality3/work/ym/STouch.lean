/-
  ym/STouch — T45C-g5 step 6d(ii): a uniform bound on the exponent s of the clustering constant of
  GapWilsonLim.gap_wilson_lim.  There s counts the plaquettes of the periodic box touching the joint support of the
  two observed plaquettes p0, q0; it is at most 8 · 24 for every box and every pair, so the factor
  (κ²)^s (1 + y)^s of the clustering constant is bounded independently of the distance.
    supp_zadd   the support of a sum of masks is at most the sum of the supports
    s_bound     cnt (PV.map (touch · (v_{p0} + v_{q0}))) ≤ 8 · 24
  Lean 4 core only, no axioms.
-/
import ym.GapWilson

namespace STouch

open Closure Factor Degree TorusDeg GapWilson Open.YangMillsC

/-- the support of a sum of masks -/
theorem supp_zadd : ∀ v w : List Nat, cnt ((GKS.zadd v w).map nzb) ≤ cnt (v.map nzb) + cnt (w.map nzb)
  | [], w => Nat.le_of_eq (Nat.zero_add _).symm
  | _ :: _, [] => Nat.le_refl _
  | a :: v, b :: w => by
    have ih := supp_zadd v w
    show cnt (nzb (a + b) :: (GKS.zadd v w).map nzb) ≤ cnt (nzb a :: v.map nzb) + cnt (nzb b :: w.map nzb)
    cases a with
    | zero =>
      cases b with
      | zero => exact ih
      | succ b => exact Nat.succ_le_succ ih
    | succ a =>
      cases b with
      | zero =>
        show cnt ((GKS.zadd v w).map nzb) + 1 ≤ (cnt (v.map nzb) + 1) + cnt (w.map nzb)
        have e : cnt (v.map nzb) + cnt (w.map nzb) + 1 = (cnt (v.map nzb) + 1) + cnt (w.map nzb) := by
          generalize cnt (v.map nzb) = x; generalize cnt (w.map nzb) = y; lib_nat
        exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_of_eq e)
      | succ b =>
        show cnt ((GKS.zadd v w).map nzb) + 1 ≤ (cnt (v.map nzb) + 1) + (cnt (w.map nzb) + 1)
        have e : cnt (v.map nzb) + cnt (w.map nzb) + 1 + 1 = (cnt (v.map nzb) + 1) + (cnt (w.map nzb) + 1) := by
          generalize cnt (v.map nzb) = x; generalize cnt (w.map nzb) = y; lib_nat
        exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_trans (Nat.le_succ _) (Nat.le_of_eq e))

/-- **the exponent of the clustering constant is uniformly bounded** -/
theorem s_bound (H0 : Nat) (p0 q0 : Open.YangMills.Site × (Open.YangMills.Dir × Open.YangMills.Dir)) :
    cnt ((PV H0).map (fun r => touch r (GKS.zadd (vecT (nLinks H0) (quadOf H0 p0)) (vecT (nLinks H0) (quadOf H0 q0)))))
      ≤ 8 * 24 := by
  rw [PV_eq]
  refine Nat.le_trans (deg_bound _ _) (Nat.le_trans (deg_uniform _ 24 (linkdeg_le24 H0 (nLinks H0)) 0 _) ?_)
  exact Nat.mul_le_mul_right 24 (Nat.le_trans (supp_zadd _ _) (Nat.add_le_add (supp_le4 _ _) (supp_le4 _ _)))

end STouch

#print axioms STouch.supp_zadd
#print axioms STouch.s_bound
