/-
  ym/STouchS — T45C-g5 step g5-8 (clustering of families): the exponent s of the clustering constant of
  ym/GapWilsonLimG for two observables supported on the union masks of plaquette sets S, S′ (ym/TorusSlab.maskOf) is
  at most 24 · 4 · (|S| + |S′|), for every box.  So for local observables (sets of a size independent of the box) the
  factor (κ²)^s (1 + y)^s of the clustering constant is bounded uniformly, as for single plaquettes (ym/STouch).
    supp_mask    the union mask of S has at most 4 |S| nonzero entries
    s_boundS     cnt (PV.map (touch · (mask S + mask S′))) ≤ (4 |S| + 4 |S′|) · 24
  Lean 4 core only, no axioms.
-/
import ym.STouch
import ym.TorusSlab

namespace STouchS

open YMChain hiding Site sites up planes tsh
open Closure Factor Degree TorusDeg GapWilson Open.YangMills Open.YangMillsC TorusSlab STouch

/-- the union mask of S has at most 4 |S| nonzero entries -/
theorem supp_mask (H L : Nat) : ∀ S : List (Site × (Dir × Dir)), cnt ((maskOf H L S).map nzb) ≤ 4 * S.length
  | [] => Nat.zero_le _
  | b :: S => by
    have k := Nat.le_trans (supp_zadd (vecT L (quadOf H b)) (maskOf H L S))
      (Nat.add_le_add (supp_le4 L (quadOf H b)) (supp_mask H L S))
    have e : 4 + 4 * S.length = 4 * (b :: S).length := by
      show 4 + 4 * S.length = 4 * S.length + 4
      exact Nat.add_comm 4 (4 * S.length)
    exact Nat.le_trans k (Nat.le_of_eq e)

/-- **the exponent of the clustering constant for two plaquette sets** -/
theorem s_boundS (H0 : Nat) (S S' : List (Site × (Dir × Dir))) :
    cnt ((PV H0).map (fun r => touch r (GKS.zadd (maskOf H0 (nLinks H0) S) (maskOf H0 (nLinks H0) S'))))
      ≤ (4 * S.length + 4 * S'.length) * 24 := by
  rw [PV_eq]
  refine Nat.le_trans (deg_bound _ _) (Nat.le_trans (deg_uniform _ 24 (linkdeg_le24 H0 (nLinks H0)) 0 _) ?_)
  exact Nat.mul_le_mul_right 24 (Nat.le_trans (supp_zadd _ _) (Nat.add_le_add (supp_mask _ _ S) (supp_mask _ _ S')))

end STouchS

#print axioms STouchS.supp_mask
#print axioms STouchS.s_boundS
