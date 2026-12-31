/-
  ns/StateRestart.lean — T37 goal G795cnR3-L-6 (restarting the small-data chain from a later state): the four sizes of
  ns/Z0Bound for the list datum stList R s of a good state are its box sizes (X0 = wX, D0 = wD by ns/StateSize; here
  Y0 = sum of s-weight |s_p| (y0_st) and T0 = wT (t0_st)), and the datum is real and divergence free
  (ns/StateList.real_st, div_st). So the uniform small-data theorem ns/MidRunUnifY.small_r3U restarts from any good
  state whose box sizes are below the bounds: one B and one N0 serve every such state and every box size R (restart).
    y0_st, t0_st, restart
  Lean 4 core plus ns/StateSize, ns/MidRunUnifY, ns/MidKeepY. Proofs by hand.
-/
import ns.StateSize
import ns.MidRunUnifY
import ns.MidKeepY

namespace StateRestart
open Open.RQ LibRat LibRing GalerkinQ FlatV VAbs PicardBall StateList StateSize Open.NS BoxDelta

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The s-weighted size of the listed state.** -/
theorem y0_st (R : Nat) (s : K3 → V) :
    Y0Bound.Y0 (stList R s) = lsumK (fun q => M (SW1.sw q) (vabs (s q))) (box R) := by
  show lsumG (fun e => M (SW1.sw e.1) (vabs e.2)) ((box R).map (fun p => (p, s p))) = _
  rw [sum_map]

/-- **The weighted dissipation size of the listed state.** -/
theorem t0_st (R : Nat) (s : K3 → V) : Z0Bound.T0 (stList R s) = MidKeepY.wT R s := by
  show lsumG (fun e => M (M (SW1.sw e.1) (k2 e.1)) (vabs e.2)) ((box R).map (fun p => (p, s p))) =
    lsumK (fun q => M (SW1.sw q) (M (k2 q) (vabs (s q)))) (box R)
  rw [sum_map]
  exact sum_congr _ _ (fun p => by
    show M (M (SW1.sw p) (k2 p)) (vabs (s p)) = M (SW1.sw p) (M (k2 p) (vabs (s p)))
    generalize SW1.sw p = a
    generalize k2 p = b
    generalize vabs (s p) = c
    lib_ring) (box R)

/-- **The small-data chain restarts from every good state below the size bounds, uniformly.** -/
theorem restart (ν : Q) (T : Nat) (Xb Db Yb Tb : Q) (hν : 0 < ν.num) (hs : MidRunUnifY.SmallB Xb ν) :
    ∃ B : Q, ∃ N0 : Nat, ∀ (R : Nat) (s : K3 → V), GoodState R s →
      ratPos.nn (A Xb (N (wX R s))) → ratPos.nn (A Db (N (wD R s))) →
      ratPos.nn (A Yb (N (lsumK (fun q => M (SW1.sw q) (vabs (s q))) (box R)))) →
      ratPos.nn (A Tb (N (MidKeepY.wT R s))) →
      ∀ Nn : Nat, N0 ≤ Nn → 0 < Nn →
        ∃ a : Nat → K3 → V, CNRunG R Nn ν (stList R s) a ∧ ∀ t, t ≤ T * Nn → GalerkinQ.leQ (enstrophy R (a t)) B := by
  obtain ⟨B, N0, H⟩ := MidRunUnifY.small_r3U ν T Xb Db Yb Tb hν hs
  refine ⟨B, N0, fun R s hg h1 h2 h3 h4 Nn hN hp => ?_⟩
  have e1 : ratPos.nn (A Xb (N (Z0Bound.X0 (stList R s)))) := by rw [x0_st]; exact h1
  have e2 : ratPos.nn (A Db (N (Z0Bound.D0 (stList R s)))) := by rw [d0_st]; exact h2
  have e3 : ratPos.nn (A Yb (N (Y0Bound.Y0 (stList R s)))) := by rw [y0_st]; exact h3
  have e4 : ratPos.nn (A Tb (N (Z0Bound.T0 (stList R s)))) := by rw [t0_st]; exact h4
  exact H (stList R s) (real_st R s hg) (div_st R s hg) e1 e2 e3 e4 Nn R hN hp

end StateRestart

#print axioms StateRestart.y0_st
#print axioms StateRestart.t0_st
#print axioms StateRestart.restart
