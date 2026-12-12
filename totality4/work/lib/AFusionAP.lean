/-
  lib/AFusionAP.lean — T46 shared library (for agent3 (SU(2) fused sums as arithmetic-progression sums)):
    fusion_ap    Σ_c N_{a,a+r}^c g(c) = Σ_{l ≤ a} g(r + 2l)          (any weight g)
    fusion_dim2  Σ_c N_{a,a+r}^c (c+1) = Σ_{l ≤ a} (r + 2l + 1)       (consistency with the dimension count)
  So every weighted SU(2) fusion sum (dimension, Casimir c(c+2), heat weights (c+1)q^{c(c+2)}) is a sum over the
  progression r, r+2, …, r+2a.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AFusionSq

namespace LibAFusionAP
open LibInt LibASU2Exp LibAFusion LibAFusionCount

/-- **Weighted SU(2) fusion sums are progression sums.** -/
theorem fusion_ap (g : Nat → Int) (r : Nat) : ∀ a, LibAFusionCount.S 1 g a r = sr (fun l => g (r + 2 * l)) (a + 1)
  | 0 => by
    unfold LibAFusionCount.S
    show sr (fun c => ind c r * g c) (r + 1) = 0 + g (r + 2 * 0)
    rw [sr_ind]; generalize g r = G; show G = 0 + G; lib_int
  | a + 1 => by
    rw [wt_sum_succ, fusion_ap g r a]
    show g (r + 2 * (a + 1)) + 1 * sr (fun l => g (r + 2 * l)) (a + 1) =
      sr (fun l => g (r + 2 * l)) (a + 1) + g (r + 2 * (a + 1))
    generalize g (r + 2 * (a + 1)) = X; generalize sr (fun l => g (r + 2 * l)) (a + 1) = Y; lib_int

theorem fusion_dim2 (a r : Nat) :
    LibAFusionCount.S 1 (fun c => ((c + 1 : Nat) : Int)) a r = sr (fun l => ((r + 2 * l + 1 : Nat) : Int)) (a + 1) :=
  fusion_ap _ r a

end LibAFusionAP

#print axioms LibAFusionAP.fusion_ap
#print axioms LibAFusionAP.fusion_dim2
