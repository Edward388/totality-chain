/-
  ym/VPairSum — T45, G56e-4b5f (a): summing the antidiagonal decreases in pairs (2t, 2t+1):
      (∀ t < n, 0 ≤ D(2t) + D(2t+1))  ⇒  0 ≤ Σ_{T < 2n} D(T)                       (pair_nn)
  Lean 4 core only, no axioms.
-/
import ym.ThetaDup2
import ym.HeatLow

namespace VPairSum

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem pair_nn (D : Nat → R) (n : Nat) (h : ∀ t, t < n → O.le K.zero (K.add (D (2 * t)) (D (2 * t + 1)))) :
    O.le K.zero (QBinom.sumN K D (2 * n)) := by
  rw [ThetaDup2.sumN_eo K D n, ← QBinom.sumN_add K (fun p => D (2 * p)) (fun p => D (2 * p + 1)) n]
  exact HeatLow.sum_nn K O _ n h

end VPairSum

#print axioms VPairSum.pair_nn
