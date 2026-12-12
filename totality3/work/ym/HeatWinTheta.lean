/-
  ym/HeatWinTheta — T45, G78m route (f), part 6e(c): the parity windows of the heat-product formula are the half-lattice
  theta partial sums of ThetaHeat, and their difference is the alternating (ϑ₄) partial sum:
    W₀(p) = Q^0 + 2 Σ_{c=1}^{p} Q^{(2c)²} = evS,   V₀(p) = 2 Σ_{c=0}^{p} Q^{(2c+1)²} = odS,
    W₀(p) − V₀(p) = T_{2p+1}(d ↦ Q^{d²})   (AltDiff.tS).
  Lean 4 core only, no axioms.
-/
import ym.CgExact

namespace HeatWinTheta

open YMChain LinkIntegral SU2Char ThetaHeat HeatFac2 HeatOddB

variable {R : Type} (K : DetChain.CRing R)

def gq (Q : R) (d : Nat) : R := pwR K Q (d * d)

theorem W0_evS (Q : R) : ∀ p, W0 K Q p = evS K (gq K Q) p
  | 0 => by
    show K.add K.zero (K.mul K.one (pwR K Q (2 * 0 * (2 * 0)))) = pwR K Q (0 * 0)
    rw [show 2 * 0 * (2 * 0) = 0 * 0 by lib_nat]
    generalize pwR K Q (0 * 0) = x
    lib_ring
  | p + 1 => by
    show K.add (W0 K Q p) (K.mul (mu K (2 * (p + 1))) (pwR K Q (2 * (p + 1) * (2 * (p + 1)))))
      = K.add (evS K (gq K Q) p) (K.mul (AltDiff.two K) (pwR K Q ((2 * p + 1 + 1) * (2 * p + 1 + 1))))
    rw [W0_evS Q p, show 2 * (p + 1) = 2 * p + 1 + 1 by lib_nat]
    rfl

theorem V0_odS (Q : R) : ∀ p, V0 K Q p = odS K (gq K Q) p
  | 0 => by
    show K.add K.zero (K.mul (K.add K.one K.one) (pwR K Q ((2 * 0 + 1) * (2 * 0 + 1))))
      = K.mul (AltDiff.two K) (pwR K Q (1 * 1))
    rw [show (2 * 0 + 1) * (2 * 0 + 1) = 1 * 1 by lib_nat]
    unfold AltDiff.two
    generalize pwR K Q (1 * 1) = x
    lib_ring
  | p + 1 => by
    show K.add (V0 K Q p) (K.mul (mu K (2 * (p + 1) + 1)) (pwR K Q ((2 * (p + 1) + 1) * (2 * (p + 1) + 1))))
      = K.add (odS K (gq K Q) p) (K.mul (AltDiff.two K) (pwR K Q ((2 * p + 1 + 1 + 1) * (2 * p + 1 + 1 + 1))))
    rw [V0_odS Q p, show 2 * (p + 1) + 1 = 2 * p + 1 + 1 + 1 by lib_nat]
    rfl

/-- **the window difference is the ϑ₄ partial sum** -/
theorem W0_sub_V0 (Q : R) (p : Nat) :
    K.add (W0 K Q p) (K.neg (V0 K Q p)) = AltDiff.tS K (gq K Q) (2 * p + 1) := by
  rw [W0_evS, V0_odS, tS_evod]

end HeatWinTheta

#print axioms HeatWinTheta.W0_evS
#print axioms HeatWinTheta.V0_odS
#print axioms HeatWinTheta.W0_sub_V0
