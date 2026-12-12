/-
  ym/HeatUp — T45, G78m route (f), part 6d(f): the upper bound for the even heat-product coefficient
  (ordered ring, 0 ≤ Q):   4 q² c_{2p} ≤ A·W₀ + X   (drop −B·W₂ ≤ 0).  Lean 4 core only, no axioms.
-/
import ym.HeatLow

namespace HeatUp

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatAsm HeatFac HeatFac2 HeatLow
  MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem W2_nn (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p : Nat) : O.le K.zero (W2 K Q p) :=
  sum_nn K O _ _ (fun _ _ => O.mul_nonneg _ _ (mu_nn K O h1 _)
    (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O Q hQ h1 _)))

/-- **upper bound for the even heat-product coefficient** -/
theorem cgc_even_up (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (p r : Nat) :
    O.le (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * p + 1 + r)) (hl K Q (2 * p + 1 + r)) (2 * p)) (pwR K (K.mul Q Q) 2)))
      (K.add (K.mul (Aout K Q p (r + 1)) (W0 K Q p)) (Xtr K Q p r)) := by
  rw [cgc_even_fac]
  have hBW := O.mul_nonneg _ _ (Bout_nn K O h1 Q hQ p (r + 1)) (W2_nn K O h1 Q hQ p)
  have hS := O.add_le_add _ _ _ _ (O.le_refl (K.add (K.add (K.mul (Aout K Q p (r + 1)) (W0 K Q p))
    (K.neg (K.mul (Bout K Q p (r + 1)) (W2 K Q p)))) (Xtr K Q p r))) hBW
  generalize Aout K Q p (r + 1) = A at hS ⊢
  generalize K.mul (Bout K Q p (r + 1)) (W2 K Q p) = V at hS ⊢
  generalize W0 K Q p = W at hS ⊢
  generalize Xtr K Q p r = X at hS ⊢
  rw [show K.add (K.add (K.add (K.mul A W) (K.neg V)) X) K.zero = K.add (K.add (K.mul A W) (K.neg V)) X by lib_ring,
    show K.add (K.add (K.add (K.mul A W) (K.neg V)) X) V = K.add (K.mul A W) X by lib_ring] at hS
  exact hS

end HeatUp

#print axioms HeatUp.W2_nn
#print axioms HeatUp.cgc_even_up
