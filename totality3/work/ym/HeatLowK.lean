/-
  ym/HeatLowK — T45, G78m route (f), part 6e(g): the even heat-product coefficient bounded below with the window
  second moment cut at k (HeatW2), for 0 ≤ Q ≤ 1 and p = k + J:
    (2p+2)² · B · W₀ ≤ 4 q² c_{2p} + (2k)² · B · W₀ + B · 2 Q^{(2k+2)²} Tl(k, J).
  Compared with HeatLow (cut k = p), the subtracted moment is (2k)² instead of (2p)², so for k ≪ p the bound is
  c_{2p} ≳ ((2p+2)² − (2k)²) B W₀ / 4q².  Lean 4 core only, no axioms.
-/
import ym.HeatLow
import ym.HeatW2T

namespace HeatLowK

open YMChain LinkIntegral SU2Char HeatPair ThetaDup2 CgSplit CgCorr HeatR HeatCg HeatAsm HeatFac HeatFac2 MigdalCone
  HeatLow HeatW2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- **even coefficient, lower bound with the cut second moment** -/
theorem cgc_even_lowK (h1 : O.le K.zero K.one) (Q : R) (hQ : O.le K.zero Q) (hQ1 : O.le Q K.one) (k J r : Nat) :
    O.le (K.mul (cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2))) (K.mul (Bout K Q (k + J) (r + 1)) (W0 K Q (k + J))))
      (K.add (K.mul (cN K 4) (K.mul (cgc K (hl K Q (2 * (k + J) + 1 + r)) (hl K Q (2 * (k + J) + 1 + r)) (2 * (k + J)))
          (pwR K (K.mul Q Q) 2)))
        (K.add (K.mul (Bout K Q (k + J) (r + 1)) (K.mul (cN K (2 * k * (2 * k))) (W0 K Q (k + J))))
          (K.mul (Bout K Q (k + J) (r + 1))
            (K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)))))) := by
  rw [cgc_even_fac]
  have hA := O.mul_le_mul_right _ _ _ (Aout_ge K O h1 Q hQ (k + J) (r + 1)) (W0_nn K O h1 Q hQ (k + J))
  have hW := O.mul_le_mul_right _ _ _ (W2_split K O h1 Q hQ hQ1 k J) (Bout_nn K O h1 Q hQ (k + J) (r + 1))
  have hX := Xtr_nn K O h1 Q hQ (k + J) r
  have hD := O.add_le_add _ _ _ _ hW (O.le_refl (K.neg (K.mul (W2 K Q (k + J)) (Bout K Q (k + J) (r + 1)))))
  have hS := O.add_le_add _ _ _ _ hA (O.add_le_add _ _ _ _ hX hD)
  generalize Aout K Q (k + J) (r + 1) = A at hA hS ⊢
  generalize Bout K Q (k + J) (r + 1) = B at hA hW hD hS ⊢
  generalize W0 K Q (k + J) = W at hA hW hD hS ⊢
  generalize W2 K Q (k + J) = V at hW hD hS ⊢
  generalize Xtr K Q (k + J) r = X at hX hS ⊢
  generalize K.mul (two K) (K.mul (pwR K Q (2 * (k + 1) * (2 * (k + 1)))) (Tl K Q k J)) = E at hW hD hS ⊢
  generalize cN K ((2 * (k + J) + 2) * (2 * (k + J) + 2)) = m at hA hS ⊢
  generalize cN K (2 * k * (2 * k)) = n at hW hD hS ⊢
  rw [show K.add (K.mul (K.mul m B) W) (K.add K.zero (K.add (K.mul V B) (K.neg (K.mul V B)))) = K.mul m (K.mul B W) by
    lib_ring] at hS
  rw [show K.add (K.mul A W) (K.add X (K.add (K.mul (K.add (K.mul n W) E) B) (K.neg (K.mul V B))))
    = K.add (K.add (K.add (K.mul A W) (K.neg (K.mul B V))) X) (K.add (K.mul B (K.mul n W)) (K.mul B E)) by lib_ring] at hS
  exact hS

end HeatLowK

#print axioms HeatLowK.cgc_even_lowK
