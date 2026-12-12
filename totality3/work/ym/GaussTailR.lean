/-
  ym/GaussTailR — T45, G78m route (f), part 6e(b): neighbouring half-lattice Gaussian tails
    G(m, T) = Σ_{t<T} Q^{(m+2t)²}      (B_n = G(n+2, T)),   0 ≤ Q ≤ 1:
    tail_up    G(m+1, T) ≤ Q^{2m+1} · G(m, T)
    tail_low   G(m, T+1) ≤ Q^{m²} + G(m+1, T)
  Lean 4 core only, no axioms.
-/
import ym.HeatOddB
import ym.ConeBound

namespace GaussTailR

open YMChain LinkIntegral SU2Char MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def G (Q : R) (m T : Nat) : R := QBinom.sumN K (fun t => pwR K Q ((m + 2 * t) * (m + 2 * t))) T

theorem tail_up (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (m T : Nat) :
    O.le (G K Q (m + 1) T) (K.mul (pwR K Q (2 * m + 1)) (G K Q m T)) := by
  show O.le (QBinom.sumN K _ T) (K.mul _ (QBinom.sumN K _ T))
  rw [← QBinom.sumN_mul]
  exact TripleE.sumN_mono_lt K O _ _ T (fun t _ => by
    show O.le (pwR K Q ((m + 1 + 2 * t) * (m + 1 + 2 * t)))
      (K.mul (pwR K Q (2 * m + 1)) (pwR K Q ((m + 2 * t) * (m + 2 * t))))
    rw [← GKS.pwR_add]
    exact ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (by
      rw [show (m + 1 + 2 * t) * (m + 1 + 2 * t) = (2 * m + 1 + (m + 2 * t) * (m + 2 * t)) + 4 * t by lib_nat]
      exact Nat.le_add_right _ _))

theorem tail_low (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (m T : Nat) :
    O.le (G K Q m (T + 1)) (K.add (pwR K Q (m * m)) (G K Q (m + 1) T)) := by
  show O.le (QBinom.sumN K _ (T + 1)) _
  rw [ThetaDup2.sumN_front]
  exact O.add_le_add _ _ _ _ (by rw [show m + 2 * 0 = m by lib_nat]; exact O.le_refl _)
    (TripleE.sumN_mono_lt K O _ _ T (fun t _ => by
      show O.le (pwR K Q ((m + 2 * (t + 1)) * (m + 2 * (t + 1)))) (pwR K Q ((m + 1 + 2 * t) * (m + 1 + 2 * t)))
      exact ConeBound.pw_anti K O h1 Q hQ0 hQ1 _ _ (by
        rw [show (m + 2 * (t + 1)) * (m + 2 * (t + 1)) = (m + 1 + 2 * t) * (m + 1 + 2 * t) + (2 * m + 4 * t + 3) by lib_nat]
        exact Nat.le_add_right _ _)))

end GaussTailR

#print axioms GaussTailR.tail_up
#print axioms GaussTailR.tail_low
