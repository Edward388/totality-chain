/-
  ym/HeatU — T45, G44 (route 1, exact identity): for the heat list H_j = (j+1) q^{j(j+2)}, q = Q²,
    4q² Σ_j H_j²       = Σ_j M² Q^{M²}            (M = 2j+2, even),
    4q² Σ_j H_jH_{j+1} + Σ_j Q^{M²+1} = Σ_j M² Q^{M²+1}   (M = 2j+3, odd),
  so u(H·H) = c₁/(2c₀) = Σ_{odd M} (M²−1)Q^{M²+1} / Σ_{even M} M² Q^{M²} exactly. Lean 4 core only, no axioms.
-/
import ym.UFlow

namespace HeatU

open YMChain LinkIntegral SU2Char HeatDec HeatPair UFlow CgSplit

variable {R : Type} (K : DetChain.CRing R)

theorem dist_self : ∀ j, dist j j = 0
  | 0 => rfl
  | j + 1 => dist_self j

theorem dist_succ : ∀ j, dist j (j + 1) = 1
  | 0 => rfl
  | j + 1 => dist_succ j

/-- Σ_{j=m}^{m+L−1} M² Q^{M²}, M = 2j+2 -/
def Esum (Q : R) : Nat → Nat → R
  | _, 0 => K.zero
  | m, L + 1 => K.add (K.mul (cN K ((m + m + 2) * (m + m + 2))) (pwR K Q ((m + m + 2) * (m + m + 2) + 0 * 0))) (Esum Q (m + 1) L)

/-- Σ Q^{M²+1} and Σ M² Q^{M²+1}, M = 2j+3 -/
def Osum0 (Q : R) : Nat → Nat → R
  | _, 0 => K.zero
  | m, L + 1 => K.add (pwR K Q ((m + (m + 1) + 2) * (m + (m + 1) + 2) + 1 * 1)) (Osum0 Q (m + 1) L)

def Osum2 (Q : R) : Nat → Nat → R
  | _, 0 => K.zero
  | m, L + 1 => K.add (K.mul (cN K ((m + (m + 1) + 2) * (m + (m + 1) + 2))) (pwR K Q ((m + (m + 1) + 2) * (m + (m + 1) + 2) + 1 * 1)))
      (Osum2 Q (m + 1) L)

/-- **c₀ of the heat product, exact** -/
theorem sq_heat (Q : R) : ∀ L m, K.mul (cN K 4) (K.mul (sqS K (heat K (K.mul Q Q) m L)) (pwR K (K.mul Q Q) 2)) = Esum K Q m L
  | 0, _ => by show K.mul (cN K 4) (K.mul K.zero (pwR K (K.mul Q Q) 2)) = K.zero; rw [K.mul_comm K.zero, DetChain.mul_zero, DetChain.mul_zero]
  | L + 1, m => by
    have hp := heat_pair K Q m m
    rw [dist_self] at hp
    show K.mul (cN K 4) (K.mul (K.add (K.mul (K.mul (cN K (m + 1)) (pwR K (K.mul Q Q) (m * (m + 2))))
        (K.mul (cN K (m + 1)) (pwR K (K.mul Q Q) (m * (m + 2))))) (sqS K (heat K (K.mul Q Q) (m + 1) L))) (pwR K (K.mul Q Q) 2))
      = K.add _ (Esum K Q (m + 1) L)
    rw [← sq_heat Q L (m + 1)]
    have c0 : cN K (0 * 0) = K.zero := rfl
    rw [c0] at hp
    rw [← hp]
    generalize sqS K (heat K (K.mul Q Q) (m + 1) L) = T
    generalize K.mul (cN K (m + 1)) (pwR K (K.mul Q Q) (m * (m + 2))) = H
    generalize pwR K (K.mul Q Q) 2 = q2
    generalize pwR K Q ((m + m + 2) * (m + m + 2) + 0 * 0) = X
    lib_ring

/-- **c₁ of the heat product, exact** (adjacent sum of L+1 entries has L pairs) -/
theorem adj_heat (Q : R) : ∀ L m, K.add (Osum0 K Q m L)
    (K.mul (cN K 4) (K.mul (adjS K (heat K (K.mul Q Q) m (L + 1))) (pwR K (K.mul Q Q) 2))) = Osum2 K Q m L
  | 0, m => by
    show K.add K.zero (K.mul (cN K 4) (K.mul K.zero (pwR K (K.mul Q Q) 2))) = K.zero
    rw [K.mul_comm K.zero, DetChain.mul_zero, DetChain.mul_zero, K.zero_add]
  | L + 1, m => by
    have hp := heat_pair K Q m (m + 1)
    rw [dist_succ] at hp
    have ih := adj_heat Q L (m + 1)
    show K.add (K.add (pwR K Q ((m + (m + 1) + 2) * (m + (m + 1) + 2) + 1 * 1)) (Osum0 K Q (m + 1) L))
      (K.mul (cN K 4) (K.mul (K.add (K.mul (K.mul (cN K (m + 1)) (pwR K (K.mul Q Q) (m * (m + 2))))
        (K.mul (cN K (m + 1 + 1)) (pwR K (K.mul Q Q) ((m + 1) * (m + 1 + 2)))))
        (adjS K (heat K (K.mul Q Q) (m + 1) (L + 1)))) (pwR K (K.mul Q Q) 2)))
      = K.add _ (Osum2 K Q (m + 1) L)
    rw [← ih]
    have c1 : cN K (1 * 1) = K.one := SU2CharExp.cN_one K
    rw [c1] at hp
    rw [← hp]
    generalize adjS K (heat K (K.mul Q Q) (m + 1) (L + 1)) = T
    generalize Osum0 K Q (m + 1) L = O0
    generalize K.mul (cN K (m + 1)) (pwR K (K.mul Q Q) (m * (m + 2))) = H1
    generalize K.mul (cN K (m + 1 + 1)) (pwR K (K.mul Q Q) ((m + 1) * (m + 1 + 2))) = H2
    generalize pwR K (K.mul Q Q) 2 = q2
    generalize pwR K Q ((m + (m + 1) + 2) * (m + (m + 1) + 2) + 1 * 1) = X
    lib_ring

end HeatU

#print axioms HeatU.sq_heat
#print axioms HeatU.adj_heat
