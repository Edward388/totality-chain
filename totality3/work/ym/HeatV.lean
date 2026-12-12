/-
  ym/HeatV — T45, G44-L1 (n = 0 case, key local inequality): for the heat kernel Y_m = (m+1)q^{m(m+2)} the ratio
  v_m = (Y_m + Y_{m+2})/(2Y_{m+1}) is nondecreasing, in the inner (q^E removed) form with P = Q^{2m+5}, Q = q²:
    (m+1)(m+3)·Q + (m+3)²·P ≤ (m+2)² + (m+2)(m+4)·P·Q.
  Proof: Bernoulli Q^k(1 + k(1−Q)) ≤ 1 and (m+2)(m+4) = (m+1)(m+3) + (2m+5). Lean 4 core only, no axioms.
-/
import ym.Bern

namespace HeatV

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sub_nn (x y : R) (h : O.le x y) : O.le K.zero (K.add y (K.neg x)) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg x))
  rw [show K.add x (K.neg x) = K.zero by lib_ring] at s; exact s

theorem le_add_nn (y x : R) (h : O.le K.zero x) : O.le y (K.add y x) := by
  have s := O.add_le_add _ _ _ _ (O.le_refl y) h
  rw [show K.add y K.zero = y by lib_ring] at s; exact s

theorem nA (m : Nat) : (m + 3) * (m + 3) = (m + 1) * (m + 3) + (2 * m + 5) + 1 := by lib_nat
theorem nB (m : Nat) : (m + 2) * (m + 4) = (m + 1) * (m + 3) + (2 * m + 5) := by lib_nat
theorem nC (m : Nat) : (m + 2) * (m + 2) = (m + 1) * (m + 3) + 1 := by lib_nat

/-- **inner inequality for v_m nondecreasing** -/
theorem inner (h1 : O.le K.zero K.one) (Q : R) (hQ0 : O.le K.zero Q) (hQ1 : O.le Q K.one) (m : Nat) :
    O.le (K.add (K.mul (cN K ((m + 1) * (m + 3))) Q) (K.mul (cN K ((m + 3) * (m + 3))) (pwR K Q (2 * m + 5))))
      (K.add (cN K ((m + 2) * (m + 2))) (K.mul (cN K ((m + 2) * (m + 4))) (K.mul (pwR K Q (2 * m + 5)) Q))) := by
  have ht : O.le K.zero (K.add K.one (K.neg Q)) := sub_nn K O _ _ hQ1
  have hQ : O.le (K.mul Q (K.add K.one (K.add K.one (K.neg Q)))) K.one := by
    have sq := O.mul_nonneg _ _ ht ht
    have s := le_add_nn K O (K.mul Q (K.add K.one (K.add K.one (K.neg Q)))) _ sq
    refine O.le_trans _ _ _ s (TripleE.le_of_eq' K O _ _ ?_)
    lib_ring
  have hb := Bern.bern K O h1 Q (K.add K.one (K.neg Q)) hQ0 ht hQ (2 * m + 5)
  have hP0 := AreaLower.pw_nn K O Q hQ0 h1 (2 * m + 5)
  have hc0 := SU2CharExp.cN_nn K O h1 (2 * m + 5)
  have ha0 := SU2CharExp.cN_nn K O h1 ((m + 1) * (m + 3))
  rw [nA, nB, nC, cN_add K ((m + 1) * (m + 3) + (2 * m + 5)), cN_add K ((m + 1) * (m + 3)), cN_add K ((m + 1) * (m + 3)), SU2CharExp.cN_one K]
  generalize pwR K Q (2 * m + 5) = P at hb hP0 ⊢
  generalize cN K (2 * m + 5) = c at hb hc0 ⊢
  generalize cN K ((m + 1) * (m + 3)) = a at ha0 ⊢
  have hP1 : O.le P K.one := by
    have s := le_add_nn K O P (K.mul P (K.mul c (K.add K.one (K.neg Q)))) (O.mul_nonneg _ _ hP0 (O.mul_nonneg _ _ hc0 ht))
    refine O.le_trans _ _ _ s (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) hb)
    lib_ring
  have X1 := sub_nn K O _ _ hb
  have X2 := O.mul_nonneg _ _ (O.mul_nonneg _ _ ha0 ht) (sub_nn K O _ _ hP1)
  have X := O.add_le_add _ _ _ _ X1 X2
  rw [show K.add K.zero K.zero = K.zero by lib_ring] at X
  refine O.le_trans _ _ _ (le_add_nn K O _ _ X) (TripleE.le_of_eq' K O _ _ ?_)
  lib_ring

end HeatV

#print axioms HeatV.inner
#print axioms HeatV.sub_nn
#print axioms HeatV.le_add_nn
