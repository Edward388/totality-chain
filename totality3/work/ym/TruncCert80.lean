/-
  ym/TruncCert80 — T45, G5: tail hypotheses at Kk = 80, ε = 2⁻²⁵⁰ (t ≤ 8):
  for 0 ≤ t ≤ 8 and every mm, cS(t, n, 81) ≤ cS(t, n, 81 + mm) ≤ cS(t, n, 81) + 2⁻²⁵⁰. Lean 4 core only, no axioms.
-/
import ym.TruncNum80

namespace TruncCert80

open YMChain LinkIntegral SU2Char SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem h251 (h : R) (hh : K.add h h = K.one) : K.add (pwR K h 251) (pwR K h 251) = pwR K h 250 := by
  show K.add (K.mul (pwR K h 250) h) (K.mul (pwR K h 250) h) = pwR K h 250
  have d : K.add (K.mul (pwR K h 250) h) (K.mul (pwR K h 250) h) = K.mul (pwR K h 250) (K.add h h) := by lib_ring
  rw [d, hh, K.mul_comm, K.one_mul]

theorem tail_hyp (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 8)) (mm n : Nat) :
    O.le (cS K O F t n (80 + 1)) (cS K O F t n (80 + mm + 1)) ∧
      O.le (cS K O F t n (80 + mm + 1)) (K.add (cS K O F t n (80 + 1)) (pwR K h 250)) := by
  have t32 : O.le (K.add (K.mul t t) (K.mul t t)) (cN K (8 * 8 + 8 * 8)) := by
    have tt := O.le_trans _ _ _ (O.mul_le_mul_right _ _ t ht ht0)
      (by rw [K.mul_comm]; exact O.mul_le_mul_right _ _ (cN K 8) ht (SU2CharExp.cN_nn K O h1 8))
    refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ tt tt) ?_
    rw [SU2Char.cN_add, cN_mul]; exact O.le_refl _
  have hK : ∀ Kk, 8 * 8 + 8 * 8 ≤ (Kk + 1) * (Kk + 1) →
      O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((Kk + 1) * (Kk + 1))) := fun Kk hk =>
    O.le_trans _ _ _ t32 (cN_mono K O h1 _ _ hk)
  have e1 : 80 + mm + 1 = 81 + mm := by lib_nat
  have e2 : 80 + mm + 1 = 80 + (mm + 1) := by lib_nat
  constructor
  · rw [e1]; exact (TruncTail.tail K O F h1 h10 t ht0 n 81 (hK 81 (by decide)) mm).1
  · have u := (TruncNum80.trunc80 K O F h1 h10 h hh h0 t ht0 ht n (mm + 1)).2
    rw [h251 K h hh] at u
    have l := (TruncTail.tail K O F h1 h10 t ht0 n 80 (hK 80 (by decide)) 1).1
    rw [e2]
    exact O.le_trans _ _ _ u (O.add_le_add _ _ _ _ l (O.le_refl _))

end TruncCert80

#print axioms TruncCert80.tail_hyp
