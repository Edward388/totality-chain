/-
  ym/TruncCert — T45, G2c: the tail hypotheses of CertWilsonT.certified_intervalT at Kk = 29, ε = 2⁻⁸⁴:
  for 0 ≤ t ≤ 4 and every mm, cS(t, n, 30) ≤ cS(t, n, 30 + mm) ≤ cS(t, n, 30) + 2⁻⁸⁴. Lean 4 core only, no axioms.
-/
import ym.TruncNum

namespace TruncCert

open YMChain LinkIntegral SU2Char SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem h85 (h : R) (hh : K.add h h = K.one) : K.add (pwR K h 85) (pwR K h 85) = pwR K h 84 := by
  show K.add (K.mul (pwR K h 84) h) (K.mul (pwR K h 84) h) = pwR K h 84
  have d : K.add (K.mul (pwR K h 84) h) (K.mul (pwR K h 84) h) = K.mul (pwR K h 84) (K.add h h) := by lib_ring
  rw [d, hh, K.mul_comm, K.one_mul]

theorem tail_hyp (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 4)) (mm n : Nat) :
    O.le (cS K O F t n (29 + 1)) (cS K O F t n (29 + mm + 1)) ∧
      O.le (cS K O F t n (29 + mm + 1)) (K.add (cS K O F t n (29 + 1)) (pwR K h 84)) := by
  have t32 : O.le (K.add (K.mul t t) (K.mul t t)) (cN K (4 * 4 + 4 * 4)) := by
    have tt := O.le_trans _ _ _ (O.mul_le_mul_right _ _ t ht ht0)
      (by rw [K.mul_comm]; exact O.mul_le_mul_right _ _ (cN K 4) ht (SU2CharExp.cN_nn K O h1 4))
    refine O.le_trans _ _ _ (O.add_le_add _ _ _ _ tt tt) ?_
    rw [SU2Char.cN_add, cN_mul]; exact O.le_refl _
  have hK : ∀ Kk, 4 * 4 + 4 * 4 ≤ (Kk + 1) * (Kk + 1) →
      O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((Kk + 1) * (Kk + 1))) := fun Kk hk =>
    O.le_trans _ _ _ t32 (cN_mono K O h1 _ _ hk)
  have e1 : 29 + mm + 1 = 30 + mm := by lib_nat
  have e2 : 29 + mm + 1 = 29 + (mm + 1) := by lib_nat
  constructor
  · rw [e1]; exact (TruncTail.tail K O F h1 h10 t ht0 n 30 (hK 30 (by decide)) mm).1
  · have u := (TruncNum.trunc29 K O F h1 h10 h hh h0 t ht0 ht n (mm + 1)).2
    rw [h85 K h hh] at u
    have l := (TruncTail.tail K O F h1 h10 t ht0 n 29 (hK 29 (by decide)) 1).1
    rw [e2]
    exact O.le_trans _ _ _ u (O.add_le_add _ _ _ _ l (O.le_refl _))

end TruncCert

#print axioms TruncCert.tail_hyp
