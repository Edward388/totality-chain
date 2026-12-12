/-
  lib/ConvBridge.lean — T46 shared library (G2025–G2027): lib/ConvBridgeCore (cv_conv, cv_anti, conv_le, anti_zero_or,
  conv_zero_or) together with the power support lemma for LibCvPowLC.cpow:
    cpow_mod       A supported on exponents ≡ r (mod m) ⇒ cpow A k supported on exponents ≡ (k+1)·r
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvBridgeCore
import lib.CvPowLC

namespace LibConvBridge
open DetChain LibRing YMChain LibAntiTri LibConvAnti LibConvSupport

variable {R : Type} (K : CRing R)

/-- **Supports of convolution powers.** -/
theorem cpow_mod (A : Nat → R) (m r : Nat) (hA : ∀ j, A j = K.zero ∨ ∃ q, j = m * q + r) :
    ∀ k j, LibCvPowLC.cpow K A k j = K.zero ∨ ∃ q, j = m * q + (k + 1) * r
  | 0, j => by
    cases hA j with
    | inl h => exact Or.inl h
    | inr h =>
      obtain ⟨q, hq⟩ := h
      exact Or.inr ⟨q, by rw [hq]; lib_nat⟩
  | k + 1, j => by
    show LibNewton.cv K A (LibCvPowLC.cpow K A k) j = K.zero ∨ ∃ q, j = m * q + (k + 1 + 1) * r
    rw [cv_conv K j A (LibCvPowLC.cpow K A k)]
    exact conv_zero_or K A (LibCvPowLC.cpow K A k) (fun j => ∃ q, j = m * q + r)
      (fun t => ∃ q, t = m * q + (k + 1) * r) (fun t => ∃ q, t = m * q + (k + 1 + 1) * r) hA (cpow_mod A m r hA k)
      (fun j t hj ht => by
        obtain ⟨q1, h1⟩ := hj
        obtain ⟨q2, h2⟩ := ht
        exact ⟨q1 + q2, by rw [h1, h2]; lib_nat⟩) j

end LibConvBridge

#print axioms LibConvBridge.cpow_mod
