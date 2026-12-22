/-
  lib/acc/AccFieldCost43.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), M4 count F43: the bit bound of the
  dominant factor U^X of the closed table cost (AccFieldCost40), U = cb J (a + 1) = (a+1)^(3^J), X = (3^J·W + 1)^L:
      a + 1 ≤ 2^β, 3^J·W + 1 ≤ 2^γ  ⇒  U^X ≤ 2^(β·3^J·2^(γ·L))                                   (ux_bits)
  so the build cost is at most 2^n' as soon as β·3^J·2^(γ·L) (plus the smaller terms) is at most n'; with
  J ≤ depth2 Nn and depth Nn ≤ A^Km (AccFieldCost39) every quantity is explicit.
    cb_bits, ux_bits
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFieldCost42

namespace LibAccFieldCost43
open LibAccFieldCost30 LibAccFieldCost42

theorem cb_bits {y β : Nat} (h : y ≤ 2 ^ β) : ∀ J, cb J y ≤ 2 ^ (β * 3 ^ J)
  | 0 => by rw [Nat.pow_zero, Nat.mul_one]; exact h
  | J + 1 => by
    show cb J y * cb J y * cb J y ≤ 2 ^ (β * (3 ^ J * 3))
    have ih := cb_bits h J
    have e : β * (3 ^ J * 3) = β * 3 ^ J + β * 3 ^ J + β * 3 ^ J := by generalize 3 ^ J = z; lib_nat
    rw [e]
    exact b_mul (b_mul ih ih) ih

/-- **The bit bound of the dominant factor.** -/
theorem ux_bits (a W J L β γ : Nat) (ha : a + 1 ≤ 2 ^ β) (hv : 3 ^ J * W + 1 ≤ 2 ^ γ) :
    cb J (a + 1) ^ ((3 ^ J * W + 1) ^ L) ≤ 2 ^ (β * 3 ^ J * 2 ^ (γ * L)) := by
  have h1 := cb_bits ha J
  have h2 : (3 ^ J * W + 1) ^ L ≤ 2 ^ (γ * L) := b_pow hv L
  exact Nat.le_trans (b_pow h1 _) (LibAccFieldCost23.pow2_mono (Nat.mul_le_mul_left _ h2))

end LibAccFieldCost43

#print axioms LibAccFieldCost43.cb_bits
#print axioms LibAccFieldCost43.ux_bits
