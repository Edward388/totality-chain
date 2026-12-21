/-
  lib/ConvSupport.lean — T46 shared library (G2023): supports of Cauchy products (no decidability, no classical
  logic: support hypotheses are stated as `a j = 0 ∨ P j`).

    anti_zero_of   F j k = 0 whenever j + k = T ⇒ anti F T = 0
    conv_support   a j = 0 ∨ Pa j, b k = 0 ∨ Pb k, (Pa j ∧ Pb k ⇒ Q (j + k)), ¬ Q T ⇒ conv a b T = 0
    conv_mod       exponents of a ≡ r₁, of b ≡ r₂ (mod m) ⇒ conv a b T = 0 unless T = m·q + (r₁ + r₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvAnti

namespace LibConvSupport
open DetChain LibRing YMChain LibAntiTri LibConvAnti

variable {R : Type} (K : CRing R)

theorem anti_zero_of : ∀ T (F : Nat → Nat → R), (∀ j k, j + k = T → F j k = K.zero) → anti K F T = K.zero
  | 0, _, h => h 0 0 rfl
  | T + 1, F, h => by
    show K.add (F 0 (T + 1)) (anti K (fun j k => F (j + 1) k) T) = K.zero
    rw [h 0 (T + 1) (Nat.zero_add (T + 1)),
      anti_zero_of T (fun j k => F (j + 1) k) (fun j k hjk => h (j + 1) k (by rw [Nat.succ_add, hjk]))]
    lib_ring

/-- **Support of a product.** -/
theorem conv_support (a b : Nat → R) (Pa Pb Q : Nat → Prop) (ha : ∀ j, a j = K.zero ∨ Pa j)
    (hb : ∀ k, b k = K.zero ∨ Pb k) (hQ : ∀ j k, Pa j → Pb k → Q (j + k)) (T : Nat) (hT : ¬ Q T) :
    conv K a b T = K.zero := by
  rw [conv_anti K T a b]
  refine anti_zero_of K T _ (fun j k hjk => ?_)
  cases ha j with
  | inl h => show K.mul (a j) (b k) = K.zero; rw [h]; generalize b k = x; lib_ring
  | inr hj =>
    cases hb k with
    | inl h => show K.mul (a j) (b k) = K.zero; rw [h]; generalize a j = x; lib_ring
    | inr hk => exact absurd (hjk ▸ hQ j k hj hk) hT

/-- **Residue classes add.** -/
theorem conv_mod (a b : Nat → R) (m r1 r2 : Nat) (ha : ∀ j, a j = K.zero ∨ ∃ q, j = m * q + r1)
    (hb : ∀ k, b k = K.zero ∨ ∃ q, k = m * q + r2) (T : Nat) (hT : ¬ ∃ q, T = m * q + (r1 + r2)) :
    conv K a b T = K.zero :=
  conv_support K a b (fun j => ∃ q, j = m * q + r1) (fun k => ∃ q, k = m * q + r2) (fun t => ∃ q, t = m * q + (r1 + r2))
    ha hb (fun j k hj hk => by
      obtain ⟨q1, h1⟩ := hj
      obtain ⟨q2, h2⟩ := hk
      exact ⟨q1 + q2, by rw [h1, h2]; lib_nat⟩) T hT

end LibConvSupport

#print axioms LibConvSupport.anti_zero_of
#print axioms LibConvSupport.conv_support
#print axioms LibConvSupport.conv_mod
