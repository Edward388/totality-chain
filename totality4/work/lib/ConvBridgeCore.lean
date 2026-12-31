/-
  lib/ConvBridgeCore.lean — T46 shared library (G2025–G2027; split out of lib/ConvBridge to keep the import closure small): the convolution LibNewton.cv (used by LCConv, CvPowLC and
  the log-concavity chain) equals LibConvAnti.conv and the antidiagonal sum, so both tool sets apply together.

    cv_conv        LibNewton.cv f g k = LibConvAnti.conv f g k
    cv_anti        LibNewton.cv f g k = anti (fun i j => f i·g j) k
    conv_le        0 ≤ a ≤ a', 0 ≤ b ≤ b' termwise ⇒ conv a b ≤ conv a' b'
    anti_zero_or   each term 0 or j + k ∈ Q ⇒ anti F T = 0 ∨ T ∈ Q   (constructive)
    conv_zero_or   the same for conv a b
    (cpow_mod is in lib/ConvBridge, which imports this file and lib/CvPowLC)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvSupport
import lib.Newton

namespace LibConvBridge
open DetChain LibRing YMChain LibAntiTri LibAntiHalf LibConvAnti LibConvSupport

variable {R : Type} (K : CRing R)

theorem cv_conv : ∀ k (f g : Nat → R), LibNewton.cv K f g k = conv K f g k
  | 0, _, _ => rfl
  | k + 1, f, g => by
    show K.add (K.mul (f 0) (g (k + 1))) (LibNewton.cv K (fun i => f (i + 1)) g k)
      = K.add (K.mul (f 0) (g (k + 1))) (conv K (fun i => f (i + 1)) g k)
    rw [cv_conv k (fun i => f (i + 1)) g]

theorem cv_anti (f g : Nat → R) (k : Nat) : LibNewton.cv K f g k = anti K (fun i j => K.mul (f i) (g j)) k := by
  rw [cv_conv K k f g, conv_anti K k f g]

variable (O : ORing K)

theorem mul_le_mul_nn (a a' b b' : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (haa : O.le a a') (hbb : O.le b b') :
    O.le (K.mul a b) (K.mul a' b') := by
  have h1 : O.le (K.mul a b) (K.mul a' b) := O.mul_le_mul_right _ _ _ haa hb
  have h2 : O.le (K.mul b a') (K.mul b' a') := O.mul_le_mul_right _ _ _ hbb (O.le_trans _ _ _ ha haa)
  rw [show K.mul b a' = K.mul a' b by lib_ring, show K.mul b' a' = K.mul a' b' by lib_ring] at h2
  exact O.le_trans _ _ _ h1 h2

/-- **Monotonicity of the Cauchy product.** -/
theorem conv_le (a a' b b' : Nat → R) (ha : ∀ j, O.le K.zero (a j)) (hb : ∀ k, O.le K.zero (b k))
    (haa : ∀ j, O.le (a j) (a' j)) (hbb : ∀ k, O.le (b k) (b' k)) (T : Nat) :
    O.le (conv K a b T) (conv K a' b' T) := by
  rw [conv_anti K T a b, conv_anti K T a' b']
  exact anti_le K O T _ _ (fun j k => mul_le_mul_nn K O _ _ _ _ (ha j) (hb k) (haa j) (hbb k))

end LibConvBridge

namespace LibConvBridge
open DetChain LibRing YMChain LibAntiTri LibConvAnti LibConvSupport

variable {R : Type} (K : CRing R)

/-- Constructive support: each term is 0 or lands in Q ⇒ the antidiagonal sum is 0 or T ∈ Q. -/
theorem anti_zero_or : ∀ T (F : Nat → Nat → R) (Q : Nat → Prop), (∀ j k, F j k = K.zero ∨ Q (j + k)) →
    anti K F T = K.zero ∨ Q T
  | 0, _, _, h => h 0 0
  | T + 1, F, Q, h => by
    have ih := anti_zero_or T (fun j k => F (j + 1) k) (fun t => Q (t + 1))
      (fun j k => by
        cases h (j + 1) k with
        | inl e => exact Or.inl e
        | inr q => exact Or.inr (by show Q (j + k + 1); rw [show j + k + 1 = j + 1 + k by lib_nat]; exact q))
    show K.add (F 0 (T + 1)) (anti K (fun j k => F (j + 1) k) T) = K.zero ∨ Q (T + 1)
    cases h 0 (T + 1) with
    | inr q => exact Or.inr (by rw [← Nat.zero_add (T + 1)]; exact q)
    | inl e0 =>
      cases ih with
      | inr q => exact Or.inr q
      | inl e1 => exact Or.inl (by rw [e0, e1]; lib_ring)

theorem conv_zero_or (a b : Nat → R) (Pa Pb Q : Nat → Prop) (ha : ∀ j, a j = K.zero ∨ Pa j)
    (hb : ∀ k, b k = K.zero ∨ Pb k) (hQ : ∀ j k, Pa j → Pb k → Q (j + k)) (T : Nat) :
    conv K a b T = K.zero ∨ Q T := by
  rw [conv_anti K T a b]
  refine anti_zero_or K T _ Q (fun j k => ?_)
  cases ha j with
  | inl h => exact Or.inl (by show K.mul (a j) (b k) = K.zero; rw [h]; generalize b k = x; lib_ring)
  | inr hj =>
    cases hb k with
    | inl h => exact Or.inl (by show K.mul (a j) (b k) = K.zero; rw [h]; generalize a j = x; lib_ring)
    | inr hk => exact Or.inr (hQ j k hj hk)

end LibConvBridge

#print axioms LibConvBridge.cv_conv
#print axioms LibConvBridge.cv_anti
#print axioms LibConvBridge.conv_le
#print axioms LibConvBridge.anti_zero_or
#print axioms LibConvBridge.conv_zero_or

#print axioms LibConvBridge.mul_le_mul_nn
