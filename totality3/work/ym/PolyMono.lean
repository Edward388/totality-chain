/-
  ym/PolyMono — T45, G56e-4b5 [T1] (R2a): monotonicity of the Horner forms of PolyBox for nonnegative data,
      evB_mono_ev   ev₁ ≤ ev₂ on the coefficients (X, W ≥ 0)      ⇒  evB_{ev₁} X W a n ≤ evB_{ev₂} X W a n
      evB_mono_X    0 ≤ ev on the coefficients, 0 ≤ X ≤ X', 0 ≤ W ⇒  evB X W a n ≤ evB X' W a n
  so a nested tensor with nonnegative entries is monotone in each of its variables (used to substitute the
  bound Y_i ≤ u(1 + c ξ) into the coefficientwise absolute value of the eighth difference).
  Lean 4 core only, no axioms.
-/
import ym.PolyBox

namespace PolyMono

open DetChain LibRing PolyBox

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)
variable {C : Type}

theorem mul_le_left (X a b : R) (hX : O.le K.zero X) (h : O.le a b) : O.le (K.mul X a) (K.mul X b) := by
  have t := O.mul_le_mul_right _ _ _ h hX
  rw [K.mul_comm a X, K.mul_comm b X] at t
  exact t

theorem evB_mono_ev (h1 : O.le K.zero K.one) (nn : C → Bool) (ev₁ ev₂ : C → R)
    (hle : ∀ c, nn c = true → O.le (ev₁ c) (ev₂ c)) (X W : R) (hX : O.le K.zero X) (hW : O.le K.zero W) :
    ∀ (a : List C) (n : Nat), allT nn a = true → O.le (evB K ev₁ X W a n) (evB K ev₂ X W a n)
  | [], _, _ => O.le_refl _
  | c :: r, n, h => by
    have h0 := hle c (RingZ.and_l h)
    have hr := evB_mono_ev h1 nn ev₁ ev₂ hle X W hX hW r (n - 1) (RingZ.and_r h)
    have t1 := O.mul_le_mul_right _ _ _ h0 (PolyBox.pw_nn K O h1 W hW n)
    have t2 := mul_le_left K O X _ _ hX hr
    exact O.add_le_add _ _ _ _ t1 t2

theorem evB_mono_X (h1 : O.le K.zero K.one) (nn : C → Bool) (ev : C → R)
    (hnn : ∀ c, nn c = true → O.le K.zero (ev c)) (X X' W : R) (hX : O.le K.zero X) (hXX : O.le X X')
    (hW : O.le K.zero W) :
    ∀ (a : List C) (n : Nat), allT nn a = true → O.le (evB K ev X W a n) (evB K ev X' W a n)
  | [], _, _ => O.le_refl _
  | c :: r, n, h => by
    have hr := evB_mono_X h1 nn ev hnn X X' W hX hXX hW r (n - 1) (RingZ.and_r h)
    have hX' : O.le K.zero X' := O.le_trans _ _ _ hX hXX
    have hE' := PolyBox.ev_nn K ev O h1 nn hnn X' W hX' hW r (n - 1) (RingZ.and_r h)
    have t2 := O.le_trans _ _ _ (mul_le_left K O X _ _ hX hr) (O.mul_le_mul_right _ _ _ hXX hE')
    exact O.add_le_add _ _ _ _ (O.le_refl _) t2

end PolyMono

#print axioms PolyMono.mul_le_left
#print axioms PolyMono.evB_mono_ev
#print axioms PolyMono.evB_mono_X
