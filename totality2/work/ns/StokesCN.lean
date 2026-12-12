/-
  ns/StokesCN.lean — T37 cycle 770 (goal G481): one mode of the linear (Stokes) Crank–Nicolson step, over any
  ordered ring with no zero divisors (ℚ included). With x = hνk ≥ 0 and a' − a = −x(a' + a):
    lin_form     (1 + x)·a' = (1 − x)·a
    lin_unique   two solutions a', b' from the same a coincide (1 + x ≠ 0)
    lin_damp     a'² ≤ a²     ((1 + x)² a'² = (1 − x)² a² and (1 − x)² ≤ (1 + x)²)
  The damping factor (1 − x)/(1 + x) ∈ [−1, 1]; G478b (the nonlinear step) is the perturbation of this.

  Lean 4 core plus ns/GoodModesQ (ne_of_one_add, mul_ne, one_eq_zero_of), ns/RatModelU (le_mul_rg),
  lib/RingTac (lib_ring).
-/
import ns.GoodModesQ

namespace StokesCN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge GoodModesQ RatModelU

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

omit O in
theorem lin_form (a a' x : R) (step : K.add a' (K.neg a) = K.neg (K.mul x (K.add a' a))) :
    K.mul (K.add K.one x) a' = K.mul (K.add K.one (K.neg x)) a := by
  have : K.mul (K.add K.one x) a' = K.add (K.add (K.add a' (K.neg a)) (K.mul x (K.add a' a)))
      (K.mul (K.add K.one (K.neg x)) a) := by lib_ring
  rw [this, step]; lib_ring

theorem lin_unique (h10 : K.one ≠ K.zero) (a a' b' x : R) (hx : O.nn x)
    (s1 : K.add a' (K.neg a) = K.neg (K.mul x (K.add a' a)))
    (s2 : K.add b' (K.neg a) = K.neg (K.mul x (K.add b' a))) : a' = b' := by
  have e1 := lin_form K a a' x s1
  have e2 := lin_form K a b' x s2
  have d : K.mul (K.add K.one x) (K.add a' (K.neg b')) = K.zero := by
    have : K.mul (K.add K.one x) (K.add a' (K.neg b')) = K.add (K.mul (K.add K.one x) a')
        (K.neg (K.mul (K.add K.one x) b')) := by lib_ring
    rw [this, e1, e2]; lib_ring
  cases O.noZD _ _ d with
  | inl h => exact absurd h (ne_of_one_add K O h10 x hx)
  | inr h =>
    have : a' = K.add (K.add a' (K.neg b')) b' := by lib_ring
    rw [this, h]; lib_ring

theorem lin_damp (h10 : K.one ≠ K.zero) (a a' x : R) (hx : O.nn x)
    (step : K.add a' (K.neg a) = K.neg (K.mul x (K.add a' a))) :
    Le K O.toCone (K.mul a' a') (K.mul a a) := by
  have e := lin_form K a a' x step
  -- (1+x)² (a² − a'²) = ((1+x)² − (1−x)²) a² = 4x a² ≥ 0
  have key : K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.add (K.mul a a) (K.neg (K.mul a' a')))
      = K.mul (K.add (K.add x x) (K.add x x)) (K.mul a a) := by
    have : K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul a' a')
        = K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul a a) := by
      rw [show K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul a' a')
          = K.mul (K.mul (K.add K.one x) a') (K.mul (K.add K.one x) a') by lib_ring, e]; lib_ring
    rw [show K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.add (K.mul a a) (K.neg (K.mul a' a')))
        = K.add (K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul a a))
          (K.neg (K.mul (K.mul (K.add K.one x) (K.add K.one x)) (K.mul a' a'))) by lib_ring, this]
    lib_ring
  -- so D = a² − a'² satisfies (1+x)²·D ≥ 0 with (1+x)² > 0, hence D ≥ 0
  have hR : O.nn (K.mul (K.add (K.add x x) (K.add x x)) (K.mul a a)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_add _ _ hx hx) (O.nn_add _ _ hx hx)) (O.nn_sq a)
  generalize hD : K.add (K.mul a a) (K.neg (K.mul a' a')) = D at key
  have hD' : O.nn D := by
    cases O.total K.zero D with
    | inl l => cases l with
      | intro d hd => rw [← hd.2, K.zero_add]; exact hd.1
    | inr l => cases l with
      | intro d hd =>
        -- D + d = 0, d ≥ 0, and (1+x)²·D ≥ 0 ⇒ (1+x)²·d ≤ 0 ⇒ (1+x)²·d = 0 ⇒ d = 0 ⇒ D = 0
        have dD : D = K.neg d := by
          have : D = K.add (K.add D d) (K.neg d) := by lib_ring
          rw [this, hd.2]; lib_ring
        have q0 : O.nn (K.neg (K.mul (K.mul (K.add K.one x) (K.add K.one x)) d)) := by
          rw [show K.neg (K.mul (K.mul (K.add K.one x) (K.add K.one x)) d)
              = K.mul (K.mul (K.add K.one x) (K.add K.one x)) D by rw [dD]; lib_ring, key]; exact hR
        have q1 : O.nn (K.mul (K.mul (K.add K.one x) (K.add K.one x)) d) := O.nn_mul _ _ (O.nn_sq _) hd.1
        have z : K.mul (K.mul (K.add K.one x) (K.add K.one x)) d = K.zero :=
          O.antisym _ _ ⟨_, q0, by lib_ring⟩ ⟨_, q1, K.zero_add _⟩
        have d0 : d = K.zero := by
          cases O.noZD _ _ z with
          | inl h => exact absurd h (mul_ne K O _ _ (ne_of_one_add K O h10 x hx) (ne_of_one_add K O h10 x hx))
          | inr h => exact h
        rw [dD, d0]; show O.nn (K.neg K.zero)
        rw [show K.neg K.zero = K.zero by lib_ring]; exact O.nn_zero
  exact ⟨D, hD', by rw [← hD]; lib_ring⟩

end Gen

end StokesCN

#print axioms StokesCN.lin_form
#print axioms StokesCN.lin_unique
#print axioms StokesCN.lin_damp
