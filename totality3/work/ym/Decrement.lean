/-
  ym/Decrement — T45, cycle 107 (B1 form of R7e): a quadratic decrement of the coupling gives algebraic decay.

  The measured MK data (R7e, NUMERIC_R7NORM) show a per-step factor 1 − c x for the radius x: x_{k+1} ≤ x_k − c x_k².
  In any ordered ring, with 0 ≤ c x_k ≤ 1:
    key_ineq     t ≤ A, 0 ≤ B ≤ 1, 0 ≤ A  ⇒  t + A B ≤ A + B t + B (B A)
    quad_decay   x_k (1 + k c x_0) ≤ x_0 for every k
  i.e. 1/x_k ≥ 1/x_0 + c k: a uniform decrement of the inverse coupling per block step — exactly hypothesis (H_dec) of
  BridgeLogic in the variable 1/x. So R7e's shape (no uniform contraction, factor → 1) is still enough for the bridge if
  the quadratic decrement holds for the real block-spin map; that inequality is the remaining lemma (B1-gap).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.SpecGap

namespace Decrement

open YMChain LinkIntegral Signed Indep Geom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem add_cancel_r (a b c : R) (h : O.le (K.add a c) (K.add b c)) : O.le a b := by
  have := O.add_le_add _ _ _ _ h (O.le_refl (K.neg c))
  rw [K.add_assoc, K.add_assoc, K.add_neg, DetChain.add_zero', DetChain.add_zero'] at this
  exact this

/-- `t + A B ≤ A + B t + B (B A)` for `t ≤ A`, `0 ≤ B ≤ 1`, `0 ≤ A`. -/
theorem key_ineq (A B t : R) (hB0 : O.le K.zero B) (hB1 : O.le B K.one) (ht : O.le t A) (hA : O.le K.zero A) :
    O.le (K.add t (K.mul A B)) (K.add (K.add A (K.mul B t)) (K.mul B (K.mul B A))) := by
  have h1B : O.le K.zero (K.add K.one (K.neg B)) := by
    have := O.add_le_add _ _ _ _ hB1 (O.le_refl (K.neg B)); rw [K.add_neg] at this; exact this
  have m := O.mul_le_mul_right _ _ _ ht h1B
  -- t(1 − B) + (B t + A B) ≤ A(1 − B) + (B t + A B)
  have s := O.add_le_add _ _ _ _ m (O.le_refl (K.add (K.mul B t) (K.mul A B)))
  have eL : K.add (K.mul t (K.add K.one (K.neg B))) (K.add (K.mul B t) (K.mul A B)) = K.add t (K.mul A B) := by
    rw [K.distrib, K.mul_comm t K.one, K.one_mul, ← K.add_assoc, K.add_assoc t, mul_neg_r', K.mul_comm t B,
      K.add_comm (K.neg (K.mul B t)), K.add_neg, DetChain.add_zero']
  have eR : K.add (K.mul A (K.add K.one (K.neg B))) (K.add (K.mul B t) (K.mul A B)) = K.add A (K.mul B t) := by
    rw [K.distrib, K.mul_comm A K.one, K.one_mul, K.add_comm (K.mul B t) (K.mul A B), ← K.add_assoc,
      K.add_assoc A, mul_neg_r', K.add_comm (K.neg (K.mul A B)), K.add_neg, DetChain.add_zero']
  rw [eL, eR] at s
  have nn : O.le K.zero (K.mul B (K.mul B A)) := O.mul_nonneg _ _ hB0 (O.mul_nonneg _ _ hB0 hA)
  have := O.add_le_add _ _ _ _ s nn
  rw [DetChain.add_zero'] at this
  exact this
where
  mul_neg_r' (x y : R) : K.mul x (K.neg y) = K.neg (K.mul x y) := by
    rw [K.mul_comm, neg_mul' K, K.mul_comm]

def D (c x0 : R) (k : Nat) : R := K.add K.one (K.mul (natR K k) (K.mul c x0))

/-- **Quadratic decrement ⇒ 1/x_k ≥ 1/x_0 + c k.** -/
theorem quad_decay (h1 : O.le K.zero K.one) (x : Nat → R) (c : R) (hc : O.le K.zero c)
    (hx : ∀ k, O.le K.zero (x k)) (hcx : ∀ k, O.le (K.mul c (x k)) K.one)
    (hstep : ∀ k, O.le (K.add (x (k + 1)) (K.mul c (K.mul (x k) (x k)))) (x k)) :
    ∀ k, O.le (K.mul (x k) (D K c (x 0) k)) (x 0)
  | 0 => by
    show O.le (K.mul (x 0) (K.add K.one (K.mul K.zero (K.mul c (x 0))))) (x 0)
    rw [K.mul_comm K.zero, DetChain.mul_zero, DetChain.add_zero', K.mul_comm, K.one_mul]
    exact O.le_refl _
  | k + 1 => by
    have ih := quad_decay h1 x c hc hx hcx hstep k
    let A := x 0
    let B := K.mul c (x k)
    let t := K.mul (x k) (D K c (x 0) k)
    have hD : D K c (x 0) (k + 1) = K.add (D K c (x 0) k) (K.mul c (x 0)) := by
      show K.add K.one (K.mul (K.add (natR K k) K.one) (K.mul c (x 0))) = K.add (K.add K.one _) _
      rw [DetChain.right_distrib, K.one_mul, K.add_assoc]
    have hD0 : O.le K.zero (D K c (x 0) (k + 1)) := by
      have := O.add_le_add _ _ _ _ h1 (O.mul_nonneg _ _ (natR_nn K O h1 (k + 1)) (O.mul_nonneg _ _ hc (hx 0)))
      rw [K.zero_add] at this; exact this
    -- (x_{k+1} + c x_k²) D' ≤ x_k D'
    have m := O.mul_le_mul_right _ _ _ (hstep k) hD0
    rw [DetChain.right_distrib] at m
    -- x_k D' = t + A B,  c x_k² D' = B t + B (B A)
    have e1 : K.mul (x k) (D K c (x 0) (k + 1)) = K.add t (K.mul A B) := by
      show _ = K.add (K.mul (x k) (D K c (x 0) k)) (K.mul (x 0) (K.mul c (x k)))
      rw [hD, K.distrib]
      congr 1
      rw [K.mul_comm (x k), K.mul_assoc, K.mul_comm (x 0) (K.mul c (x k)), K.mul_assoc, K.mul_comm (x k) (x 0)]
    have e2 : K.mul (K.mul c (K.mul (x k) (x k))) (D K c (x 0) (k + 1))
        = K.add (K.mul B t) (K.mul B (K.mul B A)) := by
      show _ = K.add (K.mul (K.mul c (x k)) (K.mul (x k) (D K c (x 0) k)))
        (K.mul (K.mul c (x k)) (K.mul (K.mul c (x k)) (x 0)))
      rw [← K.mul_assoc c (x k) (x k), K.mul_assoc (K.mul c (x k)) (x k), e1]
      show K.mul (K.mul c (x k)) (K.add (K.mul (x k) (D K c (x 0) k)) (K.mul (x 0) (K.mul c (x k)))) = _
      rw [K.distrib, K.mul_comm (x 0) (K.mul c (x k))]
    rw [e1, e2] at m
    have kq := key_ineq K O A B t (O.mul_nonneg _ _ hc (hx k)) (hcx k) ih (hx 0)
    have c2 := O.le_trans _ _ _ m kq
    rw [K.add_assoc A] at c2
    exact add_cancel_r K O _ _ _ c2

end Decrement

#print axioms Decrement.key_ineq
#print axioms Decrement.quad_decay
