/-
  ym/WkCount — T45C-CL1-wk-MK corollary: a sequence that grows by at least b' t_n t_{n+1} per step leaves any
  bounded region in at most 1/(b' t_0) steps.  Division-free form of 1/t_{n+1} ≤ 1/t_n − b':
      step   t_n + b' t_n t_{n+1} ≤ t_{n+1}
      ⇒      t_0 + n b' t_0 t_n ≤ t_n                        (inv_count)
      ⇒      n b' t_0 ≤ 1                                    (count_le)
  and the step form follows from the one-loop increase t' ≥ t + b t² when t ≤ t₁ and b'(1 + b t₁) ≤ b (step_of_sq).
  With t_0 = t(β) ≈ 2/β this is the step count N(β) ≤ (1 + b t₁)/(b t_0) to leave the small-t region.
    add_cancel   a + c ≤ b + c ⇒ a ≤ b
    inv_count    the invariant above
    count_le     the step count
    nn_of_le, le_of_nn  a ≤ b iff 0 ≤ b − a
    step_of_sq   the step form from the quadratic increase
  Lean 4 core only, no axioms.
-/
import ym.B2Box
import ym.GaussMom

namespace WkCount

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem add_cancel (a b c : R) (h : O.le (K.add a c) (K.add b c)) : O.le a b := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg c))
  have e1 : K.add (K.add a c) (K.neg c) = a := by rw [K.add_assoc, K.add_neg, DetChain.add_zero']
  have e2 : K.add (K.add b c) (K.neg c) = b := by rw [K.add_assoc, K.add_neg, DetChain.add_zero']
  rw [e1, e2] at s; exact s

/-- **the invariant** t_0 + n b' t_0 t_n ≤ t_n -/
theorem inv_count (h1 : O.le K.zero K.one) (b' : R) (hb : O.le K.zero b') (t : Nat → R)
    (hpos : ∀ n, O.le K.zero (t n) ∧ t n ≠ K.zero)
    (hstep : ∀ n, O.le (K.add (t n) (K.mul b' (K.mul (t n) (t (n + 1))))) (t (n + 1))) :
    ∀ n, O.le (K.add (t 0) (K.mul (cN K n) (K.mul b' (K.mul (t 0) (t n))))) (t n)
  | 0 => by
    show O.le (K.add (t 0) (K.mul K.zero _)) (t 0)
    have e : K.add (t 0) (K.mul K.zero (K.mul b' (K.mul (t 0) (t 0)))) = t 0 := by lib_ring
    rw [e]; exact O.le_refl _
  | n + 1 => by
    have H := inv_count h1 b' hb t hpos hstep n
    have S := hstep n
    -- multiply H by t_{n+1} ≥ 0 and S by t_0 ≥ 0, add
    have H1 := O.mul_le_mul_right _ _ _ H (hpos (n + 1)).1
    have S1 := O.mul_le_mul_right _ _ _ S (hpos 0).1
    have A := O.add_le_add _ _ _ _ H1 S1
    -- cancel t_0 t_{n+1} and factor t_n
    have e1 : K.add (K.mul (K.add (t 0) (K.mul (cN K n) (K.mul b' (K.mul (t 0) (t n))))) (t (n + 1)))
        (K.mul (K.add (t n) (K.mul b' (K.mul (t n) (t (n + 1))))) (t 0)) =
        K.add (K.mul (K.add (t 0) (K.mul (cN K (n + 1)) (K.mul b' (K.mul (t 0) (t (n + 1)))))) (t n))
          (K.mul (t 0) (t (n + 1))) := by
      rw [cN_add K n 1, SU2CharExp.cN_one]; lib_ring
    have e2 : K.add (K.mul (t n) (t (n + 1))) (K.mul (t (n + 1)) (t 0)) =
        K.add (K.mul (t (n + 1)) (t n)) (K.mul (t 0) (t (n + 1))) := by lib_ring
    rw [e1, e2] at A
    have B := add_cancel K O _ _ _ A
    exact O.pos_cancel _ _ (t n) (hpos n).1 (hpos n).2 B

/-- **step count**: n b' t_0 ≤ 1 -/
theorem count_le (h1 : O.le K.zero K.one) (b' : R) (hb : O.le K.zero b') (t : Nat → R)
    (hpos : ∀ n, O.le K.zero (t n) ∧ t n ≠ K.zero)
    (hstep : ∀ n, O.le (K.add (t n) (K.mul b' (K.mul (t n) (t (n + 1))))) (t (n + 1))) (n : Nat) :
    O.le (K.mul (cN K n) (K.mul b' (t 0))) K.one := by
  have H := inv_count K O h1 b' hb t hpos hstep n
  have z : O.le (K.add K.zero (K.mul (cN K n) (K.mul b' (K.mul (t 0) (t n))))) (t n) := by
    have s := O.add_le_add _ _ _ _ (hpos 0).1 (O.le_refl (K.mul (cN K n) (K.mul b' (K.mul (t 0) (t n)))))
    exact O.le_trans _ _ _ s H
  rw [K.zero_add] at z
  apply O.pos_cancel _ _ (t n) (hpos n).1 (hpos n).2
  have e : K.mul (K.mul (cN K n) (K.mul b' (t 0))) (t n) = K.mul (cN K n) (K.mul b' (K.mul (t 0) (t n))) := by
    lib_ring
  rw [e, K.one_mul]; exact z

theorem nn_of_le (a b : R) (h : O.le a b) : O.le K.zero (K.add b (K.neg a)) := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl (K.neg a))
  rw [K.add_neg] at s; exact s

theorem le_of_nn (a b : R) (h : O.le K.zero (K.add b (K.neg a))) : O.le a b := by
  have s := O.add_le_add _ _ _ _ h (O.le_refl a)
  have e : K.add (K.add b (K.neg a)) a = b := by lib_ring
  rw [K.zero_add, e] at s; exact s

/-- **the step form from the quadratic increase**:
  x' − x − b' x x' = (x' − x − b x²)(1 − b' x) + x² (b − b'(1 + b x)) -/
theorem step_of_sq (b b' t1 x x' : R) (hb0 : O.le K.zero b) (hb' : O.le K.zero b')
    (hx : O.le K.zero x) (hxt : O.le x t1) (hbb : O.le (K.mul b' (K.add K.one (K.mul b t1))) b)
    (hsmall : O.le (K.mul b' x) K.one)
    (hinc : O.le (K.add x (K.mul b (K.mul x x))) x') :
    O.le (K.add x (K.mul b' (K.mul x x'))) x' := by
  have D1 := nn_of_le K O _ _ hinc
  have D2 := nn_of_le K O _ _ hsmall
  have m1 : O.le (K.mul b x) (K.mul b t1) := by
    have := O.mul_le_mul_right _ _ _ hxt hb0; rw [K.mul_comm x, K.mul_comm t1] at this; exact this
  have m2 : O.le (K.add K.one (K.mul b x)) (K.add K.one (K.mul b t1)) := O.add_le_add _ _ _ _ (O.le_refl _) m1
  have m3 : O.le (K.mul b' (K.add K.one (K.mul b x))) (K.mul b' (K.add K.one (K.mul b t1))) := by
    have := O.mul_le_mul_right _ _ _ m2 hb'
    rw [K.mul_comm _ b', K.mul_comm _ b'] at this; exact this
  have D3 := nn_of_le K O _ _ (O.le_trans _ _ _ m3 hbb)
  have P := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ D1 D2) (O.mul_nonneg _ _ (O.mul_nonneg _ _ hx hx) D3)
  rw [K.zero_add] at P
  apply le_of_nn K O
  have e : K.add (K.mul (K.add x' (K.neg (K.add x (K.mul b (K.mul x x))))) (K.add K.one (K.neg (K.mul b' x))))
      (K.mul (K.mul x x) (K.add b (K.neg (K.mul b' (K.add K.one (K.mul b x)))))) =
      K.add x' (K.neg (K.add x (K.mul b' (K.mul x x')))) := by lib_ring
  rw [e] at P; exact P

end WkCount

#print axioms WkCount.add_cancel
#print axioms WkCount.inv_count
#print axioms WkCount.count_le
#print axioms WkCount.nn_of_le
#print axioms WkCount.le_of_nn
#print axioms WkCount.step_of_sq
