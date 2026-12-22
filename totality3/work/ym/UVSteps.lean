/-
  ym/UVSteps — T45 / T45C, step CL5 (UV5): two-sided control of the number of block steps.
  With s_k = 1/t_k (given as data with s_k t_k = 1, so no division is needed):
    inv_step    t_k + κ t_k t_{k+1} ≤ t_{k+1}  <=>  s_k − s_{k+1} ≥ κ;   t_{k+1} ≤ t_k + κ' t_k t_{k+1}  <=>  s_k − s_{k+1} ≤ κ'
    inv_sum     n κ ≤ s_0 − s_n ≤ n κ'
    lower_form  t_{k+1} ≥ t_k + c t_k² and t_{k+1} ≤ d t_k (d > 0) give t_{k+1} ≥ t_k + (c/d)·t_k t_{k+1}
  So if every step changes 1/t by an amount between κ and κ', the number of steps from s_0 to a level s_n is between
  (s_0 − s_n)/κ' and (s_0 − s_n)/κ: the physical length 2^{N(β)} is fixed up to a bounded factor (one loop: s_0 = β·const).
  Lean 4 core only, no axioms.
-/
import ym.UVRec

namespace UVSteps

open YMChain QBinom UVRec

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- one step in the variable s = 1/t, lower side -/
theorem inv_lo (κ t t' s s' : R) (hs : K.mul s t = K.one) (hs' : K.mul s' t' = K.one) (hs0 : O.le K.zero s)
    (hs0' : O.le K.zero s') (h : O.le (K.add t (K.mul κ (K.mul t t'))) t') : O.le κ (K.add s (K.neg s')) := by
  have a := O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ hs0 hs0')
  have e1 : K.mul (K.add t (K.mul κ (K.mul t t'))) (K.mul s s') = K.add (K.mul (K.mul s t) s') (K.mul κ (K.mul (K.mul s t) (K.mul s' t'))) := by
    lib_ring
  have e2 : K.mul t' (K.mul s s') = K.mul s (K.mul s' t') := by lib_ring
  rw [e1, e2, hs, hs'] at a
  exact of_cert K O _ _ _ (to_sub K O _ _ a) (by lib_ring)

/-- one step in the variable s = 1/t, upper side -/
theorem inv_hi (κ t t' s s' : R) (hs : K.mul s t = K.one) (hs' : K.mul s' t' = K.one) (hs0 : O.le K.zero s)
    (hs0' : O.le K.zero s') (h : O.le t' (K.add t (K.mul κ (K.mul t t')))) : O.le (K.add s (K.neg s')) κ := by
  have a := O.mul_le_mul_right _ _ _ h (O.mul_nonneg _ _ hs0 hs0')
  have e1 : K.mul (K.add t (K.mul κ (K.mul t t'))) (K.mul s s') = K.add (K.mul (K.mul s t) s') (K.mul κ (K.mul (K.mul s t) (K.mul s' t'))) := by
    lib_ring
  have e2 : K.mul t' (K.mul s s') = K.mul s (K.mul s' t') := by lib_ring
  rw [e1, e2, hs, hs'] at a
  exact of_cert K O _ _ _ (to_sub K O _ _ a) (by lib_ring)

/-- **n κ ≤ s_0 − s_n ≤ n κ'** -/
theorem inv_sum (κ κ' : R) (s : Nat → R) : ∀ n, (∀ k, k < n → O.le κ (K.add (s k) (K.neg (s (k + 1)))) ∧
    O.le (K.add (s k) (K.neg (s (k + 1)))) κ') →
    O.le (sumN K (fun _ => κ) n) (K.add (s 0) (K.neg (s n))) ∧ O.le (K.add (s 0) (K.neg (s n))) (sumN K (fun _ => κ') n)
  | 0, _ => by
    have e : K.add (s 0) (K.neg (s 0)) = K.zero := by lib_ring
    rw [e]
    exact ⟨O.le_refl _, O.le_refl _⟩
  | n + 1, h => by
    have ih := inv_sum κ κ' s n (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have st := h n (Nat.lt_succ_self n)
    have e : K.add (s 0) (K.neg (s (n + 1))) = K.add (K.add (s 0) (K.neg (s n))) (K.add (s n) (K.neg (s (n + 1)))) := by lib_ring
    rw [e]
    exact ⟨O.add_le_add _ _ _ _ ih.1 st.1, O.add_le_add _ _ _ _ ih.2 st.2⟩

/-- **the quadratic lower step in the product form**: t' ≥ t + c t², t' ≤ d t with c = κ d give t' ≥ t + κ t t' -/
theorem lower_form (κ d t t' : R) (hκ : O.le K.zero κ) (ht : O.le K.zero t)
    (h : O.le (K.add t (K.mul (K.mul κ d) (K.mul t t))) t') (hd : O.le t' (K.mul d t)) :
    O.le (K.add t (K.mul κ (K.mul t t'))) t' := by
  have a := O.mul_le_mul_right _ _ _ hd (O.mul_nonneg _ _ hκ ht)
  exact of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ h) (to_sub K O _ _ a)) (by lib_ring)

end UVSteps

#print axioms UVSteps.inv_lo
#print axioms UVSteps.inv_hi
#print axioms UVSteps.inv_sum
#print axioms UVSteps.lower_form
