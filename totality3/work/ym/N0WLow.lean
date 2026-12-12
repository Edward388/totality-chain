/-
  ym/N0WLow — T45, G78m 6f-A′-1d (band step R1): closed-form lower bounds for the slack sum W of GaussVar2.
    wl_nn     0 ≤ wl x M
    W_mono    W x N ≤ W x (N + n)
    W_nn      0 ≤ W x N
    wl_low    (M+1)(1 − x²)(1 − x)² (1 − (M² + 2M)(1 − x)) oddSq M ≤ wl x M
    W_ge_wl   wl x M ≤ W x N  for M < N
  Lean 4 core only, no axioms.
-/
import ym.GaussVar2

namespace N0WLow

open YMChain LinkIntegral SU2Char GaussVar2

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem wl_nn (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (M : Nat) :
    O.le K.zero (wl K x M) := by
  have q := ThetaBound3.sq_unit K O x hx0 hx1
  have u := AltSum.le_sub K O _ _ hx1
  exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (O.mul_nonneg _ _ (AltSum.le_sub K O _ _ q.2)
    (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O x hx0 h1 _) (O.mul_nonneg _ _ (O.mul_nonneg _ _ u u)
      (O.mul_nonneg _ _ (ThetaDup5.pw_nn K O x hx0 h1 _) (oddSq_nn K O h1 M)))))

theorem W_mono (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (N : Nat) :
    ∀ n, O.le (W K x N) (W K x (N + n))
  | 0 => O.le_refl _
  | n + 1 => by
    have ih := W_mono h1 x hx0 hx1 N n
    have := O.add_le_add _ _ _ _ ih (wl_nn K O h1 x hx0 hx1 (N + n))
    rw [show K.add (W K x N) K.zero = W K x N by lib_ring] at this
    exact this

theorem W_nn (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) : ∀ M, O.le K.zero (W K x M)
  | 0 => O.le_refl _
  | M + 1 => by
    have := O.add_le_add _ _ _ _ (W_nn h1 x hx0 hx1 M) (wl_nn K O h1 x hx0 hx1 M)
    rw [K.zero_add] at this
    exact this

theorem W_ge_wl (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (M n : Nat) :
    O.le (wl K x M) (W K x (M + 1 + n)) := by
  apply O.le_trans _ _ _ _ (W_mono K O h1 x hx0 hx1 (M + 1) n)
  have := O.add_le_add _ _ _ _ (W_nn K O h1 x hx0 hx1 M) (O.le_refl (wl K x M))
  rw [K.zero_add] at this
  exact this

/-- **Bernoulli lower bound for one slack term** -/
theorem wl_low (h1 : O.le K.zero K.one) (x : R) (hx0 : O.le K.zero x) (hx1 : O.le x K.one) (M : Nat) :
    O.le (K.mul (cN K (M + 1)) (K.mul (K.add K.one (K.neg (K.mul x x)))
        (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))
          (K.mul (K.add K.one (K.neg (K.mul (cN K (M * M + 2 * M)) (K.add K.one (K.neg x))))) (oddSq K M)))))
      (wl K x M) := by
  have q := ThetaBound3.sq_unit K O x hx0 hx1
  have u := AltSum.le_sub K O _ _ hx1
  have b := ThetaLow.bern K O h1 x hx0 hx1 (M * M + 2 * M)
  rw [GKS.pwR_add K x (M * M) (2 * M)] at b
  have b2 := O.mul_le_mul_right _ _ _ b (oddSq_nn K O h1 M)
  have b3 := O.mul_le_mul_right _ _ _ b2 (O.mul_nonneg _ _ u u)
  have b4 := O.mul_le_mul_right _ _ _ b3 (AltSum.le_sub K O _ _ q.2)
  have b5 := O.mul_le_mul_right _ _ _ b4 (SU2CharExp.cN_nn K O h1 (M + 1))
  have eL : K.mul (K.mul (K.mul (K.mul (K.add K.one (K.neg (K.mul (cN K (M * M + 2 * M)) (K.add K.one (K.neg x))))) (oddSq K M))
        (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))) (K.add K.one (K.neg (K.mul x x)))) (cN K (M + 1))
      = K.mul (cN K (M + 1)) (K.mul (K.add K.one (K.neg (K.mul x x)))
        (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))
          (K.mul (K.add K.one (K.neg (K.mul (cN K (M * M + 2 * M)) (K.add K.one (K.neg x))))) (oddSq K M)))) := by
    generalize K.add K.one (K.neg (K.mul (cN K (M * M + 2 * M)) (K.add K.one (K.neg x)))) = B
    generalize oddSq K M = o
    generalize cN K (M + 1) = c
    lib_ring
  have eR : K.mul (K.mul (K.mul (K.mul (K.mul (pwR K x (M * M)) (pwR K x (2 * M))) (oddSq K M))
        (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x)))) (K.add K.one (K.neg (K.mul x x)))) (cN K (M + 1))
      = wl K x M := by
    show _ = K.mul (cN K (M + 1)) (K.mul (K.add K.one (K.neg (K.mul x x)))
      (K.mul (pwR K x (M * M)) (K.mul (K.mul (K.add K.one (K.neg x)) (K.add K.one (K.neg x))) (K.mul (pwR K x (2 * M)) (oddSq K M)))))
    generalize pwR K x (M * M) = p
    generalize pwR K x (2 * M) = p2
    generalize oddSq K M = o
    generalize cN K (M + 1) = c
    lib_ring
  rw [eL, eR] at b5
  exact b5

end N0WLow

#print axioms N0WLow.wl_nn
#print axioms N0WLow.W_mono
#print axioms N0WLow.W_nn
#print axioms N0WLow.W_ge_wl
#print axioms N0WLow.wl_low
