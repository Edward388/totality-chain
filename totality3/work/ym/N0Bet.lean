/-
  ym/N0Bet — T45, G78m 6f-A′-1d: upper bounds for the box-error quantities of core2P.
    th3_le    0 ≤ y ≤ 1  ⇒  ϑ₃⁽ᴺ⁾(y) ≤ 2N + 1
    bet_le    B(y), B(y²), B(y⁴) ≤ b₀ and ϑ₃⁽ᴺ⁾(y²), ϑ₃⁽ᴺ⁾(y⁴) ≤ T  ⇒  bet y ≤ ((1 + b₀)² + b₀T²)² + b₀T⁶
  Lean 4 core only, no axioms.
-/
import ym.N0Core

namespace N0Bet

open YMChain LinkIntegral SU2Char ThetaBound3

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem th3_le (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) : ∀ N,
    O.le (th3 K y N) (cN K (2 * N + 1))
  | 0 => by
    show O.le (pwR K y (0 * 0)) (K.add K.one K.zero)
    rw [show K.add K.one K.zero = K.one by lib_ring]
    exact HeatClass.pw_le_one K O y hy0 hy1 _
  | N + 1 => by
    have ih := th3_le h1 y hy0 hy1 N
    have p := HeatClass.pw_le_one K O y hy0 hy1 ((N + 1) * (N + 1))
    have t := O.mul_le_mul_right _ _ _ p (ThetaDup5.two_nn K O h1)
    have s := O.add_le_add _ _ _ _ ih t
    show O.le (K.add (th3 K y N) (K.mul (AltDiff.two K) (pwR K y ((N + 1) * (N + 1))))) _
    rw [K.mul_comm (AltDiff.two K)]
    apply O.le_trans _ _ _ s
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by lib_nat]
    exact N0Close.le_eq K O _ _ (by
      show K.add (cN K (2 * N + 1)) (K.mul K.one (K.add K.one K.one)) = K.add K.one (K.add K.one (cN K (2 * N + 1)))
      generalize cN K (2 * N + 1) = c
      lib_ring)

theorem bet_le (y b0 T : R) (N : Nat) (hb0 : O.le K.zero b0)
    (hB : O.le K.zero (bx K y N)) (hB2 : O.le K.zero (bx K (K.mul y y) N)) (hB4 : O.le K.zero (bx K (K.mul (K.mul y y) (K.mul y y)) N))
    (hA2 : O.le K.zero (th3 K (K.mul y y) N)) (hA4 : O.le K.zero (th3 K (K.mul (K.mul y y) (K.mul y y)) N))
    (uB : O.le (bx K y N) b0) (uB2 : O.le (bx K (K.mul y y) N) b0) (uB4 : O.le (bx K (K.mul (K.mul y y) (K.mul y y)) N) b0)
    (uA2 : O.le (th3 K (K.mul y y) N) T) (uA4 : O.le (th3 K (K.mul (K.mul y y) (K.mul y y)) N) T) (h1 : O.le K.zero K.one) :
    O.le (N0Inst.bet K y N)
      (K.add (K.mul (K.add (K.mul (K.add K.one b0) (K.add K.one b0)) (K.mul b0 (K.mul T T)))
                    (K.add (K.mul (K.add K.one b0) (K.add K.one b0)) (K.mul b0 (K.mul T T))))
        (K.mul b0 (K.mul (K.mul T (K.mul T T)) (K.mul T (K.mul T T))))) := by
  have m := N0Core.mul_le2 K O
  have n1B4 := N0Close.nn_add K O _ _ h1 hB4
  have l1 := N0Close.nn_add K O _ _ h1 hb0
  have u1 : O.le (K.add K.one (bx K (K.mul (K.mul y y) (K.mul y y)) N)) (K.add K.one b0) := O.add_le_add _ _ _ _ (O.le_refl _) uB4
  have q1 := m _ _ _ _ n1B4 n1B4 u1 u1
  have a44 := m _ _ _ _ hA4 hA4 uA4 uA4
  have q2 := m _ _ _ _ hB2 (O.mul_nonneg _ _ hA4 hA4) uB2 a44
  have Pn := N0Close.nn_add K O _ _ (O.mul_nonneg _ _ n1B4 n1B4) (O.mul_nonneg _ _ hB2 (O.mul_nonneg _ _ hA4 hA4))
  have Pu := O.add_le_add _ _ _ _ q1 q2
  have PP := m _ _ _ _ Pn Pn Pu Pu
  have hC := O.mul_nonneg _ _ hA2 (O.mul_nonneg _ _ hA4 hA4)
  have Cu := m _ _ _ _ hA2 (O.mul_nonneg _ _ hA4 hA4) uA2 a44
  have CC := m _ _ _ _ hC hC Cu Cu
  have BC := m _ _ _ _ hB (O.mul_nonneg _ _ hC hC) uB CC
  exact O.add_le_add _ _ _ _ PP BC

end N0Bet

#print axioms N0Bet.th3_le
#print axioms N0Bet.bet_le
