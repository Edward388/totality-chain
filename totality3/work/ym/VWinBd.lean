/-
  ym/VWinBd — T45, W-pos single-ball route (W2a): the fifth difference of h(d) = Z^(d²) at d = c is small,
      scale01    0 ≤ w ≤ 1, −M ≤ r ≤ M, 0 ≤ M  ⇒  −M ≤ w·r ≤ M
      win_bd     Z = 1 − x, 0 ≤ 75x ≤ 1, c²x ≤ 3  ⇒  |D5h Z c| ≤ 15500·x³ + (c·x)·(1500·x²)
  (D5h c = Z^(c²)·R5 (VD5Split), R5 = R5u(1 − b, 1 − x) with b = 1 − Z^(2c) ≤ 2cx (BernSub), VR5Bd.r5_bd with s = c·x).
  Lean 4 core only, no axioms.
-/
import ym.VR5Bd
import ym.VQChunk
import ym.BernSub
import ym.PHead
import ym.R2aAbs

namespace VWinBd

open DetChain LibRing SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

theorem scale01 (w r M : R) (hw0 : O.le K.zero w) (hw1 : O.le w K.one) (hM : O.le K.zero M)
    (hl : O.le (K.neg M) r) (hu : O.le r M) : O.le (K.neg M) (K.mul w r) ∧ O.le (K.mul w r) M := by
  -- w·M ≤ M
  have wM : O.le (K.mul w M) M := by
    have t := O.mul_le_mul_right _ _ _ hw1 hM
    rw [show K.mul K.one M = M by lib_ring] at t
    exact t
  refine ⟨?_, ?_⟩
  · have t := O.mul_le_mul_right _ _ _ hl hw0
    rw [K.mul_comm (K.neg M) w, K.mul_comm r w] at t
    have e : K.mul w (K.neg M) = K.neg (K.mul w M) := by lib_ring
    rw [e] at t
    exact O.le_trans _ _ _ (R2aAbs.negle K O _ _ wM) t
  · have t := O.mul_le_mul_right _ _ _ hu hw0
    rw [K.mul_comm r w, K.mul_comm M w] at t
    exact O.le_trans _ _ _ t wM

theorem x_le1 (h1 : O.le K.zero K.one) (x : R) (hx : O.le K.zero x)
    (b1 : O.le (K.mul (cN K 75) x) (K.mul (cN K (0 + (0 + 1))) K.one)) : O.le x K.one := by
  have t := O.add_le_add _ _ _ _ (O.le_refl x) (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 74) hx)
  have e1 : K.add x (K.mul (cN K 74) x) = K.mul (cN K 75) x := by
    unfold SU2Char.cN
    ring_z
  have e2 : K.add x K.zero = x := by lib_ring
  have e3 : K.mul (cN K (0 + (0 + 1))) K.one = K.one := by
    show K.mul (K.add K.one K.zero) K.one = K.one
    lib_ring
  rw [e1] at t
  rw [e2] at t
  rw [e3] at b1
  exact O.le_trans _ _ _ t b1

/-- **one backward window: |D5h (1 − x) c| ≤ 15500·x³ + (c·x)·(1500·x²)** -/
theorem win_bd (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (x : R) (c : Nat) (hx : O.le K.zero x)
    (b0 : O.le (K.mul (cN K 0) K.one) (K.mul (cN K 75) x)) (b1 : O.le (K.mul (cN K 75) x) (K.mul (cN K (0 + (0 + 1))) K.one))
    (ht : O.le (K.mul (cN K (c * c)) x) (cN K 3)) :
    O.le (K.neg (K.add (K.mul (cN K 15500) (pw K x 3)) (K.mul (K.mul (cN K c) x) (K.mul (cN K 1500) (pw K x 2)))))
        (VAlphaWin.D5h K (K.add K.one (K.neg x)) c)
      ∧ O.le (VAlphaWin.D5h K (K.add K.one (K.neg x)) c)
        (K.add (K.mul (cN K 15500) (pw K x 3)) (K.mul (K.mul (cN K c) x) (K.mul (cN K 1500) (pw K x 2)))) := by
  have hx1 := x_le1 K O h1 x hx b1
  -- Z = 1 − x in [0, 1]
  have hZ0 : O.le K.zero (K.add K.one (K.neg x)) := by
    have t := O.add_le_add _ _ _ _ hx1 (O.le_refl (K.neg x))
    rw [show K.add x (K.neg x) = K.zero by lib_ring] at t
    exact t
  have hZ1 : O.le (K.add K.one (K.neg x)) K.one := by
    have t := O.add_le_add _ _ _ _ (O.le_refl K.one) (R2aAbs.negnp K O x hx)
    rw [show K.add K.one K.zero = K.one by lib_ring] at t
    exact t
  generalize hZ : K.add K.one (K.neg x) = Z at hZ0 hZ1 ⊢
  rw [VD5Split.d5_split K Z c, VR5Id.R5_eq K Z c]
  -- u = Z^(2c) ≤ 1
  have hu1 : O.le (pw K Z (2 * c)) K.one := by
    have t := VQChunk.pw_dec K O h1 Z hZ0 hZ1 0 (2 * c)
    rw [Nat.zero_add] at t
    exact t
  have hb0 : O.le K.zero (K.add K.one (K.neg (pw K Z (2 * c)))) := by
    have t := O.add_le_add _ _ _ _ hu1 (O.le_refl (K.neg (pw K Z (2 * c))))
    rw [show K.add (pw K Z (2 * c)) (K.neg (pw K Z (2 * c))) = K.zero by lib_ring] at t
    exact t
  -- b = 1 − u ≤ 2·(c·x)
  have hb : O.le (K.add K.one (K.neg (pw K Z (2 * c)))) (K.mul (cN K 2) (K.mul (cN K c) x)) := by
    have t := BernSub.one_sub_pw K O Z hZ0 hZ1 (2 * c)
    rw [← PHead.pw_pwR K Z (2 * c), SU2CharExp.cN_mul K 2 c] at t
    have e : K.add K.one (K.neg Z) = x := by rw [← hZ]; lib_ring
    rw [e] at t
    exact O.le_trans _ _ _ t (R2aAbs.leq K O _ _ (by lib_ring))
  -- s = c·x : s·s ≤ 3x
  have hs : O.le (K.mul (K.mul (cN K c) x) (K.mul (cN K c) x)) (K.mul (cN K 3) x) := by
    have t := O.mul_le_mul_right _ _ _ ht hx
    rw [SU2CharExp.cN_mul K c c] at t
    exact O.le_trans _ _ _ (R2aAbs.leq K O _ _ (by lib_ring)) t
  have hs0 : O.le K.zero (K.mul (cN K c) x) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 c) hx
  have r := VR5Bd.r5_bd K O h1 h10 (K.add K.one (K.neg (pw K Z (2 * c)))) (K.mul (cN K c) x) x hb0 hb hs hs0 hx b0 b1
  have eu : K.add K.one (K.neg (K.add K.one (K.neg (pw K Z (2 * c))))) = pw K Z (2 * c) := by lib_ring
  rw [eu, hZ] at r
  have hM : O.le K.zero (K.add (K.mul (cN K 15500) (pw K x 3)) (K.mul (K.mul (cN K c) x) (K.mul (cN K 1500) (pw K x 2)))) := by
    have t := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 15500) (PolyBox.pw_nn K O h1 x hx 3))
      (O.mul_nonneg _ _ hs0 (O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 1500) (PolyBox.pw_nn K O h1 x hx 2)))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at t
    exact t
  exact scale01 K O _ _ _ (PolyBox.pw_nn K O h1 Z hZ0 (c * c))
    (by have t := VQChunk.pw_dec K O h1 Z hZ0 hZ1 0 (c * c); rw [Nat.zero_add] at t; exact t) hM r.1 r.2

end VWinBd

#print axioms VWinBd.scale01
#print axioms VWinBd.x_le1
#print axioms VWinBd.win_bd
