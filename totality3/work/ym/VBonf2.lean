/-
  ym/VBonf2 — T45, W-pos single-ball route (W1): the first two Bonferroni truncations of y^n in closed form
  (x = 1 − y, BonfK.Tr):
      tr0   Tr y n 0 = 1
      tr1   Tr y n 1 = 1 − n·x
      tr2   2·Tr y n 2 = 2 − 2n·x + (n² − n)·x²
      a_lo  0 ≤ y ≤ 1  ⇒  2n·x − (n² − n)·x² ≤ 2·(1 − y^n)          (BonfK.up_even, k = 1)
  Lean 4 core only, no axioms.
-/
import ym.BonfK

namespace VBonf2

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem cN_succ' (N : Nat) : cN K (N + 1) = K.add (cN K N) K.one := by
  unfold SU2Char.cN
  show K.add K.one _ = _
  lib_ring

theorem tr0 (y : R) : ∀ n, BonfK.Tr K y n 0 = K.one
  | 0 => rfl
  | _ + 1 => rfl

theorem tr1 (y : R) : ∀ n, BonfK.Tr K y n 1 = K.add K.one (K.neg (K.mul (cN K n) (K.add K.one (K.neg y))))
  | 0 => by
    show K.one = K.add K.one (K.neg (K.mul (cN K 0) (K.add K.one (K.neg y))))
    unfold SU2Char.cN
    show K.one = K.add K.one (K.neg (K.mul K.zero (K.add K.one (K.neg y))))
    lib_ring
  | n + 1 => by
    show K.add (BonfK.Tr K y n 1) (K.neg (K.mul (K.add K.one (K.neg y)) (BonfK.Tr K y n 0))) = _
    rw [tr1 y n, tr0 K y n, cN_succ' K n]
    generalize cN K n = c
    lib_ring

theorem tr2 (y : R) : ∀ n, K.mul (K.add K.one K.one) (BonfK.Tr K y n 2)
    = K.add (K.add (K.add K.one K.one) (K.neg (K.mul (K.add (cN K n) (cN K n)) (K.add K.one (K.neg y)))))
        (K.mul (K.add (K.mul (cN K n) (cN K n)) (K.neg (cN K n))) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))
  | 0 => by
    show K.mul (K.add K.one K.one) K.one = _
    unfold SU2Char.cN
    show _ = K.add (K.add (K.add K.one K.one) (K.neg (K.mul (K.add K.zero K.zero) (K.add K.one (K.neg y)))))
        (K.mul (K.add (K.mul K.zero K.zero) (K.neg K.zero)) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))
    lib_ring
  | n + 1 => by
    have ih := tr2 y n
    show K.mul (K.add K.one K.one) (K.add (BonfK.Tr K y n 2) (K.neg (K.mul (K.add K.one (K.neg y)) (BonfK.Tr K y n 1)))) = _
    have e : K.mul (K.add K.one K.one) (K.add (BonfK.Tr K y n 2) (K.neg (K.mul (K.add K.one (K.neg y)) (BonfK.Tr K y n 1))))
        = K.add (K.mul (K.add K.one K.one) (BonfK.Tr K y n 2))
            (K.neg (K.mul (K.add K.one K.one) (K.mul (K.add K.one (K.neg y)) (BonfK.Tr K y n 1)))) := by lib_ring
    rw [e, ih, tr1 K y n, cN_succ' K n]
    generalize cN K n = c
    lib_ring

variable (O : ORing K)

/-- **second-order lower bound for 1 − y^n** -/
theorem a_lo (h1 : O.le K.zero K.one) (y : R) (hy0 : O.le K.zero y) (hy1 : O.le y K.one) (n : Nat) :
    O.le (K.add (K.mul (K.add (cN K n) (cN K n)) (K.add K.one (K.neg y)))
           (K.neg (K.mul (K.add (K.mul (cN K n) (cN K n)) (K.neg (cN K n))) (K.mul (K.add K.one (K.neg y)) (K.add K.one (K.neg y))))))
      (K.mul (K.add K.one K.one) (K.add K.one (K.neg (pwR K y n)))) := by
  have u : O.le (pwR K y n) (BonfK.Tr K y n 2) := BonfK.up_even K O h1 y hy0 hy1 n 1
  have two_nn : O.le K.zero (K.add K.one K.one) :=
    O.le_trans _ _ _ (N0Close.le_eq K O _ _ (by lib_ring)) (O.add_le_add _ _ _ _ h1 h1)
  have m := O.mul_le_mul_right _ _ (K.add K.one K.one) u two_nn
  have s := O.add_le_add _ _ _ _ m (O.le_refl (K.add (K.add (K.add K.one K.one)
    (K.neg (K.mul (pwR K y n) (K.add K.one K.one)))) (K.neg (K.mul (BonfK.Tr K y n 2) (K.add K.one K.one)))))
  have e2 := tr2 K y n
  have eL : K.add (K.mul (pwR K y n) (K.add K.one K.one)) (K.add (K.add (K.add K.one K.one)
      (K.neg (K.mul (pwR K y n) (K.add K.one K.one)))) (K.neg (K.mul (BonfK.Tr K y n 2) (K.add K.one K.one))))
      = K.add (K.add K.one K.one) (K.neg (K.mul (K.add K.one K.one) (BonfK.Tr K y n 2))) := by lib_ring
  rw [eL, e2] at s
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_))
  · generalize cN K n = c; generalize K.add K.one (K.neg y) = x; lib_ring
  · generalize BonfK.Tr K y n 2 = t; generalize pwR K y n = p; lib_ring

end VBonf2

#print axioms VBonf2.tr0
#print axioms VBonf2.tr1
#print axioms VBonf2.tr2
#print axioms VBonf2.a_lo
