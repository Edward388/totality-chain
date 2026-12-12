/-
  ns/LowStep.lean — T37 cycle 836 (goal G546): when every mode is low (4x_n ≤ 1, a CFL-type condition for fixed
  truncation), the Δ-term of SemiWStep2 is absorbed: per mode, over any ordered ring (ℚ included),
    8x·Δ² ≤ 2x·a'² + 2x·a² + 16x·h²N²          (Δ = a' − a = −x(a' + a) + hN, 0 ≤ x, 4x ≤ 1),
  (summed with weights w ≥ 0 and combined with SemiWStep2 it yields the hypothesis 4E' + 7G' ≤ 4E + G + 4R of
  TwoLevel).

  Lean 4 core plus ns/LowMode (low_mode), ns/MidRecover (sq_add_le), ns/DyadicLarge, lib/RingTac.
    low_pt     the per-mode inequality
-/
import ns.LowMode

namespace LowStep
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge LowMode MidRecover

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

def e8 (y : R) : R := K.add (K.add (K.add y y) (K.add y y)) (K.add (K.add y y) (K.add y y))

theorem low_pt (a a' x hN : R) (hx : O.nn x) (h4 : Le K O.toCone (K.add (K.add x x) (K.add x x)) K.one)
    (st : K.add a' (K.neg a) = K.add (K.neg (K.mul x (K.add a' a))) hN) :
    Le K O.toCone (e8 K (K.mul x (K.mul (K.add a' (K.neg a)) (K.add a' (K.neg a)))))
      (K.add (K.add (K.add (K.mul x (K.mul a' a')) (K.mul x (K.mul a' a'))) (K.add (K.mul x (K.mul a a)) (K.mul x (K.mul a a))))
        (K.mul (K.mul (e8 K x) (K.add K.one K.one)) (K.mul hN hN))) := by
  have lm := low_mode K O x (K.add a' a) hN hx h4
  rw [← st] at lm
  have e1 : e8 K (K.mul x (K.mul (K.add a' (K.neg a)) (K.add a' (K.neg a))))
      = K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x)))
        (K.mul (K.add a' (K.neg a)) (K.add a' (K.neg a))) := by unfold e8; lib_ring
  rw [e1]
  apply le_trans' K O.toCone _ _ _ lm
  -- x s² ≤ 2x a'² + 2x a²   (s² + Δ² = 2a'² + 2a², x ≥ 0)
  have q : Le K O.toCone (K.mul x (K.mul (K.add a' a) (K.add a' a)))
      (K.add (K.add (K.mul x (K.mul a' a')) (K.mul x (K.mul a' a'))) (K.add (K.mul x (K.mul a a)) (K.mul x (K.mul a a)))) :=
    ⟨K.mul x (K.mul (K.add a' (K.neg a)) (K.add a' (K.neg a))), O.nn_mul _ _ hx (O.nn_sq _), by lib_ring⟩
  have e2 : K.mul (K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))) (K.add K.one K.one)) (K.mul hN hN)
      = K.mul (K.mul (e8 K x) (K.add K.one K.one)) (K.mul hN hN) := by unfold e8; rfl
  rw [e2]
  exact le_add' K O.toCone _ _ _ _ q (le_refl' K O.toCone _)

end Gen

end LowStep

#print axioms LowStep.low_pt
