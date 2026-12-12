/-
  ns/LowMode.lean — T37 cycle 826 (goal G537): the low-mode part of the semi-implicit Δ-terms (G528b), over any
  ordered ring (ℚ included): for a mode with 0 ≤ x and 4x ≤ 1 and Δ = −x s + hN,
    8x·Δ² ≤ x·s² + 16x·h²N².
  So on low modes Σ w x Δ² ≤ (1/8)Σ w x s² + 2h²Σ w x N²: an eighth of the midpoint dissipation plus O(h²).
  (High modes, 4x > 1, are handled by ForcedDamp.)

  Lean 4 core plus ns/RiccatiH (sq_le), ns/MidRecover (sq_add_le, two), lib/RingTac.
-/
import ns.RiccatiH
import ns.MidRecover

namespace LowMode
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge RiccatiH MidRecover

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)
include O

theorem low_mode (x s hN : R) (hx : O.nn x)
    (h4 : Le K O.toCone (K.add (K.add x x) (K.add x x)) K.one) :
    Le K O.toCone (K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x)))
        (K.mul (K.add (K.neg (K.mul x s)) hN) (K.add (K.neg (K.mul x s)) hN)))
      (K.add (K.mul x (K.mul s s))
        (K.mul (K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x)))
          (K.add K.one K.one)) (K.mul hN hN))) := by
  -- Δ² ≤ 2x²s² + 2(hN)²
  have q := sq_add_le K O.toCone (K.neg (K.mul x s)) hN
  have hx8 : O.nn (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))) :=
    O.nn_add _ _ (O.nn_add _ _ (O.nn_add _ _ hx hx) (O.nn_add _ _ hx hx)) (O.nn_add _ _ (O.nn_add _ _ hx hx) (O.nn_add _ _ hx hx))
  have q8 := le_mul_nn K O.toCone _ _ _ hx8 q
  apply le_trans' K O.toCone _ _ _ q8
  -- 8x·2x²s² = x·(4x)²·s² ≤ x·s²
  have f4 : O.nn (K.add (K.add x x) (K.add x x)) := O.nn_add _ _ (O.nn_add _ _ hx hx) (O.nn_add _ _ hx hx)
  have sq1 := sq_le K O _ _ f4 h4
  have t1 := le_mul_nn K O.toCone x _ _ hx sq1
  have t2 : Le K O.toCone (K.mul (K.mul x (K.mul (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x)))) (K.mul s s))
      (K.mul (K.mul x (K.mul K.one K.one)) (K.mul s s)) := by
    cases t1 with
    | intro d hd => exact ⟨K.mul d (K.mul s s), O.nn_mul _ _ hd.1 (O.nn_sq s), by rw [← hd.2]; lib_ring⟩
  have tot := le_add' K O.toCone _ _ _ _ t2 (le_refl' K O.toCone
    (K.mul (K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))) (K.add K.one K.one)) (K.mul hN hN)))
  have e1 : K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x)))
        (K.add (two K (K.mul (K.neg (K.mul x s)) (K.neg (K.mul x s)))) (two K (K.mul hN hN)))
      = K.add (K.mul (K.mul x (K.mul (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x)))) (K.mul s s))
        (K.mul (K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))) (K.add K.one K.one)) (K.mul hN hN)) := by
    unfold two; lib_ring
  have e2 : K.add (K.mul (K.mul x (K.mul K.one K.one)) (K.mul s s))
        (K.mul (K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))) (K.add K.one K.one)) (K.mul hN hN))
      = K.add (K.mul x (K.mul s s))
        (K.mul (K.mul (K.add (K.add (K.add x x) (K.add x x)) (K.add (K.add x x) (K.add x x))) (K.add K.one K.one)) (K.mul hN hN)) := by
    lib_ring
  rw [e1]; rw [e2] at tot; exact tot

end Gen

end LowMode

#print axioms LowMode.low_mode
