/-
  lib/NewtonIneq3.lean — T46 shared library (G1022): Newton's inequalities for two and three variables.

  Ordered commutative ring (YMChain.ORing), no positivity assumptions on the variables:
    newton2        4 x y ≤ (x + y)²                                  (e₁²/4 ≥ e₂ for m = 2)
    cancel_two     1 ≠ 0, 2a ≤ 2b ⇒ a ≤ b
    newton3_1      3 e₂ ≤ e₁²          (e₁ = x+y+z, e₂ = xy+yz+zx)     (Newton, m = 3, k = 1)
    newton3_2      3 e₁ e₃ ≤ e₂²       (e₃ = xyz)                      (Newton, m = 3, k = 2)
  Proofs: 2·(difference) is a sum of three squares (lib_o_sos), then cancel 2.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PascalLC
import lib.ORingSOS

namespace LibNewtonIneq3
open DetChain LibRing LibCS LibGron YMChain LibLCHeat LibPascalLC

variable {R : Type} (K : CRing R) (O : ORing K)

def two : R := K.add K.one K.one
def three : R := K.add K.one (K.add K.one K.one)

theorem newton2 (x y : R) :
    O.le (K.mul (K.add (two K) (two K)) (K.mul x y)) (K.mul (K.add x y) (K.add x y)) := by
  unfold two; lib_o_sos K O [sub K x y] []

theorem cancel_two (h10 : K.one ≠ K.zero) (a b : R) (h : O.le (K.mul a (two K)) (K.mul b (two K))) : O.le a b := by
  have z1 := zero_le_one K O
  have n2 : O.le K.zero (two K) :=
    congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ z1 z1)
  exact O.pos_cancel _ _ _ n2 (add_ne_zero_nn K O _ _ z1 z1 h10) h

theorem newton3_1 (h10 : K.one ≠ K.zero) (x y z : R) :
    O.le (K.mul (three K) (K.add (K.add (K.mul x y) (K.mul y z)) (K.mul z x)))
      (K.mul (K.add (K.add x y) z) (K.add (K.add x y) z)) := by
  apply cancel_two K O h10
  unfold two three; lib_o_sos K O [sub K x y, sub K y z, sub K z x] []

theorem newton3_2 (h10 : K.one ≠ K.zero) (x y z : R) :
    O.le (K.mul (three K) (K.mul (K.add (K.add x y) z) (K.mul (K.mul x y) z)))
      (K.mul (K.add (K.add (K.mul x y) (K.mul y z)) (K.mul z x)) (K.add (K.add (K.mul x y) (K.mul y z)) (K.mul z x))) := by
  apply cancel_two K O h10
  unfold two three; lib_o_sos K O [sub K (K.mul x y) (K.mul y z), sub K (K.mul y z) (K.mul z x), sub K (K.mul z x) (K.mul x y)] []

end LibNewtonIneq3

#print axioms LibNewtonIneq3.newton2
#print axioms LibNewtonIneq3.cancel_two
#print axioms LibNewtonIneq3.newton3_1
#print axioms LibNewtonIneq3.newton3_2
