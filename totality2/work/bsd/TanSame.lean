/-
  bsd/TanSame.lean — BSD goal T39F-E1c-1d (tangent case, same point): two points of the Weierstrass curve with
  the same x and s = y1 + y2 + a1 x + a3 ≠ 0 have the same y, in any commutative ring without zero divisors:
  E(x, y1) − E(x, y2) = (y1 − y2)·s. So the branch x1 = x2, s ≠ 0 of AffAddK is the tangent case at P = Q
  (bsd/PropK9T).
    diff_id    E(x, y1) − E(x, y2) = (y1 − y2)·s
    y_eq       the same point
  Lean 4 core plus lib/RingTac. Proofs by hand.
-/
import lib.RingTac

namespace TanSame
open LibRing DetChain

section
variable {R : Type} (K : CRing R)

theorem diff_id (x y1 y2 a1 a2 a3 a4 a6 : R) :
    K.add (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (y1) (y1)) (K.mul (a1) (K.mul (x) (y1)))) (K.mul (a3) (y1))) (K.neg (K.mul (x) (K.mul (x) (x))))) (K.neg (K.mul (a2) (K.mul (x) (x))))) (K.neg (K.mul (a4) (x)))) (K.neg (a6))) (K.neg (K.add (K.add (K.add (K.add (K.add (K.add (K.mul (y2) (y2)) (K.mul (a1) (K.mul (x) (y2)))) (K.mul (a3) (y2))) (K.neg (K.mul (x) (K.mul (x) (x))))) (K.neg (K.mul (a2) (K.mul (x) (x))))) (K.neg (K.mul (a4) (x)))) (K.neg (a6))))
      = K.mul (K.add y1 (K.neg y2)) (K.add (K.add (K.add y1 y2) (K.mul a1 x)) a3) := by
  lib_ring

/-- **Same x and s ≠ 0 on the curve ⇒ same point.** -/
theorem y_eq (hdom : ∀ a b, K.mul a b = K.zero → a = K.zero ∨ b = K.zero) (x y1 y2 a1 a2 a3 a4 a6 : R)
    (h1 : K.add (K.add (K.add (K.add (K.add (K.add (K.mul (y1) (y1)) (K.mul (a1) (K.mul (x) (y1)))) (K.mul (a3) (y1))) (K.neg (K.mul (x) (K.mul (x) (x))))) (K.neg (K.mul (a2) (K.mul (x) (x))))) (K.neg (K.mul (a4) (x)))) (K.neg (a6)) = K.zero) (h2 : K.add (K.add (K.add (K.add (K.add (K.add (K.mul (y2) (y2)) (K.mul (a1) (K.mul (x) (y2)))) (K.mul (a3) (y2))) (K.neg (K.mul (x) (K.mul (x) (x))))) (K.neg (K.mul (a2) (K.mul (x) (x))))) (K.neg (K.mul (a4) (x)))) (K.neg (a6)) = K.zero)
    (hs : K.add (K.add (K.add y1 y2) (K.mul a1 x)) a3 ≠ K.zero) : y1 = y2 := by
  have hp : K.mul (K.add y1 (K.neg y2)) (K.add (K.add (K.add y1 y2) (K.mul a1 x)) a3) = K.zero := by
    rw [← diff_id K x y1 y2 a1 a2 a3 a4 a6, h1, h2]
    lib_ring
  cases hdom _ _ hp with
  | inl h0 =>
    calc y1 = K.add (K.add y1 (K.neg y2)) y2 := by lib_ring
      _ = K.add K.zero y2 := by rw [h0]
      _ = y2 := K.zero_add y2
  | inr h0 => exact (hs h0).elim

end
end TanSame

#print axioms TanSame.diff_id
#print axioms TanSame.y_eq
