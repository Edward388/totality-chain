/-
  ym/GapIterR — T45C-g5 step 8: iterating a one-step gap with an additive error.  If x_j ≤ r x_{j+1} + e for j < n
  and r ≥ 0, then
      x_0 ≤ rⁿ x_n + e (1 + r + … + r^{n−1}).
    pw_nn     0 ≤ rⁿ
    gs        the geometric sum 1 + r + … + r^{n−1}
    gap_iter  the iterated bound
  Lean 4 core only, no axioms.
-/
import ym.GapNormN

namespace GapIterR

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing

/-- the geometric sum 1 + r + … + r^{n−1} -/
def gs (r : Q) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => ratR.add (gs r n) (LinkIntegral.pwR ratR r n)

theorem pw_nn (r : Q) (hr : ratO.le ratR.zero r) : ∀ n, ratO.le ratR.zero (LinkIntegral.pwR ratR r n)
  | 0 => one_nn
  | n + 1 => by
    have t := ExpProdTail.mul_le_l ratR ratO (LinkIntegral.pwR ratR r n) (pw_nn r hr n) hr
    have e : ratR.mul (LinkIntegral.pwR ratR r n) ratR.zero = ratR.zero := by
      generalize LinkIntegral.pwR ratR r n = w; lib_ring
    rw [e] at t
    exact t

theorem gap_iter (x : Nat → Q) (r e : Q) (hr : ratO.le ratR.zero r) :
    ∀ n, (∀ j, j < n → ratO.le (x j) (ratR.add (ratR.mul r (x (j + 1))) e)) →
      ratO.le (x 0) (ratR.add (ratR.mul (LinkIntegral.pwR ratR r n) (x n)) (ratR.mul e (gs r n)))
  | 0, _ => by
    have q : ratR.add (ratR.mul (LinkIntegral.pwR ratR r 0) (x 0)) (ratR.mul e (gs r 0)) = x 0 := by
      show ratR.add (ratR.mul ratR.one (x 0)) (ratR.mul e ratR.zero) = x 0
      generalize x 0 = w; lib_ring
    rw [q]; exact ratO.le_refl _
  | n + 1, hs => by
    have ih := gap_iter x r e hr n (fun j hj => hs j (Nat.le_succ_of_le hj))
    have st := hs n (Nat.le_refl _)
    have m := ExpProdTail.mul_le_l ratR ratO (LinkIntegral.pwR ratR r n) (pw_nn r hr n) st
    have a := ratO.add_le_add _ _ _ _ m (ratO.le_refl (ratR.mul e (gs r n)))
    have q : ratR.add (ratR.mul (LinkIntegral.pwR ratR r n) (ratR.add (ratR.mul r (x (n + 1))) e)) (ratR.mul e (gs r n)) =
        ratR.add (ratR.mul (LinkIntegral.pwR ratR r (n + 1)) (x (n + 1))) (ratR.mul e (gs r (n + 1))) := by
      show _ = ratR.add (ratR.mul (ratR.mul (LinkIntegral.pwR ratR r n) r) (x (n + 1)))
        (ratR.mul e (ratR.add (gs r n) (LinkIntegral.pwR ratR r n)))
      generalize LinkIntegral.pwR ratR r n = p
      generalize gs r n = g
      generalize x (n + 1) = w
      lib_ring
    rw [q] at a
    exact ratO.le_trans _ _ _ ih a

end GapIterR

#print axioms GapIterR.pw_nn
#print axioms GapIterR.gap_iter
