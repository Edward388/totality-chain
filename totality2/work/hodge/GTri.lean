/-
  hodge/GTri.lean — HODGE goal HC-T3c-3a (the triangle inequality for complex rationals, squared form): for
  a, b in Q(i) and x, y >= 0 with |a|^2 <= x^2 and |b|^2 <= y^2,
      |a + b|^2 <= (x + y)^2,
  from the Cauchy-Schwarz bound (a1 b1 + a2 b2)^2 <= |a|^2 |b|^2 (Lagrange's identity) and a, b >= 0, a^2 >= b^2
  => a >= b (hodge/LoGlue.root_le), split on the sign of a1 b1 + a2 b2 (lib/RatField.rat_total). The base step of
  the continuity estimates for the pulled-back form (sums, then products and determinants).
    cs2          Cauchy-Schwarz in Q(i)
    xy_ge        a1 b1 + a2 b2 <= x y
    tri_sq       the statement
    tri_sub      the same for a - b
  Lean 4 core plus hodge/LoGlue. Proofs by hand.
-/
import hodge.LoGlue

namespace GTri
open Open.HodgeF LibRat Open.RQ LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem nn_eq (x y : Q) (e : x = y) (h : ratPos.nn y) : ratPos.nn x := by
  rw [e]
  exact h

/-- **Cauchy-Schwarz in Q(i).** -/
theorem cs2 (a b : GQ) :
    ratPos.nn (A (M (gnorm2 a) (gnorm2 b)) (N (M (A (M a.1 b.1) (M a.2 b.2)) (A (M a.1 b.1) (M a.2 b.2))))) :=
  nn_eq _ (M (A (M a.1 b.2) (N (M a.2 b.1))) (A (M a.1 b.2) (N (M a.2 b.1))))
    (by
      show A (M (A (M a.1 a.1) (M a.2 a.2)) (A (M b.1 b.1) (M b.2 b.2)))
          (N (M (A (M a.1 b.1) (M a.2 b.2)) (A (M a.1 b.1) (M a.2 b.2)))) = _
      lib_ring)
    (ratPos.nn_sq _)

/-- **a1 b1 + a2 b2 <= x y.** -/
theorem xy_ge (a b : GQ) (x y : Q) (hx : ratPos.nn x) (hy : ratPos.nn y)
    (ha : ratPos.nn (A (M x x) (N (gnorm2 a)))) (hb : ratPos.nn (A (M y y) (N (gnorm2 b)))) :
    ratPos.nn (A (M x y) (N (A (M a.1 b.1) (M a.2 b.2)))) := by
  cases rat_total (A (M a.1 b.1) (M a.2 b.2)) with
  | inl hr =>
    apply LoGlue.root_le _ _ (ratPos.nn_mul _ _ hx hy) hr
    have hna : ratPos.nn (gnorm2 a) :=
      ratPos.nn_add _ _ (ratPos.nn_sq a.1) (ratPos.nn_sq a.2)
    have t := ratPos.nn_add _ _
      (ratPos.nn_add _ _ (ratPos.nn_mul _ _ ha (ratPos.nn_sq y)) (ratPos.nn_mul _ _ hna hb)) (cs2 a b)
    refine nn_eq _ _ ?_ t
    generalize gnorm2 a = P at t ⊢
    generalize gnorm2 b = R at t ⊢
    generalize A (M a.1 b.1) (M a.2 b.2) = r at t ⊢
    lib_ring
  | inr hr =>
    exact nn_eq _ (A (M x y) (N (A (M a.1 b.1) (M a.2 b.2)))) rfl
      (nn_eq _ (A (M x y) (ratR.neg (A (M a.1 b.1) (M a.2 b.2)))) rfl
        (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hx hy) hr))

/-- **|a + b|^2 <= (x + y)^2.** -/
theorem tri_sq (a b : GQ) (x y : Q) (hx : ratPos.nn x) (hy : ratPos.nn y)
    (ha : ratPos.nn (A (M x x) (N (gnorm2 a)))) (hb : ratPos.nn (A (M y y) (N (gnorm2 b)))) :
    ratPos.nn (A (M (A x y) (A x y)) (N (gnorm2 (gadd a b)))) := by
  have k := xy_ge a b x y hx hy ha hb
  refine nn_eq _ (A (A (A (M x x) (N (gnorm2 a))) (A (M y y) (N (gnorm2 b))))
      (A (A (M x y) (N (A (M a.1 b.1) (M a.2 b.2)))) (A (M x y) (N (A (M a.1 b.1) (M a.2 b.2)))))) ?_
    (ratPos.nn_add _ _ (ratPos.nn_add _ _ ha hb) (ratPos.nn_add _ _ k k))
  show A (M (A x y) (A x y)) (N (A (M (A a.1 b.1) (A a.1 b.1)) (M (A a.2 b.2) (A a.2 b.2))))
    = A (A (A (M x x) (N (A (M a.1 a.1) (M a.2 a.2)))) (A (M y y) (N (A (M b.1 b.1) (M b.2 b.2)))))
      (A (A (M x y) (N (A (M a.1 b.1) (M a.2 b.2)))) (A (M x y) (N (A (M a.1 b.1) (M a.2 b.2)))))
  lib_ring

/-- **|a - b|^2 <= (x + y)^2.** -/
theorem tri_sub (a b : GQ) (x y : Q) (hx : ratPos.nn x) (hy : ratPos.nn y)
    (ha : ratPos.nn (A (M x x) (N (gnorm2 a)))) (hb : ratPos.nn (A (M y y) (N (gnorm2 b)))) :
    ratPos.nn (A (M (A x y) (A x y)) (N (gnorm2 (gsub a b)))) := by
  have hb' : ratPos.nn (A (M y y) (N (gnorm2 (gneg b)))) := by
    refine nn_eq _ _ ?_ hb
    show A (M y y) (N (A (M (N b.1) (N b.1)) (M (N b.2) (N b.2)))) = A (M y y) (N (A (M b.1 b.1) (M b.2 b.2)))
    lib_ring
  exact tri_sq a (gneg b) x y hx hy ha hb'

end GTri

#print axioms GTri.nn_eq
#print axioms GTri.cs2
#print axioms GTri.xy_ge
#print axioms GTri.tri_sq
#print axioms GTri.tri_sub
