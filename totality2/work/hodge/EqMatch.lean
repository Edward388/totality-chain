/-
  hodge/EqMatch.lean — HODGE goal HC-T1c-f2c (xv) (upper/lower pairs, the equator): on the equator m = 1 the lower
  chart line of hodge/P1OctMap is a multiple of the upper one,
    loL q 1 = [2 conj q, 2|q|^2] = (2 conj q) . [1 : q] = (2 conj q) . upL q 1,
  so the two charts give the same point of P^1 there; this is the identity behind the upper/lower pairs near the
  equator (the wedge of the two lines is then a difference of two upper lines).
    eq_match   loL q 1 = gscale (upL q 1) (2 conj q)
  Lean 4 core plus hodge/P1OctMap. Proofs by hand.
-/
import hodge.P1OctMap

namespace EqMatch
open Open.HodgeF LibRat Open.RQ P1OctMap LibRing

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **On the equator the lower chart line is (2 conj q) times the upper one.** -/
theorem eq_match (a b : Q) :
    loL (a, b) ratR.one = List.map (gmul (A a a, N (A b b))) (upL (a, b) ratR.one) := by
  have e1 : M (A ratR.one ratR.one) a = A (M (A a a) ratR.one) (N (M (N (A b b)) ratR.zero)) := by lib_ring
  have e2 : M (A ratR.one ratR.one) (N b) = A (M (A a a) ratR.zero) (M (N (A b b)) ratR.one) := by lib_ring
  have e3 : A (A (A (A (M a a) (M b b)) (A (M a a) (M b b))) (A ratR.one ratR.one)) (N (A ratR.one ratR.one))
      = A (M (A a a) a) (N (M (N (A b b)) b)) := by lib_ring
  have e4 : ratR.zero = A (M (A a a) b) (M (N (A b b)) a) := by lib_ring
  show [(M (A ratR.one ratR.one) a, M (A ratR.one ratR.one) (N b)),
      (A (A (A (A (M a a) (M b b)) (A (M a a) (M b b))) (A ratR.one ratR.one)) (N (A ratR.one ratR.one)), ratR.zero)]
    = [(A (M (A a a) ratR.one) (N (M (N (A b b)) ratR.zero)), A (M (A a a) ratR.zero) (M (N (A b b)) ratR.one)),
      (A (M (A a a) a) (N (M (N (A b b)) b)), A (M (A a a) b) (M (N (A b b)) a))]
  rw [e1, e2, e3, ← e4]

end EqMatch

#print axioms EqMatch.eq_match
