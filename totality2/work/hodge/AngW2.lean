/-
  hodge/AngW2.lean — HODGE goal HC-T1c-f2c (lower/lower injectivity, the fixed-index angle in C^2): an angle bound
  AngleLeN [z0, z1] [w0, w1] f gives the wedge bound
    2 |z0 w1 − z1 w0|² <= f² (|z0|² + |z1|²) (|w0|² + |w1|²),
  the general form of hodge/InjUp1.up_close (there z0 = w0 = 1).
    wedge_id   the identity after the two diagonal terms vanish
    ang_wedge  the statement
  Lean 4 core plus hodge/AngleW. Proofs by hand.
-/
import hodge.AngleW

namespace AngW2
open Open.HodgeF LibRat Open.RQ P1OctBox LibRing AngleW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem wedge_id (f a b c d W : Q) :
    A (M (M f f) (M (A (A ratR.zero a) b) (A (A ratR.zero c) d)))
        (N (A (A (A (A ratR.zero ratR.zero) W) W) ratR.zero))
      = A (M (M f f) (M (A a b) (A c d))) (N (M T2 W)) := by
  lib_ring

/-- **The wedge bound from a fixed-index angle bound in C^2.** -/
theorem ang_wedge (z0 z1 w0 w1 : GQ) (f : Q) (h : AngleLeN [z0, z1] [w0, w1] f) :
    ratPos.nn (A (M (M f f) (M (A (gnorm2 z0) (gnorm2 z1)) (A (gnorm2 w0) (gnorm2 w1))))
      (N (M T2 (gnorm2 (gsub (gmul z0 w1) (gmul z1 w0)))))) := by
  have h' : ratPos.nn (A (M (M f f) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
      (A (A ratR.zero (gnorm2 w0)) (gnorm2 w1))))
      (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 w0) (gmul z0 w0))))
        (gnorm2 (gsub (gmul z0 w1) (gmul z1 w0))))
        (gnorm2 (gsub (gmul z1 w0) (gmul z0 w1)))) (gnorm2 (gsub (gmul z1 w1) (gmul z1 w1)))))) :=
    QLe.nn_sub_of_le h
  rw [zsq (gmul z0 w0), zsq (gmul z1 w1), sw z0 z1 w0 w1, wedge_id] at h'
  exact h'

end AngW2

#print axioms AngW2.wedge_id
#print axioms AngW2.ang_wedge
