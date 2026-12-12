/-
  hodge/AngleWedge.lean — HODGE goal HC-T1c-e4 (onto, angle in wedge form): for z = (z₀, z₁) and g = (g₀, g₁) in
  ℚ(i)², the angle clause AngleLeN z g e follows from the single wedge bound
      2|z₀g₁ − z₁g₀|² ≤ e²|z|²|g|²                                   (ang_wedge)
  (the two off-diagonal terms of the wedge sum are equal, the diagonal ones vanish; hodge/AngleW.zsq, sw). With
  z₀g₁ − z₁g₀ = z₁(u g₁ − g₀) for u = z₀/z₁ this reduces the onto clause of the lower chart to u g₁ ≈ g₀.
  Lean 4 core plus hodge/AngleW. Proofs by hand.
-/
import hodge.AngleW

namespace AngleWedge
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem sum4_id (X : Q) : A (A (A (A ratR.zero ratR.zero) X) X) ratR.zero = A X X := by
  lib_ring

/-- **Angle bound from the wedge.** -/
theorem ang_wedge (z0 z1 g0 g1 : GQ) (e : Q)
    (h : ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
      (N (A (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))) (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))))))) :
    AngleLeN [z0, z1] [g0, g1] e := by
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
    (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 g0) (gmul z0 g0)))) (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))))
      (gnorm2 (gsub (gmul z1 g0) (gmul z0 g1)))) (gnorm2 (gsub (gmul z1 g1) (gmul z1 g1))))))
  rw [zsq (gmul z0 g0), zsq (gmul z1 g1), sw z0 z1 g0 g1, sum4_id]
  exact h

end AngleWedge

#print axioms AngleWedge.sum4_id
#print axioms AngleWedge.ang_wedge
