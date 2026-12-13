/-
  hodge/AngScaleN.lean — HODGE goal HC-T1c-e5 (onto, lower case: matching the chart point): the angle clause
  AngleLeN [z₀, z₁] [g₀, g₁] e is unchanged when g is multiplied by a rational l: every wedge term and |g|² are
  multiplied by l², so the nonnegative difference is multiplied by l² ≥ 0. Used to identify the point of
  hodge/LoSplit with the lower-chart point loL (r·d) (r·c) of hodge/OctLoHit, which is twice it.
    gs           l·g on ℚ(i)
    gn_sc        |l·g|² = l²|g|²
    wsc          |z_a (l g_b) − z_b (l g_a)|² = l² |z_a g_b − z_b g_a|²
    ang_scale    the statement
  Lean 4 core plus hodge/AngleWedge. Proofs by hand.
-/
import hodge.AngleWedge

namespace AngScaleN
open Open.HodgeF LibRat Open.RQ P1OctBox AngleW

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- l·g. -/
def gs (l : Q) (g : GQ) : GQ := (M l g.1, M l g.2)

theorem gn_sc (l : Q) (g : GQ) : gnorm2 (gs l g) = M (M l l) (gnorm2 g) := by
  show A (M (M l g.1) (M l g.1)) (M (M l g.2) (M l g.2)) = M (M l l) (A (M g.1 g.1) (M g.2 g.2))
  generalize g.1 = a
  generalize g.2 = b
  lib_ring

theorem wsc (za zb ga gb : GQ) (l : Q) :
    gnorm2 (gsub (gmul za (gs l gb)) (gmul zb (gs l ga))) = M (M l l) (gnorm2 (gsub (gmul za gb) (gmul zb ga))) := by
  show A (M (A (A (M za.1 (M l gb.1)) (N (M za.2 (M l gb.2)))) (N (A (M zb.1 (M l ga.1)) (N (M zb.2 (M l ga.2))))))
          (A (A (M za.1 (M l gb.1)) (N (M za.2 (M l gb.2)))) (N (A (M zb.1 (M l ga.1)) (N (M zb.2 (M l ga.2)))))))
        (M (A (A (M za.1 (M l gb.2)) (M za.2 (M l gb.1))) (N (A (M zb.1 (M l ga.2)) (M zb.2 (M l ga.1)))))
          (A (A (M za.1 (M l gb.2)) (M za.2 (M l gb.1))) (N (A (M zb.1 (M l ga.2)) (M zb.2 (M l ga.1))))))
      = M (M l l) (A (M (A (A (M za.1 gb.1) (N (M za.2 gb.2))) (N (A (M zb.1 ga.1) (N (M zb.2 ga.2)))))
          (A (A (M za.1 gb.1) (N (M za.2 gb.2))) (N (A (M zb.1 ga.1) (N (M zb.2 ga.2))))))
        (M (A (A (M za.1 gb.2) (M za.2 gb.1)) (N (A (M zb.1 ga.2) (M zb.2 ga.1))))
          (A (A (M za.1 gb.2) (M za.2 gb.1)) (N (A (M zb.1 ga.2) (M zb.2 ga.1))))))
  generalize za.1 = a1
  generalize za.2 = a2
  generalize zb.1 = b1
  generalize zb.2 = b2
  generalize ga.1 = c1
  generalize ga.2 = c2
  generalize gb.1 = d1
  generalize gb.2 = d2
  lib_ring

/-- **The angle clause is invariant under a rational scale of g.** -/
theorem ang_scale (z0 z1 g0 g1 : GQ) (e l : Q) (h : AngleLeN [z0, z1] [g0, g1] e) :
    AngleLeN [z0, z1] [gs l g0, gs l g1] e := by
  have h1 : ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) (A (A ratR.zero (gnorm2 g0)) (gnorm2 g1))))
      (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 g0) (gmul z0 g0)))) (gnorm2 (gsub (gmul z0 g1) (gmul z1 g0))))
        (gnorm2 (gsub (gmul z1 g0) (gmul z0 g1)))) (gnorm2 (gsub (gmul z1 g1) (gmul z1 g1)))))) :=
    QLe.nn_sub_of_le h
  apply QLe.le_of_nn_sub
  show ratPos.nn (A (M (M e e) (M (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))
      (A (A ratR.zero (gnorm2 (gs l g0))) (gnorm2 (gs l g1)))))
    (N (A (A (A (A ratR.zero (gnorm2 (gsub (gmul z0 (gs l g0)) (gmul z0 (gs l g0)))))
        (gnorm2 (gsub (gmul z0 (gs l g1)) (gmul z1 (gs l g0)))))
      (gnorm2 (gsub (gmul z1 (gs l g0)) (gmul z0 (gs l g1))))) (gnorm2 (gsub (gmul z1 (gs l g1)) (gmul z1 (gs l g1)))))))
  rw [gn_sc l g0, gn_sc l g1, wsc z0 z0 g0 g0 l, wsc z0 z1 g0 g1 l, wsc z1 z0 g1 g0 l, wsc z1 z1 g1 g1 l]
  revert h1
  generalize A (A ratR.zero (gnorm2 z0)) (gnorm2 z1) = Z
  generalize gnorm2 g0 = G0
  generalize gnorm2 g1 = G1
  generalize gnorm2 (gsub (gmul z0 g0) (gmul z0 g0)) = W0
  generalize gnorm2 (gsub (gmul z0 g1) (gmul z1 g0)) = W1
  generalize gnorm2 (gsub (gmul z1 g0) (gmul z0 g1)) = W2
  generalize gnorm2 (gsub (gmul z1 g1) (gmul z1 g1)) = W3
  intro h1
  have e1 : A (M (M e e) (M Z (A (A ratR.zero (M (M l l) G0)) (M (M l l) G1))))
      (N (A (A (A (A ratR.zero (M (M l l) W0)) (M (M l l) W1)) (M (M l l) W2)) (M (M l l) W3)))
      = M (M l l) (A (M (M e e) (M Z (A (A ratR.zero G0) G1))) (N (A (A (A (A ratR.zero W0) W1) W2) W3))) := by
    lib_ring
  rw [e1]
  exact ratPos.nn_mul _ _ (ratPos.nn_sq l) h1

end AngScaleN

#print axioms AngScaleN.gs
#print axioms AngScaleN.gn_sc
#print axioms AngScaleN.wsc
#print axioms AngScaleN.ang_scale
