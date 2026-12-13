/-
  hodge/LoFace.lean — HODGE goal HC-T1c-e5 (onto, lower case: the face point): for a direction d with
  c = |d1| + |d2| and 0 <= r <= 1/c, the point w = r d lies in the diamond |w1| + |w2| <= 1, so its lower chart
  point loL w (|w1| + |w2|) is hit exactly by a lower face of the octahedron (hodge/OctLoHit.lo_hit).
    abs_sum     |r d1| + |r d2| = r c   for r >= 0
    lo_face     the statement
  Lean 4 core plus hodge/LoDiam, hodge/LoPoint, hodge/OctLoHit. Proofs by hand.
-/
import hodge.LoDiam
import hodge.LoPoint
import hodge.OctLoHit

namespace LoFace
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW OctOnto1 OctOnto5 OctBis QAbs LibRing AngScaleN LoWedge LoDiam

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem abs_sum (r : Q) (hr : ratPos.nn r) (d : GQ) :
    A (absQ (gs r d).1) (absQ (gs r d).2) = M r (A (absQ d.1) (absQ d.2)) := by
  show A (absQ (M r d.1)) (absQ (M r d.2)) = M r (A (absQ d.1) (absQ d.2))
  rw [LoPoint.abs_mul r d.1 hr, LoPoint.abs_mul r d.2 hr]
  generalize absQ d.1 = x
  generalize absQ d.2 = y
  lib_ring

/-- **The lower face point.** -/
theorem lo_face (d : GQ) (r ic : Q) (hr : ratPos.nn r)
    (hci : M (A (absQ d.1) (absQ d.2)) ic = ratR.one) (hri : ratPos.nn (A ic (N r))) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧
      sigMap s t = (loL (gs r d) (A (absQ (gs r d).1) (absQ (gs r d).2))).map cst := by
  have hc : ratPos.nn (A (absQ d.1) (absQ d.2)) := ratPos.nn_add _ _ (abs_nn _) (abs_nn _)
  have hw : ratPos.nn (A ratR.one (N (A (absQ (gs r d).1) (absQ (gs r d).2)))) := by
    rw [abs_sum r hr d]
    exact rc_le r _ ic hc hci hri
  obtain ⟨h1, h2, h3, h4⟩ := diam4 (gs r d) hw
  exact OctLoHit.lo_hit (gs r d) h1 h2 h3 h4

end LoFace

#print axioms LoFace.abs_sum
#print axioms LoFace.lo_face
