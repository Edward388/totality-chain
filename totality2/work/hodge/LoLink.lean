/-
  hodge/LoLink.lean — HODGE goal HC-T1c-e5 (onto, lower case: linking the angle bound to a face): if the bisection
  point P(r) = [(fn d1, -fn d2), (fd, 0)] (fn, fd at c = |d1| + |d2| and r) is within angle e of [z0, z1], then so is
  the lower chart point loL (r d) (|r d|_1) (it is 2 P(r), hodge/LoPoint, and angles are scale invariant,
  hodge/AngScaleN); for 0 <= r <= 1/c that point is hit exactly by a lower face (hodge/LoFace).
    lo_link     AngleLeN for P(r) gives AngleLeN for loL (r d) (|r d|_1)
    lo_onto_n   the face s, the barycentric t and the angle bound together
  Lean 4 core plus hodge/LoFace. Proofs by hand.
-/
import hodge.LoFace

namespace LoLink
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW OctOnto1 OctOnto5 OctBis QAbs LibRing AngScaleN LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

theorem lo_link (z0 z1 d : GQ) (r e : Q) (hr : ratPos.nn r) (hd : nd d = ratR.one)
    (h : AngleLeN [z0, z1] [(M (fn (A (absQ d.1) (absQ d.2)) r) d.1, N (M (fn (A (absQ d.1) (absQ d.2)) r) d.2)),
      (fd (A (absQ d.1) (absQ d.2)) r, ratR.zero)] e) :
    AngleLeN [z0, z1] (loL (gs r d) (A (absQ (gs r d).1) (absQ (gs r d).2))) e := by
  rw [LoPoint.lo_point r hr d hd]
  exact ang_scale z0 z1 _ _ e T2 h

/-- **Lower case, one index: a face point within angle e.** -/
theorem lo_onto_n (z0 z1 d : GQ) (r ic e : Q) (hr : ratPos.nn r) (hd : nd d = ratR.one)
    (hci : M (A (absQ d.1) (absQ d.2)) ic = ratR.one) (hri : ratPos.nn (A ic (N r)))
    (h : AngleLeN [z0, z1] [(M (fn (A (absQ d.1) (absQ d.2)) r) d.1, N (M (fn (A (absQ d.1) (absQ d.2)) r) d.2)),
      (fd (A (absQ d.1) (absQ d.2)) r, ratR.zero)] e) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧
      sigMap s t = (loL (gs r d) (A (absQ (gs r d).1) (absQ (gs r d).2))).map cst ∧
      AngleLeN [z0, z1] (loL (gs r d) (A (absQ (gs r d).1) (absQ (gs r d).2))) e := by
  obtain ⟨s, t, hs, ht, hm⟩ := LoFace.lo_face d r ic hr hci hri
  exact ⟨s, t, hs, ht, hm, lo_link z0 z1 d r e hr hd h⟩

end LoLink

#print axioms LoLink.lo_link
#print axioms LoLink.lo_onto_n
