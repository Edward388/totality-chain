/-
  hodge/LoOntoN.lean — HODGE goal HC-T1c-e5 (onto, lower case at one index): under the hypotheses of
  hodge/LoSplit.lo_split (u in the lower region, z close to (b u, b), E = e^2 |z|^2 > 0) some face of the octahedron
  and some barycentric point t give a lower chart point within angle e of z:
    lo_onto_one   exists s t w m, s in octK, t in the simplex, sigMap s t = (loL w m).map cst, AngleLeN z (loL w m) e
  Assembly of hodge/LoSplitR.lo_splitR (the parameter r in [0, 1/c]) and hodge/LoLink.lo_onto_n.
  Lean 4 core plus hodge/LoSplitR, hodge/LoLink. Proofs by hand.
-/
import hodge.LoSplitR
import hodge.LoLink

namespace LoOntoN
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox AngleW OctOnto1 OctOnto5 OctBis QAbs LibRing AngScaleN
  LoWedge

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **The lower case at one index.** -/
theorem lo_onto_one (z0 z1 b u : GQ) (e : Q) (hL : ratPos.nn (A (A (absQ u.1) (absQ u.2)) (N (nd u))))
    (hz : ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)))
      (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub z0 (gmul b u))) (gnorm2 (gsub z1 b)))))))
    (hE : ratPos.nn (M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1))))
    (hE0 : M (M e e) (A (A ratR.zero (gnorm2 z0)) (gnorm2 z1)) ≠ zeroQ) :
    ∃ (s : Simp) (t : List Q) (w : GQ) (m : Q), s ∈ octK ∧ InSimplex (octSig s).d t ∧
      sigMap s t = (loL w m).map cst ∧ AngleLeN [z0, z1] (loL w m) e := by
  obtain ⟨d, r, hd, hr, hri, hci, h⟩ := LoSplitR.lo_splitR z0 z1 b u e hL hz hE hE0
  obtain ⟨s, t, hs, ht, hm, ha⟩ := LoLink.lo_onto_n z0 z1 d r _ e hr hd hci hri h
  exact ⟨s, t, _, _, hs, ht, hm, ha⟩

end LoOntoN

#print axioms LoOntoN.lo_onto_one
