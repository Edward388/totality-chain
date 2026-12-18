/-
  hodge/LoCaseS.lean — HODGE goal HC-T1c-e5 (the lower case for sequences, assembled): if from N0 on the point
  z(n) is close to (b u, b) and E(z(n)) = e^2 |z(n)|^2 >= E0 > 0, some simplex s of the octahedron with
  barycentric coordinates t is mapped to a point whose line makes an angle at most e with the line of z(n) in
  the limit. The partner of hodge/UpCase.up_case for the lower chart.
    lo_case_s    the statement (hodge/LoSeq.lo_seq, hodge/LoFace.lo_face, hodge/LoLink.lo_link)
  Lean 4 core plus hodge/LoSeq, hodge/LoLink. Proofs by hand.
-/
import hodge.LoSeq
import hodge.LoLink

namespace LoCaseS
open Open.HodgeF LibRat Open.RQ P1Oct P1OctMap P1OctBox OctBis

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg
local notation "T2" => A ratR.one ratR.one

/-- **Lower case for a sequence: a simplex of the octahedron within angle e in the limit.** -/
theorem lo_case_s (b u : GQ) (e E0 : Q) (he : ratPos.nn e)
    (hL : ratPos.nn (A (A (absQ u.1) (absQ u.2)) (N (LoWedge.nd u))))
    (hE0n : ratPos.nn E0) (hE0 : E0 ≠ zeroQ) (z0 z1 : CR) (N0 : Nat)
    (H1 : ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n))))
        (N (M (M (M T2 T2) (M T2 T2)) (A (gnorm2 (gsub (z0 n) (gmul b u))) (gnorm2 (gsub (z1 n) b)))))))
    (H2 : ∀ n, N0 ≤ n → ratPos.nn (A (M (M e e) (A (A ratR.zero (gnorm2 (z0 n))) (gnorm2 (z1 n)))) (N E0))) :
    ∃ s t, s ∈ octK ∧ InSimplex (octSig s).d t ∧ AngleLe [z0, z1] ((octSig s).map t) e := by
  obtain ⟨d, r, hd, hr, hri, hci, hA⟩ := LoSeq.lo_seq b u e E0 he hL hE0n hE0 z0 z1 N0 H1 H2
  obtain ⟨s, t, hs, ht, hm⟩ := LoFace.lo_face d r _ hr hci hri
  refine ⟨s, t, hs, ht, ?_⟩
  show AngleLe [z0, z1] (sigMap s t) e
  rw [hm]
  intro η hη
  obtain ⟨N1, hN⟩ := hA η hη
  exact ⟨N1, fun n hn => LoLink.lo_link (z0 n) (z1 n) d r (addQ e η) hr hd (hN n hn)⟩

end LoCaseS

#print axioms LoCaseS.lo_case_s
