/-
  hodge/LoPick.lean — HODGE goal HC-T1c-e4f (choosing the depth): for E > 0 and any B there is a depth k with
  P = 2^k ≥ 1 and P·E ≥ B, in the form hodge/LoAngle.lo_angle asks for (P in front).
    lo_pick     the statement
  Lean 4 core plus hodge/KPick. Proofs by hand.
-/
import hodge.KPick

namespace LoPick
open LibRing LibRat

/-- **A depth with 2^k E ≥ B.** -/
theorem lo_pick (E B : Q) (hE : ratPos.nn E) (hE0 : E ≠ zeroQ) :
    ∃ k : Nat, ratPos.nn (ratR.add (Bisect.pw k) (ratR.neg ratR.one))
      ∧ ratPos.nn (ratR.add (ratR.mul (Bisect.pw k) E) (ratR.neg B)) := by
  obtain ⟨k, h⟩ := KPick.k_pick2 E B hE hE0
  refine ⟨k, KPick.pw_one k, ?_⟩
  have e : ratR.add (ratR.mul (Bisect.pw k) E) (ratR.neg B) = ratR.add (ratR.mul E (Bisect.pw k)) (ratR.neg B) := by
    generalize Bisect.pw k = P
    lib_ring
  rw [e]
  exact h

end LoPick

#print axioms LoPick.lo_pick
