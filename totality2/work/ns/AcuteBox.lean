/-
  ns/AcuteBox.lean — T37 goal NS-CN1c-5 (no clamped coordinate at an approximate fixed point): the acute condition
  in its rational (Young) form 2(P(s), s) ≥ |s|² − |a|², an upper bound 2(P(s), s) ≤ 2B from the unclamped
  coordinates, and |s|² ≥ R from a clamped one cannot hold together when R ≥ |a|² + 2B + e with e > 0.
    acute_contra    the contradiction (e ≥ 0, e ≠ 0)
  Lean 4 core plus lib/RatField. Proofs by hand.
-/
import lib.RatField

namespace AcuteBox
open LibRat LibRing

/-- **The acute condition excludes a clamped coordinate.** -/
theorem acute_contra (S PS Asq B R e : Q)
    (hac : ratPos.nn (ratR.add (ratR.add (ratR.add PS PS) (ratR.neg S)) Asq))
    (hB : ratPos.nn (ratR.add (ratR.add B B) (ratR.neg (ratR.add PS PS))))
    (hR : ratPos.nn (ratR.add S (ratR.neg R)))
    (hgap : ratPos.nn (ratR.add (ratR.add (ratR.add R (ratR.neg Asq)) (ratR.neg (ratR.add B B))) (ratR.neg e)))
    (he : ratPos.nn e) (hne : e ≠ zeroQ) : False := by
  have hsum : ratPos.nn (ratR.neg e) := by
    have x : ratR.neg e = ratR.add (ratR.add (ratR.add (ratR.add (ratR.add PS PS) (ratR.neg S)) Asq)
        (ratR.add (ratR.add B B) (ratR.neg (ratR.add PS PS))))
        (ratR.add (ratR.add S (ratR.neg R))
          (ratR.add (ratR.add (ratR.add R (ratR.neg Asq)) (ratR.neg (ratR.add B B))) (ratR.neg e))) := by lib_ring
    rw [x]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ hac hB) (ratPos.nn_add _ _ hR hgap)
  exact hne (rat_antisymm e he hsum)

end AcuteBox

#print axioms AcuteBox.acute_contra
