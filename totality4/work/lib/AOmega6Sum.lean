/-
  lib/AOmega6Sum.lean — T46 shared library (odd perfect numbers with six prime factors: what is left):
    six_left      an odd perfect number with exactly six distinct prime factors (chain form) has p = 3 and either
                  q = 5 and lies in one of the 74 boxes LibAOmega6Q5HBox.holes, or
                  q = 7 and (r, s, t) is one of six triples (LibAOmega6Q7T.six_q7t).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega6Part
import lib.AOmega6Q5
import lib.AOmega6Q7T

namespace LibAOmega6Sum
open LibAOddPerfectList LibAOddEuler LibANoSets LibABoxCheck LibABoxRange LibAOddPerfectNo3 LibABoxHole

/-- **Six prime factors: p = 3, and (q = 5, one of 74 boxes) or (q = 7, one of six (r, s, t)).** -/
theorem six_left (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (h : Perf [x, y, z, u, v, w]) :
    x.1 = 2 ∧ ((y.1 = 4 ∧ anyIn [x, y, z, u, v, w] LibAOmega6Q5HBox.holes) ∨
      (y.1 = 6 ∧ (LibAOmega6Q7T.tri z u v 10 28 316 ∨ LibAOmega6Q7T.tri z u v 12 16 432 ∨
        LibAOmega6Q7T.tri z u v 12 16 438 ∨ LibAOmega6Q7T.tri z u v 12 16 442 ∨
        LibAOmega6Q7T.tri z u v 12 18 418 ∨ LibAOmega6Q7T.tri z u v 12 18 420))) := by
  obtain ⟨hx, hy⟩ := LibAOmega6Part.six_q57 x y z u v w hp hc ho hpos h
  refine ⟨hx, ?_⟩
  cases hy with
  | inl h4 => exact Or.inl ⟨h4, LibAOmega6Q5.six_q5 x y z u v w hp hc ho hpos hx h4 h⟩
  | inr h6 => exact Or.inr ⟨h6, LibAOmega6Q7T.six_q7t x y z u v w hp hc ho hpos hx h6 h⟩

end LibAOmega6Sum

#print axioms LibAOmega6Sum.six_left
