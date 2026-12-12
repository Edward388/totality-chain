/-
  lib/AOmega6Sum2.lean — T46 shared library (odd perfect numbers with six prime factors: what is left, sharpened):
    six_left2     an odd perfect number with exactly six distinct prime factors (chain form) has p = 3 and either
                  q = 5 and lies in one of the 69 boxes LibAOmega6Q5RHoles.holes, or
                  q = 7 and (r, s, t) ∈ {(11, 29, 317), (13, 17, 433), (13, 17, 439), (13, 19, 419), (13, 19, 421)}.
  Sharpens LibAOmega6Sum.six_left (74 boxes → 69, six triples → five).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega6Part
import lib.AOmega6Q5Sharp
import lib.AOmega6Q7T2

namespace LibAOmega6Sum2
open LibAOddPerfectList LibAOddEuler LibANoSets LibABoxCheck LibABoxRange LibAOddPerfectNo3 LibABoxHole

/-- **Six prime factors: p = 3, and (q = 5, one of 69 boxes) or (q = 7, one of five (r, s, t)).** -/
theorem six_left2 (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (h : Perf [x, y, z, u, v, w]) :
    x.1 = 2 ∧ ((y.1 = 4 ∧ anyIn [x, y, z, u, v, w] LibAOmega6Q5RHoles.holes) ∨
      (y.1 = 6 ∧ (LibAOmega6Q7T.tri z u v 10 28 316 ∨ LibAOmega6Q7T.tri z u v 12 16 432 ∨
        LibAOmega6Q7T.tri z u v 12 16 438 ∨ LibAOmega6Q7T.tri z u v 12 18 418 ∨ LibAOmega6Q7T.tri z u v 12 18 420))) := by
  obtain ⟨hx, hy⟩ := LibAOmega6Part.six_q57 x y z u v w hp hc ho hpos h
  refine ⟨hx, ?_⟩
  cases hy with
  | inl h4 => exact Or.inl ⟨h4, LibAOmega6Q5Sharp.six_q5s x y z u v w hp hc ho hpos hx h4 h⟩
  | inr h6 => exact Or.inr ⟨h6, LibAOmega6Q7T2.six_q7t2 x y z u v w hp hc ho hpos hx h6 h⟩

end LibAOmega6Sum2

#print axioms LibAOmega6Sum2.six_left2
