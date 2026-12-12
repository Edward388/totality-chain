/-
  lib/AOmega6Q5.lean — T46 shared library (six prime factors with q = 5: finitely many named cells remain):
    six_q5        an odd perfect number with p = 3, q = 5 and six prime factors lies in one of the 74 hole boxes of
                  AOmega6Q5HBox.holes (r = 37 open; (r, s) cells for r ∈ {11, 13, 17, 19, 23, 29, 31} listed there)
  Certificate with holes: 1111082 nodes in 58 chunk modules (work/certs/omega6/gen_hole.py, gen_split_h.py).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega6Q5HBox

namespace LibAOmega6Q5
open LibAOddPerfectList LibAOddEuler LibANoSets LibABoxCheck LibABoxRange LibAOddPerfectNo3 LibABoxHole

/-- **Six prime factors and q = 5: the number lies in one of the named hole boxes.** -/
theorem six_q5 (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (hx : x.1 = 2) (hy : y.1 = 4) (h : Perf [x, y, z, u, v, w]) :
    anyIn [x, y, z, u, v, w] LibAOmega6Q5HBox.holes := by
  have h3 : 4 + 1 ≤ z.1 := by rw [← hy]; exact hc.2.1
  have h4 : 6 ≤ u.1 := Nat.le_trans (Nat.succ_le_succ h3) hc.2.2.1
  have h5 : 7 ≤ v.1 := Nat.le_trans (Nat.succ_le_succ h4) hc.2.2.2.1
  have h6 : 8 ≤ w.1 := Nat.le_trans (Nat.succ_le_succ h5) hc.2.2.2.2.1
  exact perfect_in_holes _ _ _ _ LibAOmega6Q5HBox.cert_ok
    ⟨⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hx, hpos.1, trivial⟩,
     ⟨Nat.le_of_eq hy.symm, Nat.le_of_eq hy, hpos.2.1, trivial⟩,
     ⟨h3, trivial, hpos.2.2.1, trivial⟩, ⟨h4, trivial, hpos.2.2.2.1, trivial⟩,
     ⟨h5, trivial, hpos.2.2.2.2.1, trivial⟩, ⟨h6, trivial, hpos.2.2.2.2.2.1, trivial⟩, trivial⟩ hp hc ho h

end LibAOmega6Q5

#print axioms LibAOmega6Q5.six_q5
