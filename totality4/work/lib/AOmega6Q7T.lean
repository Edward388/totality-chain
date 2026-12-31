/-
  lib/AOmega6Q7T.lean — T46 shared library (six prime factors with q = 7: six triples remain):
    six_q7t       an odd perfect number with p = 3, q = 7 and six prime factors has (r, s, t) among
                  (11, 29, 317), (13, 17, 433), (13, 17, 439), (13, 17, 443), (13, 19, 419), (13, 19, 421)
                  (as P-values (r − 1, s − 1, t − 1)); refines LibAOmega6Q7.six_q7 by a t-chain in each of its three cells.
  Certificate with holes: 1001226 nodes in 53 chunk modules (work/certs/omega6/gen_hole.py, gen_split_h.py, gen_qrst.py).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega6Q7TBox

namespace LibAOmega6Q7T
open LibAOddPerfectList LibAOddEuler LibANoSets LibABoxCheck LibABoxRange LibAOddPerfectNo3 LibABoxHole

theorem fix_of_in {x : Nat × Nat} {a l : Nat} {h : Option Nat} (hx : inR x ⟨a, some a, l, h⟩) : x.1 = a :=
  Nat.le_antisymm hx.2.1 hx.1

theorem via_holes (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (hx : x.1 = 2) (hy : y.1 = 6) (h : Perf [x, y, z, u, v, w]) :
    anyIn [x, y, z, u, v, w] LibAOmega6Q7TBox.holes := by
  have h3 : 6 + 1 ≤ z.1 := by rw [← hy]; exact hc.2.1
  have h4 : 8 ≤ u.1 := Nat.le_trans (Nat.succ_le_succ h3) hc.2.2.1
  have h5 : 9 ≤ v.1 := Nat.le_trans (Nat.succ_le_succ h4) hc.2.2.2.1
  have h6 : 10 ≤ w.1 := Nat.le_trans (Nat.succ_le_succ h5) hc.2.2.2.2.1
  exact perfect_in_holes _ _ _ _ LibAOmega6Q7TBox.cert_ok
    ⟨⟨Nat.le_of_eq hx.symm, Nat.le_of_eq hx, hpos.1, trivial⟩,
     ⟨Nat.le_of_eq hy.symm, Nat.le_of_eq hy, hpos.2.1, trivial⟩,
     ⟨h3, trivial, hpos.2.2.1, trivial⟩, ⟨h4, trivial, hpos.2.2.2.1, trivial⟩,
     ⟨h5, trivial, hpos.2.2.2.2.1, trivial⟩, ⟨h6, trivial, hpos.2.2.2.2.2.1, trivial⟩, trivial⟩ hp hc ho h

def tri (z u v : Nat × Nat) (a b c : Nat) : Prop := z.1 = a ∧ u.1 = b ∧ v.1 = c

/-- **Six prime factors and q = 7: (r, s, t) is one of six triples.** -/
theorem six_q7t (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (hx : x.1 = 2) (hy : y.1 = 6) (h : Perf [x, y, z, u, v, w]) :
    tri z u v 10 28 316 ∨ tri z u v 12 16 432 ∨ tri z u v 12 16 438 ∨ tri z u v 12 16 442 ∨
    tri z u v 12 18 418 ∨ tri z u v 12 18 420 := by
  rcases via_holes x y z u v w hp hc ho hpos hx hy h with h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl ⟨fix_of_in h1.2.2.1, fix_of_in h1.2.2.2.1, fix_of_in h1.2.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨fix_of_in h1.2.2.1, fix_of_in h1.2.2.2.1, fix_of_in h1.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨fix_of_in h1.2.2.1, fix_of_in h1.2.2.2.1, fix_of_in h1.2.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fix_of_in h1.2.2.1, fix_of_in h1.2.2.2.1, fix_of_in h1.2.2.2.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨fix_of_in h1.2.2.1, fix_of_in h1.2.2.2.1, fix_of_in h1.2.2.2.2.1⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fix_of_in h1.2.2.1, fix_of_in h1.2.2.2.1, fix_of_in h1.2.2.2.2.1⟩))))
  · exact h1.elim

end LibAOmega6Q7T

#print axioms LibAOmega6Q7T.via_holes
#print axioms LibAOmega6Q7T.six_q7t

#print axioms LibAOmega6Q7T.fix_of_in
