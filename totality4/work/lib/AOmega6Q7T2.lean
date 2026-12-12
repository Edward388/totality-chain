/-
  lib/AOmega6Q7T2.lean — T46 shared library (six prime factors with q = 7: five triples remain):
    six_q7t2      an odd perfect number with p = 3, q = 7 and six prime factors has (r, s, t) among
                  (11, 29, 317), (13, 17, 433), (13, 17, 439), (13, 19, 419), (13, 19, 421)
                  — the cell (13, 17, 443) of LibAOmega6Q7T is closed by a 1258213-node certificate (AOmega6Q7X443Box).
  Refinement by LibABoxRefine.perfect_refine (five boxes kept, one closed).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AOmega6Q7T
import lib.AOmega6Q7X443Box
import lib.ABoxRefine

set_option maxRecDepth 100000

namespace LibAOmega6Q7T2
open LibAOddPerfectList LibAOddEuler LibANoSets LibABoxCheck LibABoxRange LibAOddPerfectNo3 LibABoxHole LibABoxRefine

/-- The five remaining boxes. -/
def holes : List (List RB) := [[⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨317, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨433, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨439, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨419, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨421, none, 1, none⟩]]

def certs : List HCert := [HCert.hole, HCert.hole, HCert.hole, HCert.base LibAOmega6Q7X443Box.c0, HCert.hole, HCert.hole]

theorem refined : checkAll holes LibAOmega6Q7TBox.holes certs = true :=
  checkAll_cons (keep_hole (by decide)) (checkAll_cons (keep_hole (by decide)) (checkAll_cons (keep_hole (by decide))
    (checkAll_cons (base_okH LibAOmega6Q7X443Box.cert_ok) (checkAll_cons (keep_hole (by decide))
      (checkAll_cons (keep_hole (by decide)) (checkAll_nil holes))))))

/-- **Six prime factors and q = 7: (r, s, t) is one of five triples.** -/
theorem six_q7t2 (x y z u v w : Nat × Nat)
    (hp : primesP [x, y, z, u, v, w]) (hc : chainP [x, y, z, u, v, w]) (ho : oddsP [x, y, z, u, v, w])
    (hpos : posE [x, y, z, u, v, w]) (hx : x.1 = 2) (hy : y.1 = 6) (h : Perf [x, y, z, u, v, w]) :
    LibAOmega6Q7T.tri z u v 10 28 316 ∨ LibAOmega6Q7T.tri z u v 12 16 432 ∨ LibAOmega6Q7T.tri z u v 12 16 438 ∨
    LibAOmega6Q7T.tri z u v 12 18 418 ∨ LibAOmega6Q7T.tri z u v 12 18 420 := by
  have h0 := LibAOmega6Q7T.via_holes x y z u v w hp hc ho hpos hx hy h
  have h1 := perfect_refine _ _ _ _ refined h0 hp hc ho h
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl ⟨LibAOmega6Q7T.fix_of_in h1.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.2.1⟩
  · exact Or.inr (Or.inl ⟨LibAOmega6Q7T.fix_of_in h1.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨LibAOmega6Q7T.fix_of_in h1.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.2.1⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨LibAOmega6Q7T.fix_of_in h1.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.2.1⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨LibAOmega6Q7T.fix_of_in h1.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.1, LibAOmega6Q7T.fix_of_in h1.2.2.2.2.1⟩)))
  · exact h1.elim

end LibAOmega6Q7T2

#print axioms LibAOmega6Q7T2.refined
#print axioms LibAOmega6Q7T2.six_q7t2
