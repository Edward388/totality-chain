/-
  bsd/CongruentPoints410.lean — T39 goal G625: points for congruent curves in 80801–81000 with Tunnell A = 2B
  (n = 80830, 80845, 80886, 80905, 80934, 80954, 80990), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints410
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (80830, false, 33809891, 29, 342910410327),
   (80845, true, 520220, 1, 370656750),
   (80886, true, 7917312, 1, 22276346976),
   (80905, true, 106724695, 3, 1102522028300),
   (80934, true, 64702362, 23, 390214407024),
   (80954, true, 11870756209, 314, 957340879691625),
   (80990, true, 82810, 1, 4968600)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 7 := rfl

end CongruentPoints410

#print axioms CongruentPoints410.on_curve
#print axioms CongruentPoints410.indep
#print axioms CongruentPoints410.count
