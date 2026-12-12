/-
  bsd/CongruentPoints1043.lean — T39 goal G889: points for congruent curves in 207401–207600 with Tunnell A = 2B
  (n = 207506, 207519, 207570), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1043
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (207506, true, 28175706, 5, 147002050104),
   (207519, true, 314466199359, 605, 171122576631674148),
   (207570, false, 34539870, 13, 36016747200)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 3 := rfl

end CongruentPoints1043

#print axioms CongruentPoints1043.on_curve
#print axioms CongruentPoints1043.indep
#print axioms CongruentPoints1043.count
