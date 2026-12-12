/-
  bsd/CongruentPoints977.lean — T39 goal G883: points for congruent curves in 194201–194400 with Tunnell A = 2B
  (n = 194258, 194298, 194361), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints977
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (194258, true, 415150, 1, 236399520),
   (194298, true, 95848698, 7, 933740588880),
   (194361, true, 25149936, 1, 126122437980)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 3 := rfl

end CongruentPoints977

#print axioms CongruentPoints977.on_curve
#print axioms CongruentPoints977.indep
#print axioms CongruentPoints977.count
