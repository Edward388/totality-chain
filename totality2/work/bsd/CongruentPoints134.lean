/-
  bsd/CongruentPoints134.lean — T39 goal G194: points for congruent curves in 25601–25800 with Tunnell A = 2B
  (n = 25619, 25638, 25655, 25666, 25670, 25681, 25683, 25690, 25707, 25718, 25745, 25751, 25754, 25795), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints134
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (25619, true, 509777, 4, 216387801),
   (25638, true, 28812, 1, 2231460),
   (25655, true, 34947546606025, 34191, 106056221951659220200),
   (25666, false, 578, 1, 616896),
   (25670, false, 362551, 22, 7477747557),
   (25681, true, 217985338321, 1253, 100018863396314820),
   (25683, true, 19150012, 19, 73325152810),
   (25690, false, 18490, 1, 2425200),
   (25707, true, 583737, 4, 316468845),
   (25718, true, 29282, 1, 2395800),
   (25745, true, 62792055, 49, 87490263300),
   (25751, true, 1492910885622025, 240726, 1722816383049856294685),
   (25754, true, 28549867117, 291, 4809892116682961),
   (25795, true, 9898245, 19, 10558128000)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints134

#print axioms CongruentPoints134.on_curve
#print axioms CongruentPoints134.indep
#print axioms CongruentPoints134.count
