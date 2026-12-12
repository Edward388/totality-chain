/-
  bsd/CongruentPoints529.lean — T39 goal G779: points for congruent curves in 104601–104800 with Tunnell A = 2B
  (n = 104601, 104610, 104622, 104646, 104691, 104695, 104709, 104710, 104746, 104753, 104781, 104790, 104799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints529
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (104601, true, 607257, 2, 342965259),
   (104610, false, 2944656, 17, 51631938072),
   (104622, false, 40562927, 28, 454050882055),
   (104646, false, 72962, 1, 20262808),
   (104691, true, 118803, 1, 19357128),
   (104695, true, 8829421225, 118, 818270487143475),
   (104709, false, 308783, 4, 915010201),
   (104710, true, 759829225, 82, 7875385139925),
   (104746, true, 1451597292, 113, 21492627884364),
   (104753, false, 23399937, 823, 343220690239680),
   (104781, false, 6413, 3, 75517156),
   (104790, false, 2734935, 16, 44133108075),
   (104799, true, 6322873, 2, 15864088357)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints529

#print axioms CongruentPoints529.on_curve
#print axioms CongruentPoints529.indep
#print axioms CongruentPoints529.count
