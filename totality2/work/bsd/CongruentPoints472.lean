/-
  bsd/CongruentPoints472.lean — T39 goal G714: points for congruent curves in 93201–93400 with Tunnell A = 2B
  (n = 93203, 93205, 93219, 93269, 93313, 93314, 93318, 93335, 93379), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints472
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (93203, true, 3191328572041, 5790, 1160197304105029661),
   (93205, false, 73205, 1, 15609000),
   (93219, true, 80791537, 4, 726063803081),
   (93269, true, 142608301, 39, 173982127220),
   (93313, true, 206330812897, 988, 84095823604139985),
   (93314, false, 2221106, 5, 1063141728),
   (93318, false, 4489350, 7, 1840124880),
   (93335, true, 19584072637041025, 386274, 1926922050791203501891225),
   (93379, true, 426409, 2, 134318835)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints472

#print axioms CongruentPoints472.on_curve
#print axioms CongruentPoints472.indep
#print axioms CongruentPoints472.count
