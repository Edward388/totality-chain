/-
  bsd/CongruentPoints731.lean — T39 goal G844: points for congruent curves in 145001–145200 with Tunnell A = 2B
  (n = 145005, 145010, 145015, 145030, 145039, 145061, 145093, 145167, 145173), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints731
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (145005, true, 394425994945921, 49946, 3122744163874825294169),
   (145010, true, 24902418025, 196, 3830137941561525),
   (145015, true, 67647902335, 591, 11662793517384100),
   (145030, false, 20, 7, 31781100),
   (145039, true, 16329288631071025, 44923, 2086320943845562221942660),
   (145061, false, 9460772, 9, 21432846322),
   (145093, false, 2304324, 25, 137612533674),
   (145167, true, 3645609, 5, 660186648),
   (145173, true, 151900, 1, 17422930)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints731

#print axioms CongruentPoints731.on_curve
#print axioms CongruentPoints731.indep
#print axioms CongruentPoints731.count
