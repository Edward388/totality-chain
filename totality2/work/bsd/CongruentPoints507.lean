/-
  bsd/CongruentPoints507.lean — T39 goal G767: points for congruent curves in 100201–100400 with Tunnell A = 2B
  (n = 100201, 100219, 100221, 100245, 100257, 100258, 100270, 100311, 100331, 100347, 100381, 100385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints507
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (100201, true, 17520631149601441, 28453, 2319102613073169654436680),
   (100219, true, 170275, 1, 56803740),
   (100221, false, 39204, 1, 18262530),
   (100245, false, 85805, 1, 15182900),
   (100257, true, 139932, 1, 36516870),
   (100258, true, 13391332779889, 11270, 15164090070851826537),
   (100270, false, 6343839, 8, 2438314641),
   (100311, true, 47747118785041, 5412, 329303975686026427385),
   (100331, true, 71111117, 23, 399094531836),
   (100347, false, 98397, 1, 6175260),
   (100381, true, 230917, 1, 99931524),
   (100385, true, 1394761, 2, 1577474691)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 12 := rfl

end CongruentPoints507

#print axioms CongruentPoints507.on_curve
#print axioms CongruentPoints507.indep
#print axioms CongruentPoints507.count
