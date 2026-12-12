/-
  bsd/CongruentPoints667.lean — T39 goal G837: points for congruent curves in 132201–132400 with Tunnell A = 2B
  (n = 132215, 132254, 132310, 132314, 132321, 132322, 132334, 132379, 132385), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints667
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (132215, true, 22555879, 11, 75517082892),
   (132254, true, 6544962, 7, 2345216544),
   (132310, true, 133633100, 13, 1523016440700),
   (132314, true, 3211117, 3, 5343886639),
   (132321, false, 1920996, 5, 3732640758),
   (132322, false, 25600, 1, 20771520),
   (132334, true, 1961161225, 44, 86105752627995),
   (132379, true, 132613, 1, 2867592),
   (132385, true, 2878975, 3, 4446955700)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints667

#print axioms CongruentPoints667.on_curve
#print axioms CongruentPoints667.indep
#print axioms CongruentPoints667.count
