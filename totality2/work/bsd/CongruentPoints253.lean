/-
  bsd/CongruentPoints253.lean — T39 goal G324: points for congruent curves in 49401–49600 with Tunnell A = 2B
  (n = 49405, 49439, 49445, 49449, 49465, 49470, 49485, 49503, 49515, 49533, 49538, 49566, 49569, 49594), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints253
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (49405, true, 11906605, 13, 29290248300),
   (49439, true, 153487321, 55, 427782209244),
   (49445, true, 2192580625, 38, 102613139187375),
   (49449, false, 177277775, 156, 15847818546455),
   (49465, true, 35406067225, 843, 796289747047300),
   (49470, true, 14395770, 7, 53840179800),
   (49485, true, 52341360, 1, 378675589500),
   (49503, true, 1304868600391225, 42427, 47025688970880187478560),
   (49515, false, 44100, 1, 4728150),
   (49533, true, 57475, 1, 6988960),
   (49538, true, 60912, 1, 8747640),
   (49566, false, 1128002, 89, 416981731328),
   (49569, true, 145119, 1, 51957360),
   (49594, false, 1261819418, 217, 69804190834176)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 14 := rfl

end CongruentPoints253

#print axioms CongruentPoints253.on_curve
#print axioms CongruentPoints253.indep
#print axioms CongruentPoints253.count
