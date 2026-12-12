/-
  bsd/CongruentPoints84.lean — T39 goal G138: points for congruent curves in 15601–15800 with Tunnell A = 2B
  (n = 15605, 15617, 15626, 15635, 15645, 15655, 15665, 15686, 15694, 15695, 15699, 15702, 15737, 15738, 15742, 15751, 15753, 15761, 15763, 15770, 15771, 15774, 15785, 15799), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints84
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (15605, false, 8405, 1, 1205400),
   (15617, true, 2514337, 8, 3658360335),
   (15626, false, 2433600, 17, 5934374160),
   (15635, false, 501264, 29, 9302749716),
   (15645, true, 19845, 1, 1719900),
   (15655, true, 70225, 2, 8423025),
   (15665, false, 7744, 1, 1198296),
   (15686, true, 11184118, 3, 37399690592),
   (15694, true, 11000364032, 341, 1137759866099136),
   (15695, true, 838278583147681, 28391, 24267950136957384917904),
   (15699, false, 44259843, 553, 31938074539776),
   (15702, false, 389376, 5, 31086432),
   (15737, true, 168091225, 97, 1031520603960),
   (15738, true, 22188, 1, 2329740),
   (15742, true, 21250, 1, 2080800),
   (15751, false, 190969, 13, 1160261220),
   (15753, true, 69707025, 8, 581928186105),
   (15761, true, 735410868721, 6769, 119184315903721200),
   (15763, true, 22588379, 5, 107339977008),
   (15770, true, 34445, 1, 5683425),
   (15771, false, 11163, 1, 1177056),
   (15774, true, 19074, 1, 1481040),
   (15785, false, 1713481, 157, 509306625828),
   (15799, true, 2452573564, 33, 121456951842590)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 24 := rfl

end CongruentPoints84

#print axioms CongruentPoints84.on_curve
#print axioms CongruentPoints84.indep
#print axioms CongruentPoints84.count
