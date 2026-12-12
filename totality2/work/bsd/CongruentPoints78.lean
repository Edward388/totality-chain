/-
  bsd/CongruentPoints78.lean — T39 goal G132: points for congruent curves in 14401–14600 with Tunnell A = 2B
  (n = 14413, 14421, 14430, 14442, 14446, 14449, 14462, 14469, 14477, 14495, 14527, 14529, 14531, 14539, 14541, 14554, 14567, 14593), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints78
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (14413, true, 955376, 5, 864854124),
   (14421, true, 52371, 1, 11521620),
   (14430, true, 231361, 4, 7172191),
   (14442, true, 26892, 1, 3720060),
   (14446, false, 753424, 13, 2015678280),
   (14449, true, 16555543005039025, 986328, 1125372157886596532213015),
   (14462, true, 14939246, 5, 57725246544),
   (14469, false, 413681271, 446, 57930605668125),
   (14477, false, 4175359, 20, 8198914689),
   (14495, true, 41471286025, 189, 8444761783517800),
   (14527, true, 1660155025, 119, 67121687111520),
   (14529, true, 17052, 1, 1165626),
   (14531, false, 13093091, 31, 17568023880),
   (14539, true, 8044288, 9, 22569758288),
   (14541, true, 201243, 1, 90041868),
   (14554, true, 58482, 1, 13697784),
   (14567, false, 22743, 23, 1162111440),
   (14593, false, 4225, 1, 907920)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints78

#print axioms CongruentPoints78.on_curve
#print axioms CongruentPoints78.indep
#print axioms CongruentPoints78.count
