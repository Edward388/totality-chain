/-
  bsd/CongruentPoints524.lean — T39 goal G772: points for congruent curves in 103601–103800 with Tunnell A = 2B
  (n = 103610, 103615, 103621, 103641, 103670, 103683, 103727, 103774, 103785, 103793), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints524
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (103610, true, 6352090, 1, 16007266800),
   (103615, true, 23682655636673401, 444522, 1831705933714092623072699),
   (103621, true, 2334655484, 139, 58029553932630),
   (103641, true, 4270941969, 155, 226773637671672),
   (103670, true, 2193361, 4, 2125366809),
   (103683, true, 1751697, 4, 744471225),
   (103727, true, 3223516, 5, 3437879814),
   (103774, true, 803225, 2, 616293405),
   (103785, true, 243049, 1, 108349568),
   (103793, false, 4938975, 7, 2696753520)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints524

#print axioms CongruentPoints524.on_curve
#print axioms CongruentPoints524.indep
#print axioms CongruentPoints524.count
