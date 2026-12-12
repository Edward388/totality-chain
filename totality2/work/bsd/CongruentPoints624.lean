/-
  bsd/CongruentPoints624.lean — T39 goal G820: points for congruent curves in 123601–123800 with Tunnell A = 2B
  (n = 123618, 123622, 123630, 123635, 123682, 123695, 123709, 123710, 123715, 123747), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints624
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (123618, false, 5743650, 7, 4610651760),
   (123622, false, 346937346, 55, 2599545810792),
   (123630, true, 561834, 1, 410803848),
   (123635, true, 1418524, 3, 1047876382),
   (123682, true, 107727022, 27, 611889484960),
   (123695, true, 5183695, 3, 11526714100),
   (123709, false, 795292223, 84, 10146396130849),
   (123710, true, 2289169, 4, 1739903097),
   (123715, true, 10139725, 9, 4928238800),
   (123747, false, 1053, 1, 4015440)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints624

#print axioms CongruentPoints624.on_curve
#print axioms CongruentPoints624.indep
#print axioms CongruentPoints624.count
