/-
  bsd/CongruentPoints732.lean — T39 goal G844: points for congruent curves in 145201–145400 with Tunnell A = 2B
  (n = 145202, 145254, 145255, 145257, 145265, 145266, 145299, 145362, 145371, 145390), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints732
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (145202, true, 498002, 1, 336166320),
   (145254, false, 94178, 1, 33937064),
   (145255, true, 970225, 2, 765359775),
   (145257, true, 145044928, 27, 1193751780760),
   (145265, true, 602691943546225, 56876, 9264664209121090012425),
   (145266, true, 468813, 1, 305197263),
   (145299, true, 734349, 1, 616853160),
   (145362, false, 8803886, 25, 268299191888),
   (145371, true, 490821, 1, 328434120),
   (145390, false, 303831, 2, 273334347)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints732

#print axioms CongruentPoints732.on_curve
#print axioms CongruentPoints732.indep
#print axioms CongruentPoints732.count
