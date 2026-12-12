/-
  bsd/CongruentPoints82.lean — T39 goal G136: points for congruent curves in 15201–15400 with Tunnell A = 2B
  (n = 15215, 15222, 15238, 15245, 15249, 15266, 15270, 15281, 15293, 15295, 15334, 15347, 15351, 15361, 15366, 15371, 15378, 15395, 15397), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints82
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (15215, true, 2351860561120225, 174762, 111807266504996900054825),
   (15222, false, 306918, 91, 69833594160),
   (15238, false, 647522, 9, 845556760),
   (15245, false, 14400, 1, 600600),
   (15249, true, 142129, 2, 48397375),
   (15266, false, 3154176, 17, 5478551520),
   (15270, false, 7056, 1, 1137528),
   (15281, true, 1159543, 1, 1248511572),
   (15293, false, 1129796, 165, 442546585642),
   (15295, true, 1170495, 1, 1266243600),
   (15334, false, 18818, 9, 170363816),
   (15347, false, 1060900, 17, 4435728990),
   (15351, true, 67473, 2, 7264593),
   (15361, true, 13704811404001, 21360, 43599370086992573999),
   (15366, true, 115377600, 23, 1236237041520),
   (15371, true, 671608113289, 3380, 531247136551621413),
   (15378, false, 1776192, 17, 5429405520),
   (15395, true, 23805, 1, 2801400),
   (15397, true, 24381957720481, 7480, 120318279338408795121)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 19 := rfl

end CongruentPoints82

#print axioms CongruentPoints82.on_curve
#print axioms CongruentPoints82.indep
#print axioms CongruentPoints82.count
