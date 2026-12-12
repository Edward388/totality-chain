/-
  bsd/CongruentPoints327.lean — T39 goal G410: points for congruent curves in 64201–64400 with Tunnell A = 2B
  (n = 64202, 64213, 64226, 64265, 64277, 64294, 64297, 64299, 64311, 64351, 64355, 64374, 64391), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints327
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (64202, false, 216482, 3, 249263560),
   (64213, true, 141120263154025, 14994, 1667629838262963744595),
   (64226, true, 60661457, 16, 454778943129),
   (64265, true, 4161344636995225, 231027, 151993424344787915853700),
   (64277, false, 4275, 23, 2223204060),
   (64294, true, 121579954, 15, 1331057336392),
   (64297, true, 59379629737, 177, 14461261887250360),
   (64299, true, 64060923, 23, 434484940968),
   (64311, true, 1394947801, 147, 4516494306220),
   (64351, true, 703423, 3, 334829348),
   (64355, true, 297025, 2, 80760825),
   (64374, false, 32400, 1, 10012680),
   (64391, true, 9633192634071241, 209990, 903483098792481741625539)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 13 := rfl

end CongruentPoints327

#print axioms CongruentPoints327.on_curve
#print axioms CongruentPoints327.indep
#print axioms CongruentPoints327.count
