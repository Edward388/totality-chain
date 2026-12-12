/-
  bsd/CongruentPoints485.lean — T39 goal G730: points for congruent curves in 95801–96000 with Tunnell A = 2B
  (n = 95810, 95845, 95849, 95858, 95865, 95903, 95914, 95921, 95933, 95961), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints485
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (95810, true, 1656490, 3, 1820348200),
   (95845, true, 332542522225, 876, 187016514801462775),
   (95849, true, 408888841, 65, 1143129204264),
   (95858, true, 103058, 1, 12149040),
   (95865, true, 103335, 1, 12400200),
   (95903, true, 276159709081, 1610, 63207863686164021),
   (95914, true, 7204617, 2, 19310775099),
   (95921, true, 142129, 1, 39539760),
   (95933, false, 3483, 1, 5657940),
   (95961, true, 146247, 1, 42204744)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints485

#print axioms CongruentPoints485.on_curve
#print axioms CongruentPoints485.indep
#print axioms CongruentPoints485.count
