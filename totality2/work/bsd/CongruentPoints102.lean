/-
  bsd/CongruentPoints102.lean — T39 goal G160: points for congruent curves in 19201–19400 with Tunnell A = 2B
  (n = 19261, 19273, 19285, 19329, 19342), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints102
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (19261, true, 346492, 3, 176597414),
   (19273, true, 186186025, 31, 2527906867080),
   (19285, true, 264915, 1, 135989700),
   (19329, true, 1221025, 1, 1349063560),
   (19342, false, 7323398, 37, 68862295080)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 5 := rfl

end CongruentPoints102

#print axioms CongruentPoints102.on_curve
#print axioms CongruentPoints102.indep
#print axioms CongruentPoints102.count
