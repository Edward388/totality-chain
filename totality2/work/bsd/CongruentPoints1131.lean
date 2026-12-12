/-
  bsd/CongruentPoints1131.lean — T39 goal G898: points for congruent curves in 225001–225200 with Tunnell A = 2B
  (n = 225015, 225022, 225049, 225069, 225073, 225078, 225097, 225129, 225147, 225165), found by the C quartic search bsd_quartic.c (box 2000, 6000, Kamiak a2_bk;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints1131
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (225015, true, 289815, 1, 98328600),
   (225022, true, 29494629317400025, 268804, 4226252174159757938939805),
   (225049, true, 665072521, 39, 14705440716160),
   (225069, true, 3946813, 3, 6729523892),
   (225073, true, 82507519723225, 7774, 739191058336061919765),
   (225078, false, 4490619252, 1103, 18347579718192900),
   (225097, true, 5236268451064225, 25461, 378760039755827261838040),
   (225129, true, 5775772668, 13, 438940560701358),
   (225147, true, 46116288, 11, 252685504440),
   (225165, true, 5011260, 1, 11206798650)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 10 := rfl

end CongruentPoints1131

#print axioms CongruentPoints1131.on_curve
#print axioms CongruentPoints1131.indep
#print axioms CongruentPoints1131.count
