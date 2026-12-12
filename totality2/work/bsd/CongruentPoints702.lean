/-
  bsd/CongruentPoints702.lean — T39 goal G841: points for congruent curves in 139201–139400 with Tunnell A = 2B
  (n = 139217, 139229, 139281, 139305, 139314, 139359, 139370, 139398), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints702
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (139217, true, 15950639480537878561, 637510, 63703664630870621425486396809),
   (139229, true, 1843015310929, 710, 2500220283490805967),
   (139281, false, 84994832, 49, 2981806903972),
   (139305, true, 2063604075625, 3473, 1720949120881289000),
   (139314, true, 1064757, 1, 1089246411),
   (139359, true, 3616569, 5, 1845253872),
   (139370, true, 819025, 2, 543013575),
   (139398, false, 6678150, 7, 3707303760)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 8 := rfl

end CongruentPoints702

#print axioms CongruentPoints702.on_curve
#print axioms CongruentPoints702.indep
#print axioms CongruentPoints702.count
