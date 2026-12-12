/-
  bsd/CongruentPoints165.lean — T39 goal G227: points for congruent curves in 31801–32000 with Tunnell A = 2B
  (n = 31809, 31830, 31845, 31855, 31857, 31858, 31874, 31894, 31906, 31926, 31930, 31934, 31947, 31965, 31973, 31993), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints165
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (31809, true, 34983, 1, 2723292),
   (31830, false, 207936, 5, 350254512),
   (31845, false, 261855, 26, 11015044425),
   (31855, true, 76729, 1, 19335708),
   (31857, true, 81165609, 10, 730673406477),
   (31858, false, 41616, 5, 162253848),
   (31874, false, 17424, 1, 3523080),
   (31894, true, 6873157, 7, 17547169821),
   (31906, true, 483148, 3, 270079732),
   (31926, false, 10658, 3, 29643256),
   (31930, true, 4296645, 1, 8905990275),
   (31934, true, 2585538, 1, 4157126688),
   (31947, true, 498525, 1, 351266580),
   (31965, false, 52215, 2, 26669475),
   (31973, true, 21493284127225, 5474, 99545649903871295685),
   (31993, true, 139932, 1, 50958570)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 16 := rfl

end CongruentPoints165

#print axioms CongruentPoints165.on_curve
#print axioms CongruentPoints165.indep
#print axioms CongruentPoints165.count
