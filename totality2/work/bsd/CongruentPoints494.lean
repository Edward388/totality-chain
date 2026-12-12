/-
  bsd/CongruentPoints494.lean — T39 goal G750: points for congruent curves in 97601–97800 with Tunnell A = 2B
  (n = 97638, 97661, 97665, 97674, 97734, 97745), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints494
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (97638, true, 1033350, 1, 1045740240),
   (97661, true, 255985204421, 1583, 37986063483903540),
   (97665, false, 75615, 1, 16997400),
   (97674, true, 32867593, 2, 188417468987),
   (97734, true, 99372, 1, 5664204),
   (97745, true, 13415430625, 83, 1551883664710500)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 6 := rfl

end CongruentPoints494

#print axioms CongruentPoints494.on_curve
#print axioms CongruentPoints494.indep
#print axioms CongruentPoints494.count
