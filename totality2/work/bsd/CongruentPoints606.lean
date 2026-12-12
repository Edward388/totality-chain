/-
  bsd/CongruentPoints606.lean — T39 goal G815: points for congruent curves in 120001–120200 with Tunnell A = 2B
  (n = 120003, 120027, 120034, 120085, 120097, 120098, 120106, 120183, 120190), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints606
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (120003, true, 1085773, 3, 116241580),
   (120027, false, 3600, 1, 7198380),
   (120034, false, 116162, 1, 10307088),
   (120085, false, 779389975, 142, 64001873392275),
   (120097, true, 25957649368225, 14273, 44186075211436604160),
   (120098, true, 4201164, 5, 6023068788),
   (120106, false, 155090943, 88, 11420894044161),
   (120183, true, 16545193, 11, 32097674420),
   (120190, true, 3093125, 1, 5435857875)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 9 := rfl

end CongruentPoints606

#print axioms CongruentPoints606.on_curve
#print axioms CongruentPoints606.indep
#print axioms CongruentPoints606.count
