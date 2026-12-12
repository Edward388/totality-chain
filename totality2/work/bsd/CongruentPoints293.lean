/-
  bsd/CongruentPoints293.lean — T39 goal G366: points for congruent curves in 57401–57600 with Tunnell A = 2B
  (n = 57405, 57453, 57471, 57486, 57491, 57494, 57506, 57507, 57517, 57545, 57551, 57558, 57561, 57570, 57585, 57589, 57590, 57599), found by the C quartic search bsd_quartic.c (box 2000, 6000, on the Mac;
  bsd_quartic_post.py maps E' points by φ'). Lean 4 core, rfl.
    on_curve   y² = x³ − n²x  (x = ±a/b², y = c/b³, CongruentPoints5.onC)
    indep      the 2-descent image (X, X − nb²) differs from every torsion image (Rank2Cert.nontriv)
  With DescentHomFull/TorsionShift/TorsionImage, NoFour/NoThree and Mazur's list (cited): rank ≥ 1, n congruent.
-/
import bsd.Rank2Cert

namespace CongruentPoints293
open CongruentPoints5 DescentCert Rank2Cert

def pts : List (Nat × Bool × Nat × Nat × Nat) := [
   (57405, true, 7901281605, 113, 699309424113300),
   (57453, true, 2752855043929, 2530, 4526523826778960533),
   (57471, true, 71366111751253225, 903617, 14363902703191708663330420),
   (57486, false, 18749874, 79, 1551392013600),
   (57491, true, 3844243, 1, 7536464832),
   (57494, true, 97222354, 3, 958612410440),
   (57506, false, 1058, 1, 1870176),
   (57507, true, 303579888, 71, 1570336039980),
   (57517, true, 29738097, 4, 162092048265),
   (57545, false, 34969, 25, 6725568696),
   (57551, true, 12006257, 8, 39595736439),
   (57558, true, 3472666, 5, 5889641536),
   (57561, false, 63, 1, 456876),
   (57570, true, 255025, 2, 55340425),
   (57585, true, 3045025, 7, 1997536400),
   (57589, false, 318759012, 943, 914293738662018),
   (57590, true, 3539803904, 233, 98756384100192),
   (57599, false, 27142991, 71, 1506102552480)]

set_option maxRecDepth 100000 in
theorem on_curve : pts.all (fun (n, s, a, b, c) => onC n s a b c) = true := rfl
set_option maxRecDepth 100000 in
theorem indep : pts.all (fun (n, s, a, b, c) => nontriv n (img n (s, a, b, c))) = true := rfl
set_option maxRecDepth 100000 in
theorem count : pts.length = 18 := rfl

end CongruentPoints293

#print axioms CongruentPoints293.on_curve
#print axioms CongruentPoints293.indep
#print axioms CongruentPoints293.count
